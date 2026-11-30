/-
  DualSmaleLp/Degree6OneVarL2.lean

  1. Exact all-degree (`n ≥ 3`) closed-form formulas for the critical one-complex-variable
     family `w = (1, ..., 1, z)` (`z ∈ ℂ \ {0}`):
       n * Q_1(1, ..., 1, z) = (n - z) / (n - 1),
       n * Q_z(1, ..., 1, z) = (n * z^(n-1) - z^n + (z - 1)^n) / ((n - 1) * z^(n-2)).

  2. Exact rational Sum-of-Squares (20 explicit positive rational squares, strictly positive
     definite with explicit quadratic floor `c_u * u^2 + c_y * y^2`) proof of the Global `L^2`
     Dual Smale Inequality for the degree-6 critical one-complex-variable family `w = (1, 1, 1, 1, z)`:
       ∀ z : ℂ, z ≠ 0 → 1 ≤ Φ_{6,2}(1, 1, 1, 1, z),
     with strict equality characterization `Φ_{6,2}(1, 1, 1, 1, z) = 1 ↔ z = 1`,
     and literal `P : ℂ[X]` lift to every sextic polynomial with a critical point of
     multiplicity at least 4.
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Exact All-`n` Closed Form for `w = (1, ..., 1, z)` -/

/-- Inverse critical point tuple `(1, ..., 1, z) : Fin (n - 1) → ℂ` for `n ≥ 2`. -/
def oneVarFamily (n : ℕ) (z : ℂ) : Fin (n - 1) → ℂ :=
  fun k => if k.val + 1 = n - 1 then z else 1

/-- Explicit elementary symmetric polynomial of `(1, ..., 1, z)` in `m + 1` variables. -/
lemma elemSym_oneVar (m : ℕ) (z : ℂ) (k : ℕ) :
    elemSym (m + 1) (fun i : Fin (m + 1) => if i.val = m then z else 1) (k + 1) =
      (Nat.choose m (k + 1) : ℂ) + z * (Nat.choose m k : ℂ) := by
  simp only [elemSym]
  have hcast : (fun i : Fin m => if i.castSucc.val = m then z else 1) = (fun _ : Fin m => (1 : ℂ)) := by
    ext i; simp [Nat.ne_of_lt i.isLt]
  have hlast : (if (Fin.last m).val = m then z else 1) = z := by simp
  rw [hcast, hlast, elemSym_const, elemSym_const, one_pow, one_pow, mul_one, mul_one]

/-- Binomial absorption helper `(a + 1) * C(a, b) = (b + 1) * C(a + 1, b + 1)`. -/
private lemma mul_choose_succ_eq_lp (a b : ℕ) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  by_cases h : b ≤ a
  · have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
    have hsub : (a + 1) - (b + 1) = a - b := by omega
    rw [hsub, Nat.factorial_succ a, Nat.factorial_succ b] at h2
    have hfac_pos : 0 < Nat.factorial b * Nat.factorial (a - b) := by positivity
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    calc (a + 1) * Nat.choose a b * (Nat.factorial b * Nat.factorial (a - b))
        = (a + 1) * (Nat.choose a b * Nat.factorial b * Nat.factorial (a - b)) := by ring
      _ = (a + 1) * Nat.factorial a := by rw [h1]
      _ = Nat.choose (a + 1) (b + 1) * ((b + 1) * Nat.factorial b) * Nat.factorial (a - b) := h2.symm
      _ = (b + 1) * Nat.choose (a + 1) (b + 1) * (Nat.factorial b * Nat.factorial (a - b)) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Alternating binomial sum identity `∑_{k=0}^{m} (-1)^k C(m, k) / (k + 1) = 1 / (m + 1)`. -/
lemma alt_choose_div_succ (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * (Nat.choose m k : ℂ)) =
      1 / ((m + 1 : ℕ) : ℂ) := by
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  apply mul_left_cancel₀ hm1
  rw [mul_one_div_cancel hm1, Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.range (m + 1),
      ((m + 1 : ℕ) : ℂ) * (((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * (Nat.choose m k : ℂ)) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (Nat.choose (m + 1) (k + 1) : ℂ) := by
    apply Finset.sum_congr rfl; intro k _
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have habs : ((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) =
        ((k + 1 : ℕ) : ℂ) * (Nat.choose (m + 1) (k + 1) : ℂ) := by
      exact_mod_cast mul_choose_succ_eq_lp m k
    field_simp [hk1]
    exact habs
  rw [hterm]
  have hbin : (0 : ℂ) = ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j * (Nat.choose (m + 1) j : ℂ) := by
    have h0 : ((-1 : ℂ) + (1 : ℂ)) ^ (m + 1) = 0 := by norm_num
    rw [add_pow] at h0; rw [← h0]; apply Finset.sum_congr rfl; intro j _
    rw [one_pow, mul_one]
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hneg : ∑ x ∈ Finset.range (m + 1), (-1 : ℂ) ^ (x + 1) * (Nat.choose (m + 1) (x + 1) : ℂ) =
      -(∑ x ∈ Finset.range (m + 1), (-1 : ℂ) ^ x * (Nat.choose (m + 1) (x + 1) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; rw [pow_succ]; ring
  rw [hneg] at hbin; linear_combination hbin

/-- Second alternating binomial sum: `∑_{k=0}^{m+1} (-1)^(k+1) C(m+1, k) / (k+2) = -1 / ((m+2)(m+3))`. -/
lemma alt_choose_div_succ_succ (m : ℕ) :
    (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) k : ℂ)) =
      -1 / (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) := by
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ (mul_ne_zero hm2 hm3)
  rw [mul_div_cancel₀ _ (mul_ne_zero hm2 hm3), Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.range (m + 2),
      (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) *
        (((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) k : ℂ)) =
      ((m + 3 : ℕ) : ℂ) * (∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ (k + 1) * (Nat.choose (m + 2) (k + 1) : ℂ)) -
      (∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ (k + 1) * (Nat.choose (m + 3) (k + 2) : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((m + 2 : ℕ) : ℂ) * (Nat.choose (m + 1) k : ℂ) =
        ((k + 1 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ) := by
      exact_mod_cast mul_choose_succ_eq_lp (m + 1) k
    have h2 : ((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ) =
        ((k + 2 : ℕ) : ℂ) * (Nat.choose (m + 3) (k + 2) : ℂ) := by
      exact_mod_cast mul_choose_succ_eq_lp (m + 2) (k + 1)
    have hcast : ((k + 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    have hcomb : ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 1) k : ℂ) =
        ((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ) * ((k + 2 : ℕ) : ℂ) -
        (Nat.choose (m + 3) (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) := by
      calc ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 1) k : ℂ)
          = ((m + 3 : ℕ) : ℂ) * (((m + 2 : ℕ) : ℂ) * (Nat.choose (m + 1) k : ℂ)) := by ring
        _ = ((m + 3 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ)) := by rw [h1]
        _ = ((k + 1 : ℕ) : ℂ) * (((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ)) := by ring
        _ = ((k + 1 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) * (Nat.choose (m + 3) (k + 2) : ℂ)) := by rw [h2]
        _ = (((k + 2 : ℕ) : ℂ) - 1) * (((k + 2 : ℕ) : ℂ) * (Nat.choose (m + 3) (k + 2) : ℂ)) := by rw [hcast]; ring
        _ = ((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) * (Nat.choose (m + 3) (k + 2) : ℂ)) -
              (Nat.choose (m + 3) (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) := by ring
        _ = ((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ) * ((k + 2 : ℕ) : ℂ) -
              (Nat.choose (m + 3) (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) := by rw [← h2]; ring
    calc (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) *
            (((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) k : ℂ))
        = ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 1) k : ℂ)) := by ring
      _ = ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (((m + 3 : ℕ) : ℂ) * (Nat.choose (m + 2) (k + 1) : ℂ) * ((k + 2 : ℕ) : ℂ) -
              (Nat.choose (m + 3) (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ)) := by rw [hcomb]
      _ = ((m + 3 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k + 1) * (Nat.choose (m + 2) (k + 1) : ℂ)) -
            (-1 : ℂ) ^ (k + 1) * (Nat.choose (m + 3) (k + 2) : ℂ) := by field_simp [hk2]
  rw [hterm]
  have hbin2 : (0 : ℂ) = ∑ j ∈ Finset.range (m + 3), (-1 : ℂ) ^ j * (Nat.choose (m + 2) j : ℂ) := by
    have h0 : ((-1 : ℂ) + (1 : ℂ)) ^ (m + 2) = 0 := by norm_num
    rw [add_pow] at h0; rw [← h0]; apply Finset.sum_congr rfl; intro j _
    rw [one_pow, mul_one]
  rw [Finset.sum_range_succ'] at hbin2
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin2
  have hbin3 : (0 : ℂ) = ∑ j ∈ Finset.range (m + 4), (-1 : ℂ) ^ j * (Nat.choose (m + 3) j : ℂ) := by
    have h0 : ((-1 : ℂ) + (1 : ℂ)) ^ (m + 3) = 0 := by norm_num
    rw [add_pow] at h0; rw [← h0]; apply Finset.sum_congr rfl; intro j _
    rw [one_pow, mul_one]
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hbin3
  simp only [pow_zero, zero_add, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, mul_one] at hbin3
  have hshift3 : ∑ x ∈ Finset.range (m + 2), (-1 : ℂ) ^ (x + 1 + 1) * (Nat.choose (m + 3) (x + 1 + 1) : ℂ) =
      -(∑ x ∈ Finset.range (m + 2), (-1 : ℂ) ^ (x + 1) * (Nat.choose (m + 3) (x + 2) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [show x + 1 + 1 = x + 2 by omega, pow_succ]; ring
  rw [hshift3] at hbin3
  linear_combination -((m + 3 : ℕ) : ℂ) * hbin2 - hbin3

/-- **All-`n` Closed Form (multiplicity `n - 2` critical point)**:
    For every `n ≥ 3`, `z : ℂ`, and any index `j` with `j.val + 1 ≠ n - 1` (so `w j = 1`),
      `n * Q_j(1, ..., 1, z) = (n - z) / (n - 1)`. -/
theorem oneVarFamily_quotient_at_one {n : ℕ} (hn : 3 ≤ n) (z : ℂ)
    (j : Fin (n - 1)) (hj : j.val + 1 ≠ n - 1) :
    (n : ℂ) * dualSmaleQuotient n (oneVarFamily n z) j = ((n : ℂ) - z) / ((n - 1 : ℕ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hj' : j.val + 1 ≠ m + 2 := by simpa using hj
  have hwj : oneVarFamily (m + 3) z j = 1 := by
    dsimp [oneVarFamily]; rw [ite_eq_right_iff]; intro h; omega
  unfold dualSmaleQuotient
  have hdiv : (fun k : Fin (m + 2) => oneVarFamily (m + 3) z k / oneVarFamily (m + 3) z j) =
      (fun k : Fin (m + 2) => if k.val = m + 1 then z else 1) := by
    ext k; rw [hwj, div_one]; simp [oneVarFamily]
  change ((m + 3 : ℕ) : ℂ) * ∑ k ∈ Finset.range (m + 3),
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun k : Fin (m + 2) => oneVarFamily (m + 3) z k / oneVarFamily (m + 3) z j) k =
      (((m + 3 : ℕ) : ℂ) - z) / ((m + 2 : ℕ) : ℂ)
  rw [hdiv, Finset.sum_range_succ']
  simp only [elemSym_zero_right, zero_add, pow_zero, Nat.cast_one, div_one, mul_one]
  have hsplit : ∑ k ∈ Finset.range (m + 2),
      ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then z else 1) (k + 1) =
      (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) (k + 1) : ℂ)) +
      z * (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) k : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [elemSym_oneVar (m + 1) z k]; ring
  have hnorm_sum : ∑ k ∈ Finset.range (m + 2),
      ((-1 : ℂ) ^ (k + 1) / ((k + 1 + 1 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then z else 1) (k + 1) =
      ∑ k ∈ Finset.range (m + 2),
        ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
          elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then z else 1) (k + 1) := rfl
  rw [hnorm_sum, hsplit]
  have hS1 : (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) (k + 1) : ℂ)) + 1 =
      1 / ((m + 2 : ℕ) : ℂ) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2), Nat.cast_zero, mul_zero, add_zero]
    have h := alt_choose_div_succ (m + 1)
    rw [Finset.sum_range_succ'] at h
    simp only [zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, div_one, mul_one] at h
    exact h
  have hS2 := alt_choose_div_succ_succ m
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot : (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) (k + 1) : ℂ)) +
      z * (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) * (Nat.choose (m + 1) k : ℂ)) + 1 =
      1 / ((m + 2 : ℕ) : ℂ) - z / (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) := by
    linear_combination hS1 + z * hS2
  rw [htot]
  field_simp [hm2, hm3]

/-- **All-`n` Closed Form (simple critical point `z`)**:
    For every `n ≥ 3` and `z ≠ 0`, at `j_last = ⟨n - 2, _⟩` (where `w j_last = z`),
      `n * Q_{j_last}(1, ..., 1, z) = (n * z^(n-1) - z^n + (z - 1)^n) / ((n - 1) * z^(n-2))`. -/
theorem oneVarFamily_quotient_at_z {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    (n : ℂ) * dualSmaleQuotient n (oneVarFamily n z) ⟨n - 2, by omega⟩ =
      ((n : ℂ) * z ^ (n - 1) - z ^ n + (z - 1) ^ n) / (((n - 1 : ℕ) : ℂ) * z ^ (n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hlast_val : oneVarFamily (m + 3) z ⟨m + 1, by omega⟩ = z := by simp [oneVarFamily]
  unfold dualSmaleQuotient
  have hdiv : (fun k : Fin (m + 2) => oneVarFamily (m + 3) z k / oneVarFamily (m + 3) z ⟨m + 1, by omega⟩) =
      (fun k : Fin (m + 2) => if k.val = m + 1 then 1 else z⁻¹) := by
    ext k
    rw [hlast_val]
    by_cases hk : k.val = m + 1
    · simp [oneVarFamily, hk, div_self hz]
    · simp [oneVarFamily, hk, one_div]
  change ((m + 3 : ℕ) : ℂ) * ∑ k ∈ Finset.range (m + 3),
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun k : Fin (m + 2) => oneVarFamily (m + 3) z k / oneVarFamily (m + 3) z ⟨m + 1, by omega⟩) k =
      (((m + 3 : ℕ) : ℂ) * z ^ (m + 2) - z ^ (m + 3) + (z - 1) ^ (m + 3)) /
        (((m + 2 : ℕ) : ℂ) * z ^ (m + 1))
  rw [hdiv]
  have helem : ∀ k : ℕ, elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then (1 : ℂ) else z⁻¹) (k + 1) =
      (Nat.choose (m + 1) (k + 1) : ℂ) * (z⁻¹) ^ (k + 1) + (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k := by
    intro k
    change elemSym (m + 1) (fun i : Fin (m + 1) => if i.castSucc.val = m + 1 then (1 : ℂ) else z⁻¹) (k + 1) +
        (if (Fin.last (m + 1)).val = m + 1 then (1 : ℂ) else z⁻¹) *
          elemSym (m + 1) (fun i : Fin (m + 1) => if i.castSucc.val = m + 1 then (1 : ℂ) else z⁻¹) k = _
    have hcast : (fun i : Fin (m + 1) => if i.castSucc.val = m + 1 then (1 : ℂ) else z⁻¹) =
        (fun _ : Fin (m + 1) => z⁻¹) := by ext i; simp [Nat.ne_of_lt i.isLt]
    have hlast : (if (Fin.last (m + 1)).val = m + 1 then (1 : ℂ) else z⁻¹) = 1 := by simp
    rw [hcast, hlast, elemSym_const, elemSym_const, one_mul]
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzm1 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz
  rw [eq_div_iff (mul_ne_zero hm2 hzm1)]
  have hcore : ((m + 3 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (z⁻¹) ^ 2 *
      (∑ k ∈ Finset.range (m + 3), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then (1 : ℂ) else z⁻¹) k) =
      ((m + 3 : ℕ) : ℂ) * z⁻¹ - 1 + (1 - z⁻¹) ^ (m + 3) := by
    rw [Finset.sum_range_succ']
    simp only [elemSym_zero_right, zero_add, pow_zero, Nat.cast_one, div_one, mul_one]
    have hcomb : (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 1 + 1 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then (1 : ℂ) else z⁻¹) (k + 1)) + 1 =
        ∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ)) *
          (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k := by
      have hsp : ∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 1 + 1 : ℕ) : ℂ)) *
          elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then (1 : ℂ) else z⁻¹) (k + 1) =
          (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) (k + 1) : ℂ) * (z⁻¹) ^ (k + 1)) +
          (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; rw [helem k]; ring
      rw [hsp]
      have hshift : (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
          (Nat.choose (m + 1) (k + 1) : ℂ) * (z⁻¹) ^ (k + 1)) + 1 =
          ∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2),
          Nat.cast_zero, mul_zero, zero_mul, add_zero]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, div_one, mul_one]
      have hadd : (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) (k + 1) : ℂ) * (z⁻¹) ^ (k + 1)) +
          (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k) + 1 =
          (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k) +
          (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ (k + 1) / ((k + 2 : ℕ) : ℂ)) *
            (Nat.choose (m + 1) k : ℂ) * (z⁻¹) ^ k) := by linear_combination hshift
      rw [hadd, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (((k + 1) * (k + 2) : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) := by push_cast; ring
      have hcast2 : ((k + 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [hcast]; field_simp [hk1, hk2]; rw [hcast2]; ring
    rw [hcomb, Finset.mul_sum]
    have hbin : (1 - z⁻¹) ^ (m + 3) =
        ∑ j ∈ Finset.range (m + 4), (-1 : ℂ) ^ j * (Nat.choose (m + 3) j : ℂ) * (z⁻¹) ^ j := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply Finset.sum_congr rfl; intro j _
      rw [one_pow, mul_one, show (-(z⁻¹)) ^ j = (-1 : ℂ) ^ j * (z⁻¹) ^ j by rw [neg_eq_neg_one_mul, mul_pow]]
      ring
    rw [hbin]
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, zero_add, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, mul_one]
    have hcancel : ((m + 3 : ℕ) : ℂ) * z⁻¹ - 1 +
        ((∑ x ∈ Finset.range (m + 2),
            (-1 : ℂ) ^ (x + 1 + 1) * (Nat.choose (m + 3) (x + 1 + 1) : ℂ) * (z⁻¹) ^ (x + 1 + 1)) +
          (-1 : ℂ) * ((m + 3 : ℕ) : ℂ) * z⁻¹ + 1) =
        ∑ x ∈ Finset.range (m + 2),
          (-1 : ℂ) ^ x * (Nat.choose (m + 3) (x + 2) : ℂ) * (z⁻¹) ^ (x + 2) := by
      have hsum_eq : ∑ x ∈ Finset.range (m + 2),
            (-1 : ℂ) ^ (x + 1 + 1) * (Nat.choose (m + 3) (x + 1 + 1) : ℂ) * (z⁻¹) ^ (x + 1 + 1) =
          ∑ x ∈ Finset.range (m + 2),
            (-1 : ℂ) ^ x * (Nat.choose (m + 3) (x + 2) : ℂ) * (z⁻¹) ^ (x + 2) := by
        apply Finset.sum_congr rfl; intro x _
        rw [show x + 1 + 1 = x + 2 by omega, pow_add]; norm_num
      rw [hsum_eq]; ring
    rw [hcancel]
    apply Finset.sum_congr rfl; intro k _
    have hden : (((k + 1) * (k + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have habs : ((m + 3 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (Nat.choose (m + 1) k : ℂ) =
        (((k + 1) * (k + 2) : ℕ) : ℂ) * (Nat.choose (m + 3) (k + 2) : ℂ) := by
      have h1 := mul_choose_succ_eq_lp (m + 1) k
      have h2 := mul_choose_succ_eq_lp (m + 2) (k + 1)
      have hnat : (m + 3) * (m + 2) * Nat.choose (m + 1) k =
          ((k + 1) * (k + 2)) * Nat.choose (m + 3) (k + 2) := by
        calc (m + 3) * (m + 2) * Nat.choose (m + 1) k
            = (m + 3) * ((m + 2) * Nat.choose (m + 1) k) := by ring
          _ = (m + 3) * ((k + 1) * Nat.choose (m + 2) (k + 1)) := by rw [h1]
          _ = (k + 1) * ((m + 3) * Nat.choose (m + 2) (k + 1)) := by ring
          _ = (k + 1) * ((k + 2) * Nat.choose (m + 3) (k + 2)) := by rw [h2]
          _ = ((k + 1) * (k + 2)) * Nat.choose (m + 3) (k + 2) := by ring
      exact_mod_cast hnat
    rw [pow_add]
    field_simp [hden]
    exact habs
  have hmul := congrArg (fun x => z ^ (m + 3) * x) hcore
  have hzpow : z ^ (m + 3) * (1 - z⁻¹) ^ (m + 3) = (z - 1) ^ (m + 3) := by
    rw [← mul_pow]; congr 1; rw [mul_sub, mul_one, mul_inv_cancel₀ hz]
  have hzm2 : z ^ (m + 3) * z⁻¹ = z ^ (m + 2) := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  have hzm1' : z ^ (m + 3) * (z⁻¹) ^ 2 = z ^ (m + 1) := by
    rw [show m + 3 = (m + 1) + 2 by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  calc ((m + 3 : ℕ) : ℂ) * (∑ k ∈ Finset.range (m + 3), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
        elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then (1 : ℂ) else z⁻¹) k) *
        (((m + 2 : ℕ) : ℂ) * z ^ (m + 1))
      = z ^ (m + 3) * (((m + 3 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (z⁻¹) ^ 2 *
          (∑ k ∈ Finset.range (m + 3), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
            elemSym (m + 2) (fun i : Fin (m + 2) => if i.val = m + 1 then (1 : ℂ) else z⁻¹) k)) := by
          rw [← hzm1']; ring
    _ = z ^ (m + 3) * (((m + 3 : ℕ) : ℂ) * z⁻¹ - 1 + (1 - z⁻¹) ^ (m + 3)) := hmul
    _ = ((m + 3 : ℕ) : ℂ) * (z ^ (m + 3) * z⁻¹) - z ^ (m + 3) + z ^ (m + 3) * (1 - z⁻¹) ^ (m + 3) := by ring
    _ = ((m + 3 : ℕ) : ℂ) * z ^ (m + 2) - z ^ (m + 3) + (z - 1) ^ (m + 3) := by rw [hzm2, hzpow]

/-! ### Part 2: Exact 20-Square Rational SOS Certificate for Degree `n = 6` (`w = (1, 1, 1, 1, z)`) -/

/-- The cleared polynomial `F_6(u, y) := 125 * |z|^8 * (Φ_{6,2}(1,1,1,1,z) - 1)` for `z = (1 + u) + i y`. -/
def F6Poly (u y : ℝ) : ℝ :=
  let r2 := (1 + u) ^ 2 + y ^ 2
  let q1_re := 5 - u
  let q1_im := -y
  let z2_re := (1 + u) ^ 2 - y ^ 2
  let z2_im := 2 * (1 + u) * y
  let z3_re := z2_re * (1 + u) - z2_im * y
  let z3_im := z2_re * y + z2_im * (1 + u)
  let z4_re := z2_re ^ 2 - z2_im ^ 2
  let z4_im := 2 * z2_re * z2_im
  let qz_re := 15 * z4_re - 20 * z3_re + 15 * z2_re - 6 * (1 + u) + 1
  let qz_im := 15 * z4_im - 20 * z3_im + 15 * z2_im - 6 * y
  4 * r2 ^ 4 * (q1_re ^ 2 + q1_im ^ 2) + (qz_re ^ 2 + qz_im ^ 2) - 125 * r2 ^ 4

/-- The 18-square nonnegative residual `F6Rest(u, y) = F_6(u, y) - c_u * u^2 - c_y * y^2`. -/
noncomputable def F6Rest (u y : ℝ) : ℝ :=
  ((182 : ℝ) / (5 : ℝ)) * (u * y ^ 4 + ((-269 : ℝ) / (455 : ℝ)) * (u ^ 3 * y ^ 2) + ((37 : ℝ) / (3640 : ℝ)) * (u ^ 5) + ((41 : ℝ) / (1820 : ℝ)) * (y ^ 4) + ((-1 : ℝ) / (182 : ℝ)) * (u ^ 2 * y ^ 2) + ((1 : ℝ) / (7 : ℝ)) * (u ^ 4) + ((1073 : ℝ) / (1820 : ℝ)) * (u * y ^ 2) + ((57 : ℝ) / (140 : ℝ)) * (u ^ 3) + ((779 : ℝ) / (1820 : ℝ)) * (y ^ 2) + ((639 : ℝ) / (1820 : ℝ)) * (u ^ 2) + ((73 : ℝ) / (728 : ℝ)) * (u)) ^ 2 +
  ((1579241 : ℝ) / (22750 : ℝ)) * (u ^ 3 * y ^ 2 + ((-116736 : ℝ) / (1579241 : ℝ)) * (u ^ 5) + ((-699226 : ℝ) / (1579241 : ℝ)) * (y ^ 4) + ((231635 : ℝ) / (1579241 : ℝ)) * (u ^ 2 * y ^ 2) + ((-65 : ℝ) / (4399 : ℝ)) * (u ^ 4) + ((-345178 : ℝ) / (1579241 : ℝ)) * (u * y ^ 2) + ((673933 : ℝ) / (3158482 : ℝ)) * (u ^ 3) + ((446606 : ℝ) / (1579241 : ℝ)) * (y ^ 2) + ((454901 : ℝ) / (1579241 : ℝ)) * (u ^ 2) + ((350255 : ℝ) / (3158482 : ℝ)) * (u)) ^ 2 +
  ((4569618057 : ℝ) / (1263392800 : ℝ)) * (u ^ 5 + ((-14630407894 : ℝ) / (4569618057 : ℝ)) * (y ^ 4) + ((-22469871892 : ℝ) / (4569618057 : ℝ)) * (u ^ 2 * y ^ 2) + ((-5216140760 : ℝ) / (4569618057 : ℝ)) * (u ^ 4) + ((-30422101894 : ℝ) / (4569618057 : ℝ)) * (u * y ^ 2) + ((-7738607258 : ℝ) / (1523206019 : ℝ)) * (u ^ 3) + ((-5568101506 : ℝ) / (4569618057 : ℝ)) * (y ^ 2) + ((-5825018718 : ℝ) / (1523206019 : ℝ)) * (u ^ 2) + ((-3686680343 : ℝ) / (4569618057 : ℝ)) * (u)) ^ 2 +
  ((19029835930556 : ℝ) / (114240451425 : ℝ)) * (y ^ 4 + ((7742052579311 : ℝ) / (19029835930556 : ℝ)) * (u ^ 2 * y ^ 2) + ((1421725325927 : ℝ) / (9514917965278 : ℝ)) * (u ^ 4) + ((25508407582213 : ℝ) / (38059671861112 : ℝ)) * (u * y ^ 2) + ((1193730183159 : ℝ) / (3459970169192 : ℝ)) * (u ^ 3) + ((-103540479917 : ℝ) / (1729985084596 : ℝ)) * (y ^ 2) + ((9792778623819 : ℝ) / (38059671861112 : ℝ)) * (u ^ 2) + ((251425591078 : ℝ) / (4757458982639 : ℝ)) * (u)) ^ 2 +
  ((79411288015685837 : ℝ) / (475745898263900 : ℝ)) * (u ^ 2 * y ^ 2 + ((8806602419458092 : ℝ) / (79411288015685837 : ℝ)) * (u ^ 4) + ((167631147986118225 : ℝ) / (158822576031371674 : ℝ)) * (u * y ^ 2) + ((62636324825733747 : ℝ) / (158822576031371674 : ℝ)) * (u ^ 3) + ((19149133088837367 : ℝ) / (79411288015685837 : ℝ)) * (y ^ 2) + ((55743855891058219 : ℝ) / (158822576031371674 : ℝ)) * (u ^ 2) + ((7279171569225511 : ℝ) / (79411288015685837 : ℝ)) * (u)) ^ 2 +
  ((77017927784932162619 : ℝ) / (3970564400784291850 : ℝ)) * (u ^ 4 + ((77695141070253630247 : ℝ) / (154035855569864325238 : ℝ)) * (u * y ^ 2) + ((112836742512826342888 : ℝ) / (77017927784932162619 : ℝ)) * (u ^ 3) + ((29221254911651176328 : ℝ) / (77017927784932162619 : ℝ)) * (y ^ 2) + ((99261104476015057941 : ℝ) / (154035855569864325238 : ℝ)) * (u ^ 2) + ((11825630075408819263 : ℝ) / (154035855569864325238 : ℝ)) * (u)) ^ 2 +
  ((120904263169133575261361 : ℝ) / (1925448194623304065475 : ℝ)) * (u * y ^ 2 + ((17294032892201743792311 : ℝ) / (241808526338267150522722 : ℝ)) * (u ^ 3) + ((168942389490186546930679 : ℝ) / (241808526338267150522722 : ℝ)) * (y ^ 2) + ((77056885287454469646441 : ℝ) / (483617052676534301045444 : ℝ)) * (u ^ 2) + ((17726216714573204100311 : ℝ) / (241808526338267150522722 : ℝ)) * (u)) ^ 2 +
  ((255858313537937063469998519 : ℝ) / (12090426316913357526136100 : ℝ)) * (u ^ 3 + ((-3350825473552850945448894 : ℝ) / (255858313537937063469998519 : ℝ)) * (y ^ 2) + ((655231959867330496848280635 : ℝ) / (511716627075874126939997038 : ℝ)) * (u ^ 2) + ((104748463879907503365436865 : ℝ) / (255858313537937063469998519 : ℝ)) * (u)) ^ 2 +
  ((22004079229586991020357816061 : ℝ) / (25585831353793706346999851900 : ℝ)) * (y ^ 2 + ((-14268354294493106996875307533 : ℝ) / (44008158459173982040715632122 : ℝ)) * (u ^ 2) + ((-3202543746422733493173518918 : ℝ) / (22004079229586991020357816061 : ℝ)) * (u)) ^ 2 +
  ((12595422887264542819899117283087 : ℝ) / (8801631691834796408143126424400 : ℝ)) * (u ^ 2 + ((7739130989852503483233724684876 : ℝ) / (12595422887264542819899117283087 : ℝ)) * (u)) ^ 2 +
  (4 : ℝ) * (y ^ 5 + ((-41 : ℝ) / (20 : ℝ)) * (u ^ 2 * y ^ 3) + ((31 : ℝ) / (50 : ℝ)) * (u ^ 4 * y) + ((-241 : ℝ) / (200 : ℝ)) * (u * y ^ 3) + ((19 : ℝ) / (200 : ℝ)) * (u ^ 3 * y) + ((-4 : ℝ) / (25 : ℝ)) * (y ^ 3) + ((-29 : ℝ) / (40 : ℝ)) * (u ^ 2 * y) + ((-81 : ℝ) / (200 : ℝ)) * (u * y) + ((-7 : ℝ) / (200 : ℝ)) * (y)) ^ 2 +
  ((6127 : ℝ) / (100 : ℝ)) * (u ^ 2 * y ^ 3 + ((-8178 : ℝ) / (30635 : ℝ)) * (u ^ 4 * y) + ((469 : ℝ) / (5570 : ℝ)) * (u * y ^ 3) + ((-14941 : ℝ) / (61270 : ℝ)) * (u ^ 3 * y) + ((-11116 : ℝ) / (30635 : ℝ)) * (y ^ 3) + ((-133 : ℝ) / (12254 : ℝ)) * (u ^ 2 * y) + ((13719 : ℝ) / (61270 : ℝ)) * (u * y) + ((7593 : ℝ) / (61270 : ℝ)) * (y)) ^ 2 +
  ((189907689 : ℝ) / (7658750 : ℝ)) * (u ^ 4 * y + ((-77463716 : ℝ) / (189907689 : ℝ)) * (u * y ^ 3) + ((6167608 : ℝ) / (63302563 : ℝ)) * (u ^ 3 * y) + ((-61101682 : ℝ) / (189907689 : ℝ)) * (y ^ 3) + ((-179364260 : ℝ) / (189907689 : ℝ)) * (u ^ 2 * y) + ((-14500456 : ℝ) / (189907689 : ℝ)) * (u * y) + ((36254593 : ℝ) / (189907689 : ℝ)) * (y)) ^ 2 +
  ((74814479764 : ℝ) / (189907689 : ℝ)) * (u * y ^ 3 + ((1372096358559 : ℝ) / (3740723988200 : ℝ)) * (u ^ 3 * y) + ((303788810711 : ℝ) / (467590498525 : ℝ)) * (y ^ 3) + ((3658273713989 : ℝ) / (3740723988200 : ℝ)) * (u ^ 2 * y) + ((630304704553 : ℝ) / (935180997050 : ℝ)) * (u * y) + ((19386865547 : ℝ) / (149628959528 : ℝ)) * (y)) ^ 2 +
  ((22635496897474271 : ℝ) / (187036199410000 : ℝ)) * (u ^ 3 * y + ((616400442593072 : ℝ) / (22635496897474271 : ℝ)) * (y ^ 3) + ((32630093463600141 : ℝ) / (22635496897474271 : ℝ)) * (u ^ 2 * y) + ((14878916043361428 : ℝ) / (22635496897474271 : ℝ)) * (u * y) + ((2057617502352875 : ℝ) / (22635496897474271 : ℝ)) * (y)) ^ 2 +
  ((3150959101900164583 : ℝ) / (565887422436856775 : ℝ)) * (y ^ 3 + ((-5011669349196187464 : ℝ) / (3150959101900164583 : ℝ)) * (u ^ 2 * y) + ((-795902191735181451 : ℝ) / (900274029114332738 : ℝ)) * (u * y) + ((15698157822506047 : ℝ) / (450137014557166369 : ℝ)) * (y)) ^ 2 +
  ((16205051764466550543569 : ℝ) / (157547955095008229150 : ℝ)) * (u ^ 2 * y + ((20675368303244747086701 : ℝ) / (16205051764466550543569 : ℝ)) * (u * y) + ((6589316981657451339494 : ℝ) / (16205051764466550543569 : ℝ)) * (y)) ^ 2 +
  ((3089326751279415542761377 : ℝ) / (324101035289331010871380 : ℝ)) * (u * y + ((107672501142385241871356 : ℝ) / (177547514441345720848355 : ℝ)) * (y)) ^ 2

lemma F6Rest_nonneg (u y : ℝ) : 0 ≤ F6Rest u y := by
  unfold F6Rest
  positivity

set_option maxHeartbeats 800000 in
/-- **Exact 20-Square Rational SOS Identity** (pure `ring` verification, zero external tools):
    `F_6(u, y) = F6Rest(u, y) + c_u * u^2 + c_y * y^2`, where `c_u > 0`, `c_y > 0`,
    and `F6Rest(u, y)` is an explicit sum of 18 positive rational squares. -/
theorem F6Poly_eq_sos (u y : ℝ) :
    F6Poly u y = F6Rest u y + ((144144441008748881839237650401 : ℝ) / (125954228872645428198991172830870 : ℝ)) * u ^ 2 + ((79751077627992760712888 : ℝ) / (4438687861033643021208875 : ℝ)) * y ^ 2 := by
  unfold F6Poly F6Rest
  ring

/-- **Strict Global Positivity of `F_6(u, y)`**:
    `F_6(u, y) ≥ c_u * u^2 + c_y * y^2 ≥ 0` for all `u, y : ℝ`,
    with `F_6(u, y) = 0 ↔ u = 0 ∧ y = 0`. -/
theorem F6Poly_nonneg_and_eq_zero_iff (u y : ℝ) :
    0 ≤ F6Poly u y ∧ (F6Poly u y = 0 ↔ u = 0 ∧ y = 0) := by
  have hsos := F6Poly_eq_sos u y
  have hrest := F6Rest_nonneg u y
  have hcu : (0 : ℝ) < ((144144441008748881839237650401 : ℝ) / (125954228872645428198991172830870 : ℝ)) := by norm_num
  have hcy : (0 : ℝ) < ((79751077627992760712888 : ℝ) / (4438687861033643021208875 : ℝ)) := by norm_num
  have hu_nn : 0 ≤ ((144144441008748881839237650401 : ℝ) / (125954228872645428198991172830870 : ℝ)) * u ^ 2 := by positivity
  have hy_nn : 0 ≤ ((79751077627992760712888 : ℝ) / (4438687861033643021208875 : ℝ)) * y ^ 2 := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h0
    have hu2 : u ^ 2 = 0 := by nlinarith
    have hy2 : y ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp hu2, sq_eq_zero_iff.mp hy2⟩
  · rintro ⟨rfl, rfl⟩
    simp [F6Poly]; norm_num

/-- Exact link between `phiL2 6 (oneVarFamily 6 z) - 1` and `F6Poly (z.re - 1) z.im`. -/
lemma degree6_oneVar_phiL2_eq_F6Poly {z : ℂ} (hz : z ≠ 0) :
    125 * ‖z‖ ^ 8 * (phiL2 6 (oneVarFamily 6 z) - 1) = F6Poly (z.re - 1) z.im := by
  have hq1 : ∀ j : Fin 5, j.val ≠ 4 → (6 : ℂ) * dualSmaleQuotient 6 (oneVarFamily 6 z) j = (6 - z) / 5 := by
    intro j hj
    have := oneVarFamily_quotient_at_one (n := 6) (by omega) z j (by omega)
    simpa using this
  have hqz : (6 : ℂ) * dualSmaleQuotient 6 (oneVarFamily 6 z) ⟨4, by omega⟩ =
      (15 * z ^ 4 - 20 * z ^ 3 + 15 * z ^ 2 - 6 * z + 1) / (5 * z ^ 4) := by
    have h := oneVarFamily_quotient_at_z (n := 6) (by omega) hz
    have hnum : ((6 : ℂ) * z ^ 5 - z ^ 6 + (z - 1) ^ 6) =
        15 * z ^ 4 - 20 * z ^ 3 + 15 * z ^ 2 - 6 * z + 1 := by ring
    simpa [hnum] using h
  have hphi : phiL2 6 (oneVarFamily 6 z) =
      (1 / 5 : ℝ) * (4 * ‖(6 - z) / 5‖ ^ 2 + ‖(15 * z ^ 4 - 20 * z ^ 3 + 15 * z ^ 2 - 6 * z + 1) / (5 * z ^ 4)‖ ^ 2) := by
    unfold phiL2
    rw [Fin.sum_univ_five]
    have h0 := hq1 0 (by decide)
    have h1 := hq1 1 (by decide)
    have h2 := hq1 2 (by decide)
    have h3 := hq1 3 (by decide)
    have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
    have h6 : ((6 : ℕ) : ℂ) = 6 := by norm_num
    rw [h6, h0, h1, h2, h3, ← h4, hqz]
    norm_num; ring
  rw [hphi]
  have hnormz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm5 : ‖(5 : ℂ)‖ = 5 := by norm_num
  rw [norm_div, norm_div, norm_mul, norm_pow, hnorm5, div_pow, div_pow, mul_pow]
  have hnum_clear : 125 * ‖z‖ ^ 8 *
      (1 / 5 * (4 * (‖6 - z‖ ^ 2 / 5 ^ 2) +
        ‖15 * z ^ 4 - 20 * z ^ 3 + 15 * z ^ 2 - 6 * z + 1‖ ^ 2 / (5 ^ 2 * (‖z‖ ^ 4) ^ 2)) - 1) =
      4 * (‖z‖ ^ 2) ^ 4 * ‖6 - z‖ ^ 2 +
        ‖15 * z ^ 4 - 20 * z ^ 3 + 15 * z ^ 2 - 6 * z + 1‖ ^ 2 - 125 * (‖z‖ ^ 2) ^ 4 := by
    field_simp [hnormz]; ring
  rw [hnum_clear, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [F6Poly, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, pow_succ, pow_zero]
  norm_num
  ring

/-- **Global `L^2` Dual Smale Theorem for the Degree-6 Critical 1-Complex-Variable Family**:
    For EVERY `z ∈ ℂ \ {0}`, `1 ≤ Φ_{6,2}(1, 1, 1, 1, z)`, with strict equality iff `z = 1`. -/
theorem degree6_oneVar_L2_global {z : ℂ} (hz : z ≠ 0) :
    1 ≤ phiL2 6 (oneVarFamily 6 z) ∧ (phiL2 6 (oneVarFamily 6 z) = 1 ↔ z = 1) := by
  have hid := degree6_oneVar_phiL2_eq_F6Poly hz
  have hF := F6Poly_nonneg_and_eq_zero_iff (z.re - 1) z.im
  have hfac_pos : (0 : ℝ) < 125 * ‖z‖ ^ 8 := by
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz
    positivity
  have hge1 : 1 ≤ phiL2 6 (oneVarFamily 6 z) := by nlinarith [hF.1]
  refine ⟨hge1, ?_⟩
  constructor
  · intro heq
    have hF0 : F6Poly (z.re - 1) z.im = 0 := by rw [← hid, heq]; ring
    rcases hF.2.mp hF0 with ⟨hu, hy⟩
    exact Complex.ext (by simpa using (sub_eq_zero.mp hu)) (by simpa using hy)
  · intro hz1
    subst hz1
    have hF0 : F6Poly ((1 : ℂ).re - 1) (1 : ℂ).im = 0 := by
      apply hF.2.mpr; simp
    have hmul0 : 125 * ‖(1 : ℂ)‖ ^ 8 * (phiL2 6 (oneVarFamily 6 1) - 1) = 0 := by
      rw [hid, hF0]
    have h125 : (125 : ℝ) * ‖(1 : ℂ)‖ ^ 8 ≠ 0 := by norm_num
    have := (mul_eq_zero.mp hmul0).resolve_left h125
    linarith

/-- **LITERAL `P : ℂ[X]` THEOREM (Global `L^2` Dual Smale for Sextics with a Multiplicity-≥4 Critical Point)**:
    For EVERY normalized degree-6 polynomial `P : ℂ[X]` (`P(0) = 0`, `P'(z) = (1 - a*z)^4 * (1 - b*z)`
    with `a, b ≠ 0`):
      1. `1 ≤ polyPhiLp 6 2 P`, and
      2. `polyPhiLp 6 2 P = 1 ↔ a = b` (i.e., `P` is the unique extremal sextic). -/
theorem degree6_oneVar_L2_global_polynomial (P : ℂ[X])
    (hP0 : P.eval 0 = 0)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hderiv : derivative P = (1 - C a * X) ^ 4 * (1 - C b * X)) :
    1 ≤ polyPhiLp 6 2 P ∧ (polyPhiLp 6 2 P = 1 ↔ a = b) := by
  set z : ℂ := b / a
  have hz : z ≠ 0 := div_ne_zero hb ha
  set w : Fin 5 → ℂ := fun k => a * oneVarFamily 6 z k
  have hw : ∀ k : Fin 5, w k ≠ 0 := by
    intro k; dsimp [w, oneVarFamily]; split_ifs
    · exact mul_ne_zero ha hz
    · simpa using ha
  have hderiv_w : derivative P = derivative (polyFromInvCrits 6 w) := by
    apply Polynomial.funext; intro t
    rw [hderiv, derivative_polyFromInvCrits]
    have hev : (∑ m ∈ Finset.range 6, C ((-1 : ℂ) ^ m * elemSym 5 w m) * X ^ m).eval t =
        ∑ m ∈ Finset.range 6, (-1 : ℂ) ^ m * elemSym 5 w m * t ^ m := by
      change (Polynomial.evalRingHom t) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
    rw [hev, ← prod_one_sub_eq_sum_elemSym, Fin.prod_univ_five]
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X, w, oneVarFamily]
    have hab : a * z = b := mul_div_cancel₀ b ha
    norm_num
    rw [hab]; ring
  have hP : P = polyFromInvCrits 6 w :=
    eq_of_derivative_eq_of_eval_zero P (polyFromInvCrits 6 w) hderiv_w (by rw [hP0, polyFromInvCrits_eval_zero])
  have hroots : (derivative P).roots = (List.ofFn (fun k : Fin 5 => (w k)⁻¹) : Multiset ℂ) := by
    have hfac_a : 1 - C a * X = C (-a) * (X - C a⁻¹) := by
      apply Polynomial.funext; intro t
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      field_simp [ha]; ring
    have hfac_b : 1 - C b * X = C (-b) * (X - C b⁻¹) := by
      apply Polynomial.funext; intro t
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      field_simp [hb]; ring
    rw [hderiv, hfac_a, hfac_b, mul_pow, ← C_pow]
    have hne_c : C ((-a) ^ 4) * (X - C a⁻¹) ^ 4 ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 4 (neg_ne_zero.mpr ha)))
        (pow_ne_zero 4 (Polynomial.X_sub_C_ne_zero _))
    have hne_b : C (-b) * (X - C b⁻¹) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hb)) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero hne_c hne_b),
      Polynomial.roots_C_mul _ (pow_ne_zero 4 (neg_ne_zero.mpr ha)),
      Polynomial.roots_C_mul _ (neg_ne_zero.mpr hb),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    have hab : a * z = b := mul_div_cancel₀ b ha
    have hw0 : w 0 = a := by simp [w, oneVarFamily]
    have hw1 : w 1 = a := by simp [w, oneVarFamily]
    have hw2 : w 2 = a := by simp [w, oneVarFamily]
    have hw3 : w 3 = a := by simp [w, oneVarFamily]
    have hw4 : w 4 = b := by simp [w, oneVarFamily, hab]
    have hlist : List.ofFn (fun k : Fin 5 => (w k)⁻¹) = [a⁻¹, a⁻¹, a⁻¹, a⁻¹, b⁻¹] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      change [(w 0)⁻¹, (w 1)⁻¹, (w 2)⁻¹, (w 3)⁻¹, (w 4)⁻¹] = _
      rw [hw0, hw1, hw2, hw3, hw4]
    rw [hlist]
    change (4 : ℕ) • ({a⁻¹} : Multiset ℂ) + {b⁻¹} = a⁻¹ ::ₘ a⁻¹ ::ₘ a⁻¹ ::ₘ a⁻¹ ::ₘ b⁻¹ ::ₘ 0
    simp only [succ_nsmul, zero_nsmul, zero_add, Multiset.singleton_add, Multiset.cons_add]
    rfl
  rw [polyPhiLp_eq_phiLp (n := 6) 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hsc : phiL2 6 w = phiL2 6 (oneVarFamily 6 z) := phiL2_scale (n := 6) (oneVarFamily 6 z) ha
  rw [hsc]
  have hmain := degree6_oneVar_L2_global hz
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  dsimp [z]
  rw [div_eq_one_iff_eq ha, eq_comm]

end DualSmaleLp
