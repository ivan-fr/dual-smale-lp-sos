/-
  DualSmaleLp/AllNPhaseTransition.lean

  The Master All-(n, p) Phase-Transition Theorem for the L^p Dual Smale Mean Value Functional:

  For EVERY degree `n ≥ 3`, EVERY real exponent `p : ℝ`, and EVERY centered perturbation
  `δ : Fin (n - 1) → ℂ` (`∑ k, δ k = 0`), letting `w_ε(k) = 1 + ε * δ k`:

  1. Exact all-`n` shift identity:
       n * Q_j(1 + η) = ∑_{r=0}^{n-1} ((-1)^r / C(n - 1, r)) * e_r(η).

  2. Exact all-`n` cancellation of `δ_j^2` at 2nd order:
       n * Q_j(1 + ε * δ) = 1 + ε * δ_j - (ε^2 / ((n - 1)*(n - 2))) * ∑_k δ_k^2 + ε^3 * R_j(ε)
     with `R_j` continuous at `0`.

  3. **MASTER PHASE-TRANSITION THEOREM**:
       lim_{ε → 0, ε ≠ 0} (Φ_{n,p}(1 + ε * δ) - 1) / ε^2
         = (p / (2 * (n - 1))) *
             ((((p - 1) * (n - 2) - 2) / (n - 2)) * ∑_k (Re δ_k)^2
              + (n / (n - 2)) * ∑_k (Im δ_k)^2).

  4. Corollaries (including literal `P : ℂ[X]` existence theorems):
     - Exact threshold `p_c(n) = n / (n - 2) = 1 + 2 / (n - 2)`:
       * Supercritical (`p > n / (n - 2)`): strict local minimum along EVERY non-zero centered `δ`.
       * Subcritical (`0 < p < n / (n - 2)`): explicit normalized polynomial `P : ℂ[X]` of degree `n`
         with `polyPhiLp n p P < 1` (refuting the `L^p` conjecture for ALL `n ≥ 3`, `0 < p < n/(n-2)`).
     - `L^1` Dual Smale (`p = 1`) FAILS for ALL `n ≥ 3` (literal `P : ℂ[X]` counterexample).
     - `L^2` Dual Smale (`p = 2`) FAILS at `n = 3`, is degenerate at `n = 4`, and is strictly
       locally minimal for ALL `n ≥ 5`.
     - `L^4` Dual Smale (`p = 4`) is strictly locally minimal for ALL `n ≥ 3`.
     - Equal-modulus tangential directions (`Re δ_k = 0`) are strictly locally minimal for ALL
       `n ≥ 3` and ALL `p > 0`.
-/

import DualSmaleLp.Defs
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped BigOperators Topology
open Polynomial Complex Filter

namespace DualSmaleLp

/-! ### Part 1: Exact All-`n` Shift Identity & Beta-Binomial Recurrence -/

/-- Exact all-`N` shift identity for elementary symmetric polynomials:
    `e_m(1 + η) = ∑_{r=0}^{m} C(N - r, m - r) * e_r(η)`. -/
theorem elemSym_one_add (N : ℕ) (η : Fin N → ℂ) :
    ∀ m : ℕ, elemSym N (fun k => 1 + η k) m =
      ∑ r ∈ Finset.range (m + 1), (Nat.choose (N - r) (m - r) : ℂ) * elemSym N η r := by
  induction N with
  | zero =>
    intro m
    cases m with
    | zero => simp [elemSym]
    | succ m =>
      rw [Finset.sum_range_succ']
      simp [elemSym]
  | succ N ih =>
    intro m
    cases m with
    | zero => simp [elemSym]
    | succ m =>
      simp only [elemSym]
      rw [ih (fun i => η i.castSucc) (m + 1), ih (fun i => η i.castSucc) m]
      set η' : Fin N → ℂ := fun i => η i.castSucc
      set a : ℂ := η (Fin.last N)
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, elemSym_zero_right, mul_one]
      have hsplit_rhs : ∑ s ∈ Finset.range (m + 1),
          (Nat.choose (N + 1 - (s + 1)) (m + 1 - (s + 1)) : ℂ) * elemSym (N + 1) η (s + 1) =
          (∑ s ∈ Finset.range (m + 1), (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' (s + 1)) +
          a * (∑ s ∈ Finset.range (m + 1), (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' s) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        simp only [elemSym]
        rw [show N + 1 - (s + 1) = N - s by omega, show m + 1 - (s + 1) = m - s by omega]; ring
      rw [hsplit_rhs]
      -- Now match the non-`a` parts:
      -- LHS non-`a` = ∑_{r=0}^{m+1} C(N - r, m + 1 - r) e_r(η') + ∑_{r=0}^{m} C(N - r, m - r) e_r(η')
      -- RHS non-`a` = ∑_{s=0}^{m} C(N - s, m - s) e_{s+1}(η') + C(N + 1, m + 1)
      have hmain : (∑ s ∈ Finset.range (m + 1), (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' (s + 1)) +
            (Nat.choose (N + 1) (m + 1) : ℂ) =
          (∑ r ∈ Finset.range (m + 2), (Nat.choose (N - r) (m + 1 - r) : ℂ) * elemSym N η' r) +
          (∑ r ∈ Finset.range (m + 1), (Nat.choose (N - r) (m - r) : ℂ) * elemSym N η' r) := by
        -- Split LHS sum at s = m (giving C(N-m, 0) * e_{m+1}) vs s < m;
        -- easier: peel r = 0 from both sums on RHS and r = m + 1 from first sum on RHS!
        conv_rhs =>
          rw [Finset.sum_range_succ' (fun r => (Nat.choose (N - r) (m + 1 - r) : ℂ) * elemSym N η' r) (m + 1)]
          rw [Finset.sum_range_succ' (fun r => (Nat.choose (N - r) (m - r) : ℂ) * elemSym N η' r) m]
        simp only [Nat.sub_zero, elemSym_zero_right, mul_one]
        -- Peel s = m from LHS sum
        rw [Finset.sum_range_succ (fun s => (Nat.choose (N - s) (m - s) : ℂ) * elemSym N η' (s + 1)) m]
        -- Peel k = m from first RHS sum
        rw [Finset.sum_range_succ (fun k => (Nat.choose (N - (k + 1)) (m + 1 - (k + 1)) : ℂ) * elemSym N η' (k + 1)) m]
        have hpascal0 : (Nat.choose (N + 1) (m + 1) : ℂ) =
            (Nat.choose N (m + 1) : ℂ) + (Nat.choose N m : ℂ) := by
          have hnat : Nat.choose (N + 1) (m + 1) = Nat.choose N (m + 1) + Nat.choose N m := by
            rw [Nat.choose_succ_succ, add_comm]
          exact_mod_cast hnat
        have hlast_eq : (Nat.choose (N - m) (m - m) : ℂ) * elemSym N η' (m + 1) =
            (Nat.choose (N - (m + 1)) (m + 1 - (m + 1)) : ℂ) * elemSym N η' (m + 1) := by
          simp
        have hmid : ∑ k ∈ Finset.range m, (Nat.choose (N - k) (m - k) : ℂ) * elemSym N η' (k + 1) =
            (∑ k ∈ Finset.range m, (Nat.choose (N - (k + 1)) (m + 1 - (k + 1)) : ℂ) * elemSym N η' (k + 1)) +
            (∑ k ∈ Finset.range m, (Nat.choose (N - (k + 1)) (m - (k + 1)) : ℂ) * elemSym N η' (k + 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          by_cases hkN : N < k + 1
          · rw [elemSym_eq_zero_of_lt N η' (k + 1) hkN]; ring
          · have hsub1 : N - k = (N - (k + 1)) + 1 := by omega
            have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
            have hsub3 : m + 1 - (k + 1) = m - k := by omega
            rw [hsub3, hsub1, hsub2]
            have hp : (Nat.choose ((N - (k + 1)) + 1) ((m - (k + 1)) + 1) : ℂ) =
                (Nat.choose (N - (k + 1)) ((m - (k + 1)) + 1) : ℂ) +
                (Nat.choose (N - (k + 1)) (m - (k + 1)) : ℂ) := by
              have hnat : Nat.choose ((N - (k + 1)) + 1) ((m - (k + 1)) + 1) =
                  Nat.choose (N - (k + 1)) ((m - (k + 1)) + 1) +
                  Nat.choose (N - (k + 1)) (m - (k + 1)) := by
                rw [Nat.choose_succ_succ, add_comm]
              exact_mod_cast hnat
            rw [hp]; ring
        linear_combination hpascal0 + hlast_eq + hmid
      linear_combination hmain

/-- Binomial absorption `(a + 1) * C(a, b) = (b + 1) * C(a + 1, b + 1)`. -/
private lemma choose_absorb (a b : ℕ) :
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

/-- Base case `r = 0` of the Beta-binomial sum:
    `∑_{j=0}^{M} (-1)^j / (j + 1) * C(M, j) = 1 / (M + 1)`. -/
private lemma beta_sum_zero (M : ℕ) :
    (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
      1 / ((M + 1 : ℕ) : ℂ) := by
  have hm1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  apply mul_left_cancel₀ hm1
  rw [mul_one_div_cancel hm1, Finset.mul_sum]
  have hterm : ∑ j ∈ Finset.range (M + 1),
      ((M + 1 : ℕ) : ℂ) * (((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℂ) ^ j * (Nat.choose (M + 1) (j + 1) : ℂ) := by
    apply Finset.sum_congr rfl; intro j _
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have habs : ((M + 1 : ℕ) : ℂ) * (Nat.choose M j : ℂ) =
        ((j + 1 : ℕ) : ℂ) * (Nat.choose (M + 1) (j + 1) : ℂ) := by
      exact_mod_cast choose_absorb M j
    field_simp [hj1]
    exact habs
  rw [hterm]
  have hbin : (0 : ℂ) = ∑ j ∈ Finset.range (M + 2), (-1 : ℂ) ^ j * (Nat.choose (M + 1) j : ℂ) := by
    have h0 : ((-1 : ℂ) + (1 : ℂ)) ^ (M + 1) = 0 := by norm_num
    rw [add_pow] at h0
    rw [← h0]
    apply Finset.sum_congr rfl; intro j _
    rw [one_pow, mul_one]
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have hneg : ∑ x ∈ Finset.range (M + 1), (-1 : ℂ) ^ (x + 1) * (Nat.choose (M + 1) (x + 1) : ℂ) =
      -(∑ x ∈ Finset.range (M + 1), (-1 : ℂ) ^ x * (Nat.choose (M + 1) (x + 1) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; rw [pow_succ]; ring
  rw [hneg] at hbin; linear_combination hbin

/-- **Exact All-`(r, M)` Beta-Binomial Sum Identity**:
    `∑_{j=0}^{M} ((-1)^(r+j) / (r + j + 1)) * C(M, j) = (-1)^r / ((r + M + 1) * C(r + M, r))`. -/
theorem beta_sum_choose (r : ℕ) : ∀ M : ℕ,
    (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
      (-1 : ℂ) ^ r / (((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ)) := by
  induction r with
  | zero =>
    intro M
    simpa using beta_sum_zero M
  | succ r ih =>
    intro M
    -- Recurrence S(r, M + 1) = S(r, M) + S(r + 1, M) via Pascal C(M + 1, j) = C(M, j) + C(M, j - 1)
    have hrec :
        (∑ j ∈ Finset.range (M + 2), ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) j : ℂ)) =
        (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) +
        (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) := by
      rw [Finset.sum_range_succ' (fun j => ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) j : ℂ)) (M + 1)]
      rw [Finset.sum_range_succ' (fun j => ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) M]
      rw [Finset.sum_range_succ (fun j => ((-1 : ℂ) ^ (r + (j + 1)) / ((r + (j + 1) + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) (j + 1) : ℂ)) M]
      rw [Finset.sum_range_succ (fun j => ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) M]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      have hmid : ∑ j ∈ Finset.range M,
          ((-1 : ℂ) ^ (r + (j + 1)) / ((r + (j + 1) + 1 : ℕ) : ℂ)) * (Nat.choose (M + 1) (j + 1) : ℂ) =
          (∑ j ∈ Finset.range M, ((-1 : ℂ) ^ (r + (j + 1)) / ((r + (j + 1) + 1 : ℕ) : ℂ)) * (Nat.choose M (j + 1) : ℂ)) +
          (∑ j ∈ Finset.range M, ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        have hp : (Nat.choose (M + 1) (j + 1) : ℂ) = (Nat.choose M (j + 1) : ℂ) + (Nat.choose M j : ℂ) := by
          have hnat : Nat.choose (M + 1) (j + 1) = Nat.choose M (j + 1) + Nat.choose M j := by
            rw [Nat.choose_succ_succ, add_comm]
          exact_mod_cast hnat
        rw [hp, show r + (j + 1) = r + 1 + j by omega]; ring
      rw [hmid, show r + (M + 1) = r + 1 + M by omega]; ring
    have hS : (∑ j ∈ Finset.range (M + 1), ((-1 : ℂ) ^ (r + 1 + j) / ((r + 1 + j + 1 : ℕ) : ℂ)) * (Nat.choose M j : ℂ)) =
        (-1 : ℂ) ^ r / (((r + (M + 1) + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ)) -
        (-1 : ℂ) ^ r / (((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ)) := by
      linear_combination -hrec + ih (M + 1) - ih M
    rw [hS]
    have hne2 : ((r + M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne3 : ((r + 1 + M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc1 : (Nat.choose (r + (M + 1)) r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hc2 : (Nat.choose (r + M) r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hc3 : (Nat.choose (r + 1 + M) (r + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hab1 : ((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ) =
        ((r + 1 : ℕ) : ℂ) * (Nat.choose (r + 1 + M) (r + 1) : ℂ) := by
      have h : (r + M + 1) * Nat.choose (r + M) r = (r + 1) * Nat.choose (r + 1 + M) (r + 1) := by
        simpa [show r + M + 1 = r + 1 + M by omega] using choose_absorb (r + M) r
      exact_mod_cast h
    have hab2 : ((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ) =
        ((M + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ) := by
      have h := choose_absorb (r + M) M
      have hs1 : Nat.choose (r + M) M = Nat.choose (r + M) r := by
        rw [← Nat.choose_symm (by omega : M ≤ r + M), show r + M - M = r by omega]
      have hs2 : Nat.choose (r + M + 1) (M + 1) = Nat.choose (r + (M + 1)) r := by
        rw [← Nat.choose_symm (by omega : M + 1 ≤ r + M + 1),
          show r + M + 1 - (M + 1) = r by omega, show r + M + 1 = r + (M + 1) by omega]
      rw [hs1, hs2] at h
      exact_mod_cast h
    have hcast_eq : ((r + (M + 1) + 1 : ℕ) : ℂ) = ((r + 1 + M + 1 : ℕ) : ℂ) := by
      congr 1; omega
    have hcast_sum : ((r + 1 + M + 1 : ℕ) : ℂ) = ((r + 1 : ℕ) : ℂ) + ((M + 1 : ℕ) : ℂ) := by
      push_cast; ring
    have hcore : (1 : ℂ) / (((r + 1 + M + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ)) -
        1 / (((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ)) =
        -1 / (((r + 1 + M + 1 : ℕ) : ℂ) * (Nat.choose (r + 1 + M) (r + 1) : ℂ)) := by
      field_simp [hne3, hne2, hc1, hc2, hc3]
      have hdiff : ((r + M + 1 : ℕ) : ℂ) * (Nat.choose (r + M) r : ℂ) -
          ((r + 1 + M + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ) =
          -((r + 1 : ℕ) : ℂ) * (Nat.choose (r + (M + 1)) r : ℂ) := by
        rw [hab2, hcast_sum]; ring
      linear_combination (Nat.choose (r + 1 + M) (r + 1) : ℂ) * hdiff +
        (Nat.choose (r + (M + 1)) r : ℂ) * hab1
    rw [hcast_eq, pow_succ]
    linear_combination (-1 : ℂ) ^ r * hcore

/-- **EXACT ALL-`n` FORMULA FOR `n * Q(1 + η)`**:
    For EVERY `n ≥ 2` and EVERY `η : Fin (n - 1) → ℂ`,
      `n * ∑_{m=0}^{n-1} ((-1)^m / (m + 1)) * e_m(1 + η) = ∑_{r=0}^{n-1} ((-1)^r / C(n - 1, r)) * e_r(η)`. -/
theorem n_mul_quotient_one_add {n : ℕ} (hn : 2 ≤ n) (η : Fin (n - 1) → ℂ) :
    (n : ℂ) * (∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) *
        elemSym (n - 1) (fun k => 1 + η k) m) =
      ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / (Nat.choose (n - 1) r : ℂ)) * elemSym (n - 1) η r := by
  have h1 : ∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) *
        elemSym (n - 1) (fun k => 1 + η k) m =
      ∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r := by
    apply Finset.sum_congr rfl; intro m _
    rw [elemSym_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [h1, Finset.mul_sum]
  -- Swap double sum over 0 ≤ r ≤ m < n:
  have hswap : (∑ m ∈ Finset.range n, (n : ℂ) * ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r) =
      ∑ r ∈ Finset.range n,
        ((n : ℂ) * ∑ j ∈ Finset.range (n - 1 - r + 1),
          ((-1 : ℂ) ^ (r + j) / ((r + j + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) j : ℂ)) *
          elemSym (n - 1) η r := by
    -- Express both as sum over `r ∈ range n, m ∈ range n` with `if r ≤ m`
    have hL : (∑ m ∈ Finset.range n, (n : ℂ) * ∑ r ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r) =
        ∑ m ∈ Finset.range n, ∑ r ∈ Finset.range n,
          if r ≤ m then (n : ℂ) * (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) *
            (Nat.choose (n - 1 - r) (m - r) : ℂ) * elemSym (n - 1) η r) else 0 := by
      apply Finset.sum_congr rfl; intro m hm
      have hmn : m < n := Finset.mem_range.mp hm
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
      · intro r _; rfl
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter]
    -- Bijection j ↦ r + j from range (n - 1 - r + 1) to filter (r ≤ ·) (range n)
    symm
    refine Finset.sum_bij (fun j _ => r + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢; omega
    · intro j1 _ j2 _ h; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rw [show r + j - r = j by omega]; ring
  rw [hswap]
  apply Finset.sum_congr rfl; intro r hr
  have hrn : r ≤ n - 1 := by have := Finset.mem_range.mp hr; omega
  have hbeta := beta_sum_choose r (n - 1 - r)
  have hadd1 : r + (n - 1 - r) + 1 = n := by omega
  have hadd2 : r + (n - 1 - r) = n - 1 := by omega
  rw [hadd1, hadd2] at hbeta
  rw [hbeta]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (Nat.choose (n - 1) r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hrn))
  congr 1
  field_simp [hn_ne, hc_ne]

/-! ### Part 2: Exact Second-Order Cancellation of `δ_j^2` for All `n ≥ 3` -/

/-- Exact identity `2 * e_2(v) = (∑ v)^2 - ∑ v^2` for all `N`. -/
lemma two_mul_elemSym_two (N : ℕ) (v : Fin N → ℂ) :
    2 * elemSym N v 2 = (∑ k : Fin N, v k) ^ 2 - ∑ k : Fin N, (v k) ^ 2 := by
  induction N with
  | zero => simp [elemSym]
  | succ N ih =>
    simp only [elemSym, Fin.sum_univ_castSucc, elemSym_one_right]
    have h := ih (fun i => v i.castSucc)
    linear_combination h

/-- Helper: finite sum of complex `ContinuousAt` functions. -/
private lemma continuousAt_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- **Exact All-`n` Perturbation Formula with Analytic `ε^3` Remainder**:
    For `n ≥ 3`, centered `δ : Fin (n - 1) → ℂ` (`∑ k, δ k = 0`), and `j : Fin (n - 1)`,
    there exists a function `R : ℝ → ℂ` continuous at `0` such that for all `ε : ℝ` with
    `1 + ε * δ j ≠ 0`:
      `n * Q_j(1 + ε * δ) = 1 + ε * δ j - ε^2 * (∑ k, δ k ^ 2) / ((n - 1) * (n - 2)) + ε^3 * R ε`. -/
theorem n_mul_quotient_perturbation_exact {n : ℕ} (hn : 3 ≤ n)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0) (j : Fin (n - 1)) :
    ∃ R : ℝ → ℂ, ContinuousAt R 0 ∧
      ∀ ε : ℝ, 1 + (ε : ℂ) * δ j ≠ 0 →
        (n : ℂ) * dualSmaleQuotient n (fun k => 1 + (ε : ℂ) * δ k) j =
          1 + (ε : ℂ) * δ j -
          ((ε : ℂ) ^ 2 * ∑ k : Fin (n - 1), (δ k) ^ 2) / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) +
          (ε : ℂ) ^ 3 * R ε := by
  set S2 : ℂ := ∑ k : Fin (n - 1), (δ k) ^ 2
  set d_diff : Fin (n - 1) → ℂ := fun k => δ k - δ j
  set N1 : ℂ := ((n - 1 : ℕ) : ℂ)
  set N2 : ℂ := ((n - 2 : ℕ) : ℂ)
  have hN1 : N1 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : N2 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let R : ℝ → ℂ := fun ε =>
    let d := (1 : ℂ) + (ε : ℂ) * δ j
    (-(δ j) ^ 3) / d ^ 2 +
    (S2 / (N1 * N2)) * (δ j * (2 + (ε : ℂ) * δ j)) / d ^ 2 +
    (1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
      ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
        ((ε : ℂ) / d) ^ s * elemSym (n - 1) d_diff (s + 3)
  refine ⟨R, ?_, ?_⟩
  · -- Continuity of R at 0 (every denominator evaluates to 1 ≠ 0 at ε = 0)
    have hd_cont : ContinuousAt (fun ε : ℝ => (1 : ℂ) + (ε : ℂ) * δ j) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hd0 : (1 : ℂ) + ((0 : ℝ) : ℂ) * δ j ≠ 0 := by simp
    have hinv1 : ContinuousAt (fun ε : ℝ => ((1 : ℂ) + (ε : ℂ) * δ j)⁻¹) 0 :=
      hd_cont.inv₀ hd0
    have hinv2 : ContinuousAt (fun ε : ℝ => (((1 : ℂ) + (ε : ℂ) * δ j) ^ 2)⁻¹) 0 :=
      (hd_cont.pow 2).inv₀ (pow_ne_zero 2 hd0)
    have hinv3 : ContinuousAt (fun ε : ℝ => (((1 : ℂ) + (ε : ℂ) * δ j) ^ 3)⁻¹) 0 :=
      (hd_cont.pow 3).inv₀ (pow_ne_zero 3 hd0)
    have h1 : ContinuousAt (fun ε : ℝ => (-(δ j) ^ 3) / ((1 : ℂ) + (ε : ℂ) * δ j) ^ 2) 0 := by
      have heq : (fun ε : ℝ => (-(δ j) ^ 3) / ((1 : ℂ) + (ε : ℂ) * δ j) ^ 2) =
          fun ε : ℝ => (-(δ j) ^ 3) * (((1 : ℂ) + (ε : ℂ) * δ j) ^ 2)⁻¹ := by ext ε; rw [div_eq_mul_inv]
      rw [heq]; exact continuousAt_const.mul hinv2
    have h2_num : ContinuousAt (fun ε : ℝ => (S2 / (N1 * N2)) * (δ j * (2 + (ε : ℂ) * δ j))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
    have h2 : ContinuousAt (fun ε : ℝ => (S2 / (N1 * N2)) * (δ j * (2 + (ε : ℂ) * δ j)) /
        ((1 : ℂ) + (ε : ℂ) * δ j) ^ 2) 0 := by
      have heq : (fun ε : ℝ => (S2 / (N1 * N2)) * (δ j * (2 + (ε : ℂ) * δ j)) /
          ((1 : ℂ) + (ε : ℂ) * δ j) ^ 2) =
          fun ε : ℝ => (S2 / (N1 * N2)) * (δ j * (2 + (ε : ℂ) * δ j)) *
            (((1 : ℂ) + (ε : ℂ) * δ j) ^ 2)⁻¹ := by ext ε; rw [div_eq_mul_inv]
      rw [heq]; exact h2_num.mul hinv2
    have hsum_cont : ContinuousAt (fun ε : ℝ => ∑ s ∈ Finset.range (n - 3),
        ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
          ((ε : ℂ) / ((1 : ℂ) + (ε : ℂ) * δ j)) ^ s * elemSym (n - 1) d_diff (s + 3)) 0 := by
      refine continuousAt_finset_sum_c _ (fun s _ => ?_)
      have hdiv : ContinuousAt (fun ε : ℝ => (ε : ℂ) / ((1 : ℂ) + (ε : ℂ) * δ j)) 0 := by
        have heq : (fun ε : ℝ => (ε : ℂ) / ((1 : ℂ) + (ε : ℂ) * δ j)) =
            fun ε : ℝ => (ε : ℂ) * ((1 : ℂ) + (ε : ℂ) * δ j)⁻¹ := by ext ε; rw [div_eq_mul_inv]
        rw [heq]; exact Complex.continuous_ofReal.continuousAt.mul hinv1
      exact (continuousAt_const.mul (hdiv.pow s)).mul continuousAt_const
    have h3 : ContinuousAt (fun ε : ℝ => (1 / ((1 : ℂ) + (ε : ℂ) * δ j) ^ 3) *
        ∑ s ∈ Finset.range (n - 3),
          ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
            ((ε : ℂ) / ((1 : ℂ) + (ε : ℂ) * δ j)) ^ s * elemSym (n - 1) d_diff (s + 3)) 0 := by
      have heq : (fun ε : ℝ => (1 / ((1 : ℂ) + (ε : ℂ) * δ j) ^ 3) *
          ∑ s ∈ Finset.range (n - 3),
            ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
              ((ε : ℂ) / ((1 : ℂ) + (ε : ℂ) * δ j)) ^ s * elemSym (n - 1) d_diff (s + 3)) =
          fun ε : ℝ => (((1 : ℂ) + (ε : ℂ) * δ j) ^ 3)⁻¹ *
            ∑ s ∈ Finset.range (n - 3),
              ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
                ((ε : ℂ) / ((1 : ℂ) + (ε : ℂ) * δ j)) ^ s * elemSym (n - 1) d_diff (s + 3) := by
        ext ε; rw [one_div]
      rw [heq]; exact hinv3.mul hsum_cont
    exact (h1.add h2).add h3
  · -- Exact algebraic equality for every ε with 1 + ε * δ j ≠ 0
    intro ε hd
    set d : ℂ := 1 + (ε : ℂ) * δ j
    set t : ℂ := (ε : ℂ) / d
    have hratio : (fun k : Fin (n - 1) => (1 + (ε : ℂ) * δ k) / (1 + (ε : ℂ) * δ j)) =
        fun k => 1 + d_diff k * t := by
      ext k
      have hd' : (1 : ℂ) + (ε : ℂ) * δ j ≠ 0 := hd
      dsimp only [d_diff, t, d]
      field_simp [hd']
      ring
    unfold dualSmaleQuotient
    rw [hratio, n_mul_quotient_one_add (by omega : 2 ≤ n)]
    have hscale : ∀ r, elemSym (n - 1) (fun k => d_diff k * t) r = elemSym (n - 1) d_diff r * t ^ r :=
      fun r => elemSym_mul_scale (n - 1) d_diff t r
    -- Peel off r = 0, 1, 2 from Finset.range n without changing the type Fin (n - 1)
    have hrng : Finset.range n = Finset.range ((n - 3) + 3) := by congr 1; omega
    rw [hrng, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [hscale, elemSym_zero_right, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      div_one, mul_one, zero_add, pow_one, Nat.choose_one_right]
    have he1 : elemSym (n - 1) d_diff 1 = -(N1 * δ j) := by
      rw [elemSym_one_right]
      simp only [d_diff, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, zero_sub, N1]
    have he2 : 2 * elemSym (n - 1) d_diff 2 = N1 * N2 * (δ j) ^ 2 - S2 := by
      rw [two_mul_elemSym_two]
      have hs1 : ∑ k : Fin (n - 1), d_diff k = -(N1 * δ j) := by
        simp only [d_diff, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, zero_sub, N1]
      have hs2 : ∑ k : Fin (n - 1), (d_diff k) ^ 2 = S2 + N1 * (δ j) ^ 2 := by
        have hexp : ∑ k : Fin (n - 1), (d_diff k) ^ 2 =
            (∑ k : Fin (n - 1), (δ k) ^ 2) - 2 * δ j * (∑ k : Fin (n - 1), δ k) +
            ∑ _k : Fin (n - 1), (δ j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; dsimp [d_diff]; ring
        rw [hexp, hsum, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hs1, hs2]
      have hcast : N1 = N2 + 1 := by
        dsimp [N1, N2]
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast]; ring
    have hc2 : (Nat.choose (n - 1) 2 : ℂ) = N1 * N2 / 2 := by
      have hnat : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
        rw [Nat.choose_two_right, show n - 1 - 1 = n - 2 by omega]
        have heven : 2 ∣ (n - 1) * (n - 2) := by
          rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨(n - 1) * k, by rw [hk]; ring⟩
          · have h1 : n - 1 = 2 * (k + 1) := by omega
            exact ⟨(k + 1) * (n - 2), by rw [h1]; ring⟩
        exact Nat.mul_div_cancel' heven
      have hcast : (2 : ℂ) * (Nat.choose (n - 1) 2 : ℂ) = N1 * N2 := by
        dsimp [N1, N2]; exact_mod_cast hnat
      linear_combination hcast / 2
    have htail : (∑ x ∈ Finset.range (n - 3),
          (-1 : ℂ) ^ (x + 1 + 1 + 1) / (Nat.choose (n - 1) (x + 1 + 1 + 1) : ℂ) *
            (elemSym (n - 1) d_diff (x + 1 + 1 + 1) * t ^ (x + 1 + 1 + 1))) =
        (ε : ℂ) ^ 3 * ((1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
          ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
            ((ε : ℂ) / d) ^ s * elemSym (n - 1) d_diff (s + 3)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [show s + 1 + 1 + 1 = s + 3 by omega, pow_add]
      dsimp only [t]
      rw [div_pow, div_pow, pow_add, pow_add]
      field_simp [hd]
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    rw [h11, he1, hc2, htail]
    have he2' : elemSym (n - 1) d_diff 2 = (N1 * N2 * (δ j) ^ 2 - S2) / 2 := by
      linear_combination he2 / 2
    rw [he2']
    have hd' : (1 : ℂ) + (ε : ℂ) * δ j ≠ 0 := hd
    dsimp only [R, N1, N2, t, d] at hN1 hN2 ⊢
    field_simp [hd', hN1, hN2]
    ring

/-! ### Part 3: Scalar Second-Order Taylor Limit for `(1 + u)^q` -/

/-- For every real `q : ℝ`, `((1 + u)^q - 1 - q*u) / u^2 → q*(q - 1)/2` as `u → 0` (`u ≠ 0`). -/
lemma rpow_one_add_second_order_tendsto (q : ℝ) :
    Tendsto (fun u : ℝ => ((1 + u) ^ q - 1 - q * u) / u ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q * (q - 1) / 2)) := by
  let f : ℝ → ℝ := fun u => (1 + u) ^ q - 1 - q * u
  let f' : ℝ → ℝ := fun u => q * (1 + u) ^ (q - 1) - q
  let g : ℝ → ℝ := fun u => u ^ 2
  let g' : ℝ → ℝ := fun u => 2 * u
  have hf_deriv : ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' u) u := by
    intro u hu
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ q) (1 * q * (1 + u) ^ (q - 1)) u :=
      h1.rpow_const (Or.inl (ne_of_gt hpos))
    have h3 : HasDerivAt (fun x : ℝ => q * x) q u := by
      simpa using (hasDerivAt_id u).const_mul q
    have hsub := (h2.sub_const 1).sub h3
    convert hsub using 1
    dsimp [f']; ring
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    have := hasDerivAt_pow 2 u
    simpa [g, g'] using this
  have hfa : Tendsto f (nhds 0) (nhds 0) := by
    have hc : ContinuousAt f 0 := (hf_deriv 0 (by norm_num)).continuousAt
    simpa [f] using hc.tendsto
  have hga : Tendsto g (nhds 0) (nhds 0) := by
    have hc : ContinuousAt g 0 := (hg_deriv 0).continuousAt
    simpa [g] using hc.tendsto
  -- Limit of f'(u) / g'(u) = (q / 2) * (((1 + u)^(q - 1) - 1) / u) as u → 0, u ≠ 0
  have hquot : Tendsto (fun u : ℝ => f' u / g' u) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q * (q - 1) / 2)) := by
    have hbase : HasDerivAt (fun x : ℝ => (1 + x) ^ (q - 1)) (q - 1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 (0 : ℝ) := (hasDerivAt_id 0).const_add 1
      have h2 := h1.rpow_const (p := q - 1) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))
      simpa using h2
    have hslope : Tendsto (fun u : ℝ => ((1 + u) ^ (q - 1) - 1) / u)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q - 1)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hbase
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [slope_def_field]
    have hmul := hslope.const_mul (q / 2)
    have hlim : q / 2 * (q - 1) = q * (q - 1) / 2 := by ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    dsimp only [f', g']
    field_simp [hu0]
  have hright : Tendsto (fun u : ℝ => f u / g u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (q * (q - 1) / 2)) := by
    apply HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1 / 2)
    · intro u hu; exact hf_deriv u ⟨by linarith [hu.1], hu.2⟩
    · intro u _; exact hg_deriv u
    · intro u hu; dsimp [g']; linarith [hu.1]
    · exact hfa.mono_left nhdsWithin_le_nhds
    · exact hga.mono_left nhdsWithin_le_nhds
    · exact hquot.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
  have hleft : Tendsto (fun u : ℝ => f u / g u) (nhdsWithin 0 (Set.Iio 0)) (nhds (q * (q - 1) / 2)) := by
    apply HasDerivAt.lhopital_zero_left_on_Ioo (by norm_num : (-1 / 2 : ℝ) < 0)
    · intro u hu; exact hf_deriv u ⟨hu.1, by linarith [hu.2]⟩
    · intro u _; exact hg_deriv u
    · intro u hu; dsimp [g']; linarith [hu.2]
    · exact hfa.mono_left nhdsWithin_le_nhds
    · exact hga.mono_left nhdsWithin_le_nhds
    · exact hquot.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_lt hx))
  have hsup := hleft.sup hright
  have hnhds : nhdsWithin (0 : ℝ) (Set.Iio 0) ⊔ nhdsWithin 0 (Set.Ioi 0) = nhdsWithin 0 {(0 : ℝ)}ᶜ := by
    rw [← nhdsWithin_union]
    congr 1; ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  rw [hnhds] at hsup
  exact hsup

/-- Helper: finite sum of `Tendsto` limits. -/
private lemma tendsto_finset_sum_lp {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Composition lemma: if `g(ε) = 1 + a*ε + b*ε^2 + ε^3 * H(ε)` with `ContinuousAt H 0`, then
    `(g(ε)^q - 1 - q*a*ε) / ε^2 → q*b + (q*(q - 1)/2)*a^2` as `ε → 0, ε ≠ 0`. -/
lemma rpow_perturbed_second_order_tendsto (q a b : ℝ) (H : ℝ → ℝ) (hH : ContinuousAt H 0) :
    Tendsto (fun ε : ℝ => ((1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε) ^ q - 1 - q * a * ε) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q * b + q * (q - 1) / 2 * a ^ 2)) := by
  let u : ℝ → ℝ := fun ε => a * ε + b * ε ^ 2 + ε ^ 3 * H ε
  let ψ : ℝ → ℝ := fun x => if x = 0 then q * (q - 1) / 2 else ((1 + x) ^ q - 1 - q * x) / x ^ 2
  have hψ0 : ψ 0 = q * (q - 1) / 2 := by simp [ψ]
  have hψ_cont : ContinuousAt ψ 0 := by
    rw [Metric.continuousAt_iff]
    intro η hη
    have ht := Metric.tendsto_nhdsWithin_nhds.mp (rpow_one_add_second_order_tendsto q) η hη
    rcases ht with ⟨δ, hδ, hprop⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa [dist_self] using hη
    · rw [hψ0]; dsimp only [ψ]; rw [ite_eq_right_iff.mpr (fun h => absurd h hx0)]
      exact hprop hx0 hx
  have hu_tendsto : Tendsto u (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hc : ContinuousAt u 0 := by
      have h1 : ContinuousAt (fun ε : ℝ => a * ε + b * ε ^ 2) 0 := by fun_prop
      have h2 : ContinuousAt (fun ε : ℝ => ε ^ 3 * H ε) 0 := (continuousAt_id.pow 3).mul hH
      exact h1.add h2
    have h0 : Tendsto u (nhds 0) (nhds 0) := by simpa [u] using hc.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hψu : Tendsto (fun ε => ψ (u ε)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q * (q - 1) / 2)) := by
    rw [← hψ0]
    exact hψ_cont.tendsto.comp hu_tendsto
  have hu_div : Tendsto (fun ε : ℝ => u ε / ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds a) := by
    have hc : ContinuousAt (fun ε : ℝ => a + b * ε + ε ^ 2 * H ε) 0 := by
      exact (by fun_prop : ContinuousAt (fun ε : ℝ => a + b * ε) 0).add ((continuousAt_id.pow 2).mul hH)
    have h0 : Tendsto (fun ε : ℝ => a + b * ε + ε ^ 2 * H ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds a) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    dsimp [u]; field_simp [hε0]
  have hu_rem : Tendsto (fun ε : ℝ => (u ε - a * ε) / ε ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds b) := by
    have hc : ContinuousAt (fun ε : ℝ => b + ε * H ε) 0 :=
      continuousAt_const.add (continuousAt_id.mul hH)
    have h0 : Tendsto (fun ε : ℝ => b + ε * H ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds b) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    dsimp [u]; field_simp [hε0]; ring
  have hcomb : Tendsto (fun ε : ℝ => q * ((u ε - a * ε) / ε ^ 2) + ψ (u ε) * (u ε / ε) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q * b + q * (q - 1) / 2 * a ^ 2)) :=
    (hu_rem.const_mul q).add (hψu.mul (hu_div.pow 2))
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  by_cases hu0 : u ε = 0
  · have h1u : 1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε = 1 := by
      have : a * ε + b * ε ^ 2 + ε ^ 3 * H ε = 0 := hu0
      linarith
    rw [h1u, Real.one_rpow, sub_self, zero_sub, hu0]
    simp only [zero_div, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_sub]
    field_simp [hε0]
  · dsimp only [ψ]; rw [ite_eq_right_iff.mpr (fun h => absurd h hu0)]
    have h1u : 1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε = 1 + u ε := by dsimp [u]; ring
    rw [h1u]
    field_simp [hε0, hu0]
    ring

/-! ### Part 4: THE MASTER ALL-`(n, p)` PHASE-TRANSITION THEOREM -/

/-- **MASTER ALL-`(n, p)` PHASE-TRANSITION THEOREM**:
    For EVERY degree `n ≥ 3`, EVERY real exponent `p : ℝ`, and EVERY centered perturbation
    `δ : Fin (n - 1) → ℂ` (`∑ k, δ k = 0`),
      `lim_{ε → 0, ε ≠ 0} (Φ_{n,p}(1 + ε * δ) - 1) / ε^2`
      `= (p / (2 * (n - 1))) * ((((p - 1)*(n - 2) - 2) / (n - 2)) * ∑ (Re δ_k)^2 + (n / (n - 2)) * ∑ (Im δ_k)^2)`. -/
theorem master_all_n_p_phase_transition {n : ℕ} (hn : 3 ≤ n) (p : ℝ)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0) :
    Tendsto
      (fun ε : ℝ => (phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((p / (2 * ((n - 1 : ℕ) : ℝ))) *
        ((((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).re ^ 2) +
         ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).im ^ 2)))) := by
  set S2 : ℂ := ∑ k : Fin (n - 1), (δ k) ^ 2
  set Sx : ℝ := ∑ k : Fin (n - 1), (δ k).re ^ 2
  set Sy : ℝ := ∑ k : Fin (n - 1), (δ k).im ^ 2
  have hS2_re : S2.re = Sx - Sy := by
    dsimp [S2, Sx, Sy]
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp [pow_two, Complex.mul_re]
  have hsum_re : ∑ k : Fin (n - 1), (δ k).re = 0 := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  -- For each j : Fin (n - 1), prove the 2nd-order limit of (‖n Q_j(1 + ε δ)‖^p - 1 - p * x_j * ε) / ε^2
  have hterm : ∀ j : Fin (n - 1),
      Tendsto
        (fun ε : ℝ => (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + (ε : ℂ) * δ k) j‖ ^ p -
          1 - p * (δ j).re * ε) / ε ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds ((p / 2) * ((δ j).re ^ 2 + (δ j).im ^ 2 -
            2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) +
          (p / 2) * (p / 2 - 1) / 2 * (2 * (δ j).re) ^ 2)) := by
    intro j
    rcases n_mul_quotient_perturbation_exact hn δ hsum j with ⟨R, hR_cont, hR_eq⟩
    set B : ℂ := -S2 / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ))
    have hB_re : B.re = -(Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
      dsimp [B]
      have hcast : (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) =
          ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_re, Complex.neg_re, hS2_re]
    set a : ℝ := 2 * (δ j).re
    set b : ℝ := (δ j).re ^ 2 + (δ j).im ^ 2 + 2 * B.re
    let H : ℝ → ℝ := fun ε =>
      2 * ((δ j).re * B.re + (δ j).im * B.im + (R ε).re) +
      ε * (B.re ^ 2 + B.im ^ 2 + 2 * ((δ j).re * (R ε).re + (δ j).im * (R ε).im)) +
      ε ^ 2 * (2 * (B.re * (R ε).re + B.im * (R ε).im)) +
      ε ^ 3 * ((R ε).re ^ 2 + (R ε).im ^ 2)
    have hH_cont : ContinuousAt H 0 := by
      have hRre : ContinuousAt (fun ε => (R ε).re) 0 := Complex.continuous_re.continuousAt.comp hR_cont
      have hRim : ContinuousAt (fun ε => (R ε).im) 0 := Complex.continuous_im.continuousAt.comp hR_cont
      dsimp only [H]
      fun_prop
    have hlim := rpow_perturbed_second_order_tendsto (p / 2) a b H hH_cont
    have hlim_eq : (p / 2) * b + (p / 2) * (p / 2 - 1) / 2 * a ^ 2 =
        (p / 2) * ((δ j).re ^ 2 + (δ j).im ^ 2 -
          2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) +
        (p / 2) * (p / 2 - 1) / 2 * (2 * (δ j).re) ^ 2 := by
      dsimp [a, b]; rw [hB_re]; ring
    rw [hlim_eq] at hlim
    -- For ε sufficiently near 0, 1 + ε * δ j ≠ 0 and ‖n * Q_j‖^p = (‖n * Q_j‖^2)^(p/2)
    have hd_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, (1 : ℂ) + (ε : ℂ) * δ j ≠ 0 := by
      have hc : ContinuousAt (fun ε : ℝ => (1 : ℂ) + (ε : ℂ) * δ j) 0 := by fun_prop
      exact (hc.eventually_ne (by simp : (1 : ℂ) + ((0 : ℝ) : ℂ) * δ j ≠ 0)).filter_mono nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hd_ev] with ε hε
    have hQ := hR_eq ε hε
    have hnorm_sq : ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + (ε : ℂ) * δ k) j‖ ^ 2 =
        1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε := by
      rw [hQ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hBdef : 1 + (ε : ℂ) * δ j - ((ε : ℂ) ^ 2 * S2) / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) +
          (ε : ℂ) ^ 3 * R ε = 1 + (ε : ℂ) * δ j + (ε : ℂ) ^ 2 * B + (ε : ℂ) ^ 3 * R ε := by
        dsimp [B]; ring
      rw [hBdef]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_succ, pow_zero]
      dsimp only [a, b, H]
      ring
    have hrpow : ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + (ε : ℂ) * δ k) j‖ ^ p =
        (1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε) ^ (p / 2) := by
      rw [← hnorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hrpow]
    have hpa : p / 2 * a * ε = p * (δ j).re * ε := by dsimp [a]; ring
    rw [hpa]
  -- Sum over j ∈ Fin (n - 1) and divide by (n - 1)
  have hsum_lim := tendsto_finset_sum_lp Finset.univ (fun j _ => hterm j)
  have hscaled := hsum_lim.const_mul (1 / ((n - 1 : ℕ) : ℝ))
  -- Simplify the summed limit
  have hN1_ne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2_ne : (((n - 2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  have hlim_simp : (1 / ((n - 1 : ℕ) : ℝ)) *
      ∑ j : Fin (n - 1),
        ((p / 2) * ((δ j).re ^ 2 + (δ j).im ^ 2 -
            2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) +
          (p / 2) * (p / 2 - 1) / 2 * (2 * (δ j).re) ^ 2) =
      (p / (2 * ((n - 1 : ℕ) : ℝ))) *
        ((((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * Sx +
         ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * Sy) := by
    have hrearr : ∑ j : Fin (n - 1),
        ((p / 2) * ((δ j).re ^ 2 + (δ j).im ^ 2 -
            2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) +
          (p / 2) * (p / 2 - 1) / 2 * (2 * (δ j).re) ^ 2) =
        ((p / 2) * (p - 1)) * Sx + (p / 2) * Sy -
        p * (Sx - Sy) / ((n - 2 : ℕ) : ℝ) := by
      have hexp : ∑ j : Fin (n - 1),
          ((p / 2) * ((δ j).re ^ 2 + (δ j).im ^ 2 -
              2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) +
            (p / 2) * (p / 2 - 1) / 2 * (2 * (δ j).re) ^ 2) =
          ∑ j : Fin (n - 1), (((p / 2) * (p - 1)) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
            p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN1_ne, hN2_ne]
      ring
    rw [hrearr, hncast]
    field_simp [hN1_ne, hN2_ne]
    ring
  rw [hlim_simp] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  unfold phiLp
  have hsum_canc : ∑ j : Fin (n - 1), (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + (ε : ℂ) * δ k) j‖ ^ p -
      1 - p * (δ j).re * ε) =
      (∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + (ε : ℂ) * δ k) j‖ ^ p) -
      ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hlin : ∑ j : Fin (n - 1), p * (δ j).re * ε = 0 := by
      have : ∑ j : Fin (n - 1), p * (δ j).re * ε = p * ε * ∑ j : Fin (n - 1), (δ j).re := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, hsum_re, mul_zero]
    rw [hlin, sub_zero]
  rw [← Finset.sum_div, hsum_canc]
  field_simp [hN1_ne]

/-! ### Part 5: Phase-Transition Corollaries (Supercritical, Subcritical, `L^1`, `L^2`, `L^4`, Equal-Modulus) -/

/-- **Corollary 1 (Supercritical Strict Local Minimum for ALL `n ≥ 3` and ALL `p > n / (n - 2)`)**:
    Along EVERY nonzero centered perturbation `δ : Fin (n - 1) → ℂ`, `Φ_{n,p}(1 + ε δ) > 1`
    for all sufficiently small `ε ≠ 0`. -/
theorem phase_transition_supercritical {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : (n : ℝ) / ((n - 2 : ℕ) : ℝ) < p)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0) (hne : ∃ k, δ k ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < phiLp n p (fun k => 1 + (ε : ℂ) * δ k) := by
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_pos : 0 < p := lt_trans (div_pos hn_pos hN2_pos) hp
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  have hcx_pos : 0 < ((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ) := by
    rw [div_pos_iff_of_pos_right hN2_pos]
    have h1 : (n : ℝ) < p * ((n - 2 : ℕ) : ℝ) := (div_lt_iff₀ hN2_pos).mp hp
    linarith
  have hcy_pos : 0 < (n : ℝ) / ((n - 2 : ℕ) : ℝ) := div_pos hn_pos hN2_pos
  have hS_pos : 0 < (∑ k : Fin (n - 1), (δ k).re ^ 2) + (∑ k : Fin (n - 1), (δ k).im ^ 2) := by
    rcases hne with ⟨k₀, hk₀⟩
    have hns : 0 < (δ k₀).re ^ 2 + (δ k₀).im ^ 2 := by
      have h := Complex.normSq_pos.mpr hk₀
      simpa [Complex.normSq_apply, pow_two] using h
    have h1 : (δ k₀).re ^ 2 ≤ ∑ k : Fin (n - 1), (δ k).re ^ 2 :=
      Finset.single_le_sum (f := fun k => (δ k).re ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
    have h2 : (δ k₀).im ^ 2 ≤ ∑ k : Fin (n - 1), (δ k).im ^ 2 :=
      Finset.single_le_sum (f := fun k => (δ k).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
    linarith
  set Q : ℝ := (p / (2 * ((n - 1 : ℕ) : ℝ))) *
    ((((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).re ^ 2) +
     ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).im ^ 2))
  have hQ_pos : 0 < Q := by
    apply mul_pos (by positivity)
    have hSx : 0 ≤ ∑ k : Fin (n - 1), (δ k).re ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSy : 0 ≤ ∑ k : Fin (n - 1), (δ k).im ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hSx0 : 0 < ∑ k : Fin (n - 1), (δ k).re ^ 2
    · exact add_pos_of_pos_of_nonneg (mul_pos hcx_pos hSx0) (mul_nonneg (le_of_lt hcy_pos) hSy)
    · have hSy0 : 0 < ∑ k : Fin (n - 1), (δ k).im ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hcx_pos) hSx) (mul_pos hcy_pos hSy0)
  have htend := master_all_n_p_phase_transition hn p δ hsum
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      0 < (phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1) / ε ^ 2 :=
    htend.eventually (lt_mem_nhds hQ_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε₀, hε₀, hprop⟩
  refine ⟨ε₀, hε₀, fun ε hε0 hlt => ?_⟩
  have hpos := hprop (by simpa [Real.dist_eq] using hlt) hε0
  have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
  have hsub : 0 < phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1 := (div_pos_iff_of_pos_right hsq).mp hpos
  linarith

/-- **Corollary 2 (Subcritical Refutation on Literal Polynomials `P : ℂ[X]`)**:
    For EVERY degree `n ≥ 3` and EVERY `0 < p < n / (n - 2)`, there exists a normalized
    degree-`n` polynomial `P : ℂ[X]` (`P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`) such that
      `polyPhiLp n p P < 1`. -/
theorem phase_transition_subcritical_refutation {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp : p < (n : ℝ) / ((n - 2 : ℕ) : ℝ)) :
    ∃ P : ℂ[X], P.natDegree = n ∧ P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      polyPhiLp n p P < 1 := by
  let δ : Fin (n - 1) → ℂ := fun k =>
    if k.val = 0 then (1 : ℂ) else if k.val = 1 then (-1 : ℂ) else 0
  have hsum : ∑ k : Fin (n - 1), δ k = 0 := by
    have h0mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ _
    have h1mem : (⟨1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)) := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1))).erase (⟨1, by omega⟩ : Fin (n - 1)), δ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_erase] at hk
      have hk1 : k.val ≠ 1 := fun h => hk.1 (Fin.ext h)
      have hk0 : k.val ≠ 0 := fun h => hk.2.1 (Fin.ext h)
      simp [δ, hk0, hk1]
    rw [hrest]; simp [δ]
  have hSx : ∑ k : Fin (n - 1), (δ k).re ^ 2 = 2 := by
    have h0mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ _
    have h1mem : (⟨1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)) := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1))).erase (⟨1, by omega⟩ : Fin (n - 1)), (δ k).re ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_erase] at hk
      have hk1 : k.val ≠ 1 := fun h => hk.1 (Fin.ext h)
      have hk0 : k.val ≠ 0 := fun h => hk.2.1 (Fin.ext h)
      simp [δ, hk0, hk1]
    rw [hrest]; simp [δ]; norm_num
  have hSy : ∑ k : Fin (n - 1), (δ k).im ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro k _
    dsimp [δ]; split_ifs <;> simp
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  have hcx_neg : ((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ) < 0 := by
    apply div_neg_of_neg_of_pos _ hN2_pos
    have h1 : p * ((n - 2 : ℕ) : ℝ) < (n : ℝ) := (lt_div_iff₀ hN2_pos).mp hp
    linarith
  have hQ_neg : (p / (2 * ((n - 1 : ℕ) : ℝ))) *
      ((((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).re ^ 2) +
       ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).im ^ 2)) < 0 := by
    rw [hSx, hSy, mul_zero, add_zero]
    have hfac : 0 < p / (2 * ((n - 1 : ℕ) : ℝ)) := by positivity
    nlinarith
  have htend := master_all_n_p_phase_transition hn p δ hsum
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      (phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1) / ε ^ 2 < 0 :=
    htend.eventually (gt_mem_nhds hQ_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε₀, hε₀, hprop⟩
  set ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have hneg := hprop (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_ε₀) (ne_of_gt hε_pos)
  have hlt1 : phiLp n p (fun k => 1 + (ε : ℂ) * δ k) < 1 := by
    have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero (ne_of_gt hε_pos)
    have hsub : phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1 < 0 := by
      have := (div_lt_iff₀ hsq).mp hneg
      linarith
    linarith
  -- Construct literal polynomial P = polyFromInvCrits n w
  set w : Fin (n - 1) → ℂ := fun k => 1 + (ε : ℂ) * δ k
  have hw_ne : ∀ k : Fin (n - 1), w k ≠ 0 := by
    intro k
    dsimp [w, δ]; split_ifs
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · simp
  refine ⟨polyFromInvCrits n w, ?_, polyFromInvCrits_eval_zero n w, ?_, ?_⟩
  · -- P.natDegree = n
    have hle : (polyFromInvCrits n w).natDegree ≤ n := by
      unfold polyFromInvCrits
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun m hm => ?_⟩
      have hmn : m < n := Finset.mem_range.mp hm
      calc (C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m) * X ^ (m + 1)).natDegree
          ≤ (C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m)).natDegree + (X ^ (m + 1)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (m + 1) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ n := by omega
    have hcoeff_n : (polyFromInvCrits n w).coeff n ≠ 0 := by
      unfold polyFromInvCrits
      change (Polynomial.lcoeff ℂ n) (∑ m ∈ Finset.range n, _) ≠ 0
      rw [map_sum, Finset.sum_eq_single (n - 1)]
      · rw [Polynomial.lcoeff_apply, show (n - 1) + 1 = n by omega, Polynomial.coeff_C_mul_X_pow]
        simp only [ite_true]
        have he_top : elemSym (n - 1) w (n - 1) = ∏ k : Fin (n - 1), w k := by
          clear hle hlt1 hneg hprop htend hQ_neg hSx hSy hsum
          suffices ∀ (m : ℕ) (v : Fin m → ℂ), elemSym m v m = ∏ k : Fin m, v k from this (n - 1) w
          intro m; induction m with
          | zero => intro v; simp [elemSym]
          | succ m ihm =>
            intro v; simp only [elemSym, Fin.prod_univ_castSucc]
            rw [elemSym_eq_zero_of_lt m _ (m + 1) (by omega), zero_add, ihm]; ring
        rw [he_top]
        refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))) ?_
        exact Finset.prod_ne_zero_iff.mpr (fun k _ => hw_ne k)
      · intro m hm hne
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hmn : m < n := Finset.mem_range.mp hm
        rw [ite_eq_right_iff]; intro h; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_n)
  · -- (derivative P).eval 0 = 1
    rw [derivative_polyFromInvCrits]
    have hev0 : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval 0 =
        ∑ m ∈ Finset.range n, (C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval 0 := by
      change (Polynomial.evalRingHom 0) _ = _; exact map_sum _ _ _
    rw [hev0]
    have hrng : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    rw [hrng, Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range (n - 1),
        (C ((-1 : ℂ) ^ (x + 1) * elemSym (n - 1) w (x + 1)) * X ^ (x + 1)).eval 0 = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [hrest, zero_add]
    simp [elemSym_zero_right]
  · -- polyPhiLp n p (polyFromInvCrits n w) = phiLp n p w < 1
    have hroots : (derivative (polyFromInvCrits n w)).roots = (List.ofFn (fun k => (w k)⁻¹) : Multiset ℂ) := by
      have hderiv_fac : derivative (polyFromInvCrits n w) =
          C (∏ k : Fin (n - 1), (-w k)) * ∏ k : Fin (n - 1), (X - C (w k)⁻¹) := by
        apply Polynomial.funext; intro z
        rw [derivative_polyFromInvCrits]
        have hL : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval z =
            ∏ k : Fin (n - 1), (1 - w k * z) := by
          have hrng : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
          rw [hrng, prod_one_sub_eq_sum_elemSym]
          change (Polynomial.evalRingHom z) _ = _
          rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
        rw [hL, eval_mul, eval_C]
        have hR : (∏ k : Fin (n - 1), (X - C (w k)⁻¹)).eval z = ∏ k : Fin (n - 1), (z - (w k)⁻¹) := by
          change (Polynomial.evalRingHom z) _ = _
          rw [map_prod]; apply Finset.prod_congr rfl; intro k _; simp
        rw [hR, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro k _
        have hwk := hw_ne k; field_simp [hwk]; ring
      rw [hderiv_fac]
      have hlc_ne : (∏ k : Fin (n - 1), (-w k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k _ => neg_ne_zero.mpr (hw_ne k))
      rw [Polynomial.roots_C_mul _ hlc_ne]
      have hprod_ne : (∏ k : Fin (n - 1), (X - C (w k)⁻¹)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.roots_prod _ _ hprod_ne]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hms : ∀ (m : ℕ) (f : Fin m → ℂ),
          (Finset.univ : Finset (Fin m)).val.map f = (List.ofFn f : Multiset ℂ) := by
        intro m f
        have hfin : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := rfl
        rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
      exact hms (n - 1) (fun k => (w k)⁻¹)
    rw [polyPhiLp_eq_phiLp p _ w hw_ne rfl hroots]
    exact hlt1

/-- **Corollary 3 (`L^1` Dual Smale Fails for EVERY Degree `n ≥ 3`)**. -/
theorem L1_dual_smale_fails_all_n {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : ℂ[X], P.natDegree = n ∧ P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      polyPhiLp n 1 P < 1 := by
  apply phase_transition_subcritical_refutation hn (by norm_num)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  rw [lt_div_iff₀ hN2_pos]
  have : ((n - 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 2 < n by omega)
  linarith

/-- **Corollary 4 (`L^2` Dual Smale Phase Transition)**:
    - At `n = 3`, `L^2` Dual Smale FAILS (`∃ P`, `polyPhiLp 3 2 P < 1`).
    - For ALL `n ≥ 5`, `L^2` Dual Smale is strictly locally minimal at `P_n` along every centered direction. -/
theorem L2_dual_smale_fails_n3 :
    ∃ P : ℂ[X], P.natDegree = 3 ∧ P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      polyPhiLp 3 2 P < 1 := by
  apply phase_transition_subcritical_refutation (n := 3) (by omega) (by norm_num)
  norm_num

theorem L2_dual_smale_strict_local_min_all_n_ge_5 {n : ℕ} (hn : 5 ≤ n)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0) (hne : ∃ k, δ k ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < phiL2 n (fun k => 1 + (ε : ℂ) * δ k) := by
  have h := phase_transition_supercritical (by omega : 3 ≤ n) (p := 2) ?_ δ hsum hne
  · rcases h with ⟨ε₀, hε₀, hp⟩
    exact ⟨ε₀, hε₀, fun ε h0 hlt => by rw [← phiLp_two_eq_phiL2]; exact hp ε h0 hlt⟩
  · have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    rw [div_lt_iff₀ hN2_pos]
    have hnat : n < 2 * (n - 2) := by omega
    have hreal : (n : ℝ) < (2 * (n - 2) : ℕ) := by exact_mod_cast hnat
    push_cast at hreal; linarith

/-- **Corollary 5 (`L^4` Dual Smale Strict Local Minimum for ALL `n ≥ 3`)**. -/
theorem L4_dual_smale_strict_local_min_all_n {n : ℕ} (hn : 3 ≤ n)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0) (hne : ∃ k, δ k ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < phiL4 n (fun k => 1 + (ε : ℂ) * δ k) := by
  have h := phase_transition_supercritical hn (p := 4) ?_ δ hsum hne
  · rcases h with ⟨ε₀, hε₀, hp⟩
    exact ⟨ε₀, hε₀, fun ε h0 hlt => by rw [← phiLp_four_eq_phiL4]; exact hp ε h0 hlt⟩
  · have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    rw [div_lt_iff₀ hN2_pos]
    have hnat : n < 4 * (n - 2) := by omega
    have hreal : (n : ℝ) < (4 * (n - 2) : ℕ) := by exact_mod_cast hnat
    push_cast at hreal; linarith

/-- **Corollary 6 (Equal-Modulus Tangential Strict Local Minimum for ALL `n ≥ 3` and ALL `p > 0`)**:
    Along EVERY purely imaginary nonzero centered perturbation (`∀ k, (δ k).re = 0`),
    `Φ_{n,p}(1 + ε δ) > 1` for all sufficiently small `ε ≠ 0`, for ALL `n ≥ 3` and ALL `p > 0`! -/
theorem equal_modulus_tangential_strict_local_min_all_n_p {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0)
    (him : ∀ k, (δ k).re = 0) (hne : ∃ k, δ k ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < phiLp n p (fun k => 1 + (ε : ℂ) * δ k) := by
  have hSx : ∑ k : Fin (n - 1), (δ k).re ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro k _; simp [him k]
  have hSy_pos : 0 < ∑ k : Fin (n - 1), (δ k).im ^ 2 := by
    rcases hne with ⟨k₀, hk₀⟩
    have him0 : (δ k₀).im ≠ 0 := by
      intro h0; exact hk₀ (Complex.ext (by simp [him k₀]) (by simp [h0]))
    have hsq : 0 < (δ k₀).im ^ 2 := sq_pos_of_ne_zero him0
    exact lt_of_lt_of_le hsq (Finset.single_le_sum (f := fun k => (δ k).im ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀))
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hQ_pos : 0 < (p / (2 * ((n - 1 : ℕ) : ℝ))) *
      ((((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).re ^ 2) +
       ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (δ k).im ^ 2)) := by
    rw [hSx, mul_zero, zero_add]
    positivity
  have htend := master_all_n_p_phase_transition hn p δ hsum
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      0 < (phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1) / ε ^ 2 :=
    htend.eventually (lt_mem_nhds hQ_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε₀, hε₀, hprop⟩
  refine ⟨ε₀, hε₀, fun ε hε0 hlt => ?_⟩
  have hpos := hprop (by simpa [Real.dist_eq] using hlt) hε0
  have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
  have hsub : 0 < phiLp n p (fun k => 1 + (ε : ℂ) * δ k) - 1 := (div_pos_iff_of_pos_right hsq).mp hpos
  linarith

/-! ### Part 6: Uniform Open-Ball Strict Local Minimality (Multivariate Neighborhood Upgrade) -/

/-- Elementary norm bound `‖e_r(v)‖ ≤ C(m, r) * B^r` whenever `∀ k, ‖v k‖ ≤ B`. -/
private lemma norm_elemSym_le :
    ∀ (m : ℕ) (v : Fin m → ℂ) {B : ℝ}, 0 ≤ B → (∀ k, ‖v k‖ ≤ B) →
      ∀ r : ℕ, ‖elemSym m v r‖ ≤ (Nat.choose m r : ℝ) * B ^ r := by
  intro m
  induction m with
  | zero =>
    intro v B hB _ r
    cases r with
    | zero => simp [elemSym]
    | succ r => simp [elemSym]
  | succ m ih =>
    intro v B hB hv r
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      simp only [elemSym]
      have h1 := ih (fun i => v i.castSucc) hB (fun i => hv i.castSucc) (r + 1)
      have h2 := ih (fun i => v i.castSucc) hB (fun i => hv i.castSucc) r
      have hlast : ‖v (Fin.last m)‖ ≤ B := hv (Fin.last m)
      calc ‖elemSym m (fun i => v i.castSucc) (r + 1) +
              v (Fin.last m) * elemSym m (fun i => v i.castSucc) r‖
          ≤ ‖elemSym m (fun i => v i.castSucc) (r + 1)‖ +
              ‖v (Fin.last m) * elemSym m (fun i => v i.castSucc) r‖ := norm_add_le _ _
        _ = ‖elemSym m (fun i => v i.castSucc) (r + 1)‖ +
              ‖v (Fin.last m)‖ * ‖elemSym m (fun i => v i.castSucc) r‖ := by rw [norm_mul]
        _ ≤ (Nat.choose m (r + 1) : ℝ) * B ^ (r + 1) + B * ((Nat.choose m r : ℝ) * B ^ r) := by
              have hmul : ‖v (Fin.last m)‖ * ‖elemSym m (fun i => v i.castSucc) r‖ ≤
                  B * ((Nat.choose m r : ℝ) * B ^ r) :=
                mul_le_mul hlast h2 (norm_nonneg _) hB
              linarith
        _ = (Nat.choose (m + 1) (r + 1) : ℝ) * B ^ (r + 1) := by
              rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']; ring

/-- Uniform `O(M^3)` remainder bound for `n * Q_j(1 + δ)` over ALL centered `δ` with `‖δ k‖ ≤ M ≤ 1/4`. -/
private lemma n_mul_quotient_uniform_cubic_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ (δ : Fin (n - 1) → ℂ) (M : ℝ), 0 ≤ M → M ≤ 1 / 4 →
        (∑ k : Fin (n - 1), δ k = 0) → (∀ k, ‖δ k‖ ≤ M) →
        ∀ j : Fin (n - 1),
          ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + δ k) j -
            (1 + δ j - (∑ k : Fin (n - 1), (δ k) ^ 2) /
              (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)))‖ ≤ C_R * M ^ 3 := by
  refine ⟨16 + 64 * ((n - 3 : ℕ) : ℝ), by positivity, ?_⟩
  intro δ M hM0 hM4 hsum hδ j
  set S2 : ℂ := ∑ k : Fin (n - 1), (δ k) ^ 2
  set d_diff : Fin (n - 1) → ℂ := fun k => δ k - δ j
  set N1 : ℂ := ((n - 1 : ℕ) : ℂ)
  set N2 : ℂ := ((n - 2 : ℕ) : ℂ)
  have hN1 : N1 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : N2 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set d : ℂ := 1 + δ j
  have hd_ge : (1 / 2 : ℝ) ≤ ‖d‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-δ j)
    have hsub : (1 : ℂ) - (-δ j) = d := by dsimp [d]; ring
    rw [hsub, norm_one, norm_neg] at htri
    linarith [hδ j]
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  -- Exact algebraic remainder identity (same as n_mul_quotient_perturbation_exact at ε = 1)
  have hrem_eq : (n : ℂ) * dualSmaleQuotient n (fun k => 1 + δ k) j -
      (1 + δ j - S2 / (N1 * N2)) =
      (-(δ j) ^ 3) / d ^ 2 +
      (S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2 +
      (1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
        ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
          (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3) := by
    have hratio : (fun k : Fin (n - 1) => (1 + δ k) / (1 + δ j)) = fun k => 1 + d_diff k * d⁻¹ := by
      ext k
      have hd_ne' : (1 : ℂ) + δ j ≠ 0 := hd_ne
      dsimp only [d_diff, d]; field_simp [hd_ne']; ring
    unfold dualSmaleQuotient
    rw [hratio, n_mul_quotient_one_add (by omega : 2 ≤ n)]
    have hscale : ∀ r, elemSym (n - 1) (fun k => d_diff k * d⁻¹) r = elemSym (n - 1) d_diff r * (d⁻¹) ^ r :=
      fun r => elemSym_mul_scale (n - 1) d_diff d⁻¹ r
    have hrng : Finset.range n = Finset.range ((n - 3) + 3) := by congr 1; omega
    rw [hrng, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [hscale, elemSym_zero_right, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      div_one, mul_one, zero_add, pow_one, Nat.choose_one_right]
    have he1 : elemSym (n - 1) d_diff 1 = -(N1 * δ j) := by
      rw [elemSym_one_right]
      simp only [d_diff, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, zero_sub, N1]
    have he2 : 2 * elemSym (n - 1) d_diff 2 = N1 * N2 * (δ j) ^ 2 - S2 := by
      rw [two_mul_elemSym_two]
      have hs1 : ∑ k : Fin (n - 1), d_diff k = -(N1 * δ j) := by
        simp only [d_diff, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, zero_sub, N1]
      have hs2 : ∑ k : Fin (n - 1), (d_diff k) ^ 2 = S2 + N1 * (δ j) ^ 2 := by
        have hexp : ∑ k : Fin (n - 1), (d_diff k) ^ 2 =
            (∑ k : Fin (n - 1), (δ k) ^ 2) - 2 * δ j * (∑ k : Fin (n - 1), δ k) +
            ∑ _k : Fin (n - 1), (δ j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; dsimp [d_diff]; ring
        rw [hexp, hsum, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hs1, hs2]
      have hcast : N1 = N2 + 1 := by
        have hnat : n - 1 = (n - 2) + 1 := by omega
        dsimp only [N1, N2]
        rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hcast]; ring
    have hc2 : (Nat.choose (n - 1) 2 : ℂ) = N1 * N2 / 2 := by
      have hnat : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
        rw [Nat.choose_two_right, show n - 1 - 1 = n - 2 by omega]
        have heven : 2 ∣ (n - 1) * (n - 2) := by
          rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨(n - 1) * k, by rw [hk]; ring⟩
          · have h1 : n - 1 = 2 * (k + 1) := by omega
            exact ⟨(k + 1) * (n - 2), by rw [h1]; ring⟩
        exact Nat.mul_div_cancel' heven
      have hcast : (2 : ℂ) * (Nat.choose (n - 1) 2 : ℂ) = N1 * N2 := by
        dsimp [N1, N2]; exact_mod_cast hnat
      linear_combination hcast / 2
    have htail : (∑ x ∈ Finset.range (n - 3),
          (-1 : ℂ) ^ (x + 1 + 1 + 1) / (Nat.choose (n - 1) (x + 1 + 1 + 1) : ℂ) *
            (elemSym (n - 1) d_diff (x + 1 + 1 + 1) * (d⁻¹) ^ (x + 1 + 1 + 1))) =
        (1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
          ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
            (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [show s + 1 + 1 + 1 = s + 3 by omega, pow_add, one_div, one_div, ← inv_pow]
      ring
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    have he2' : elemSym (n - 1) d_diff 2 = (N1 * N2 * (δ j) ^ 2 - S2) / 2 := by
      linear_combination he2 / 2
    have hN1_def : ((n - 1 : ℕ) : ℂ) = N1 := rfl
    rw [h11, he1, hc2, he2', htail, hN1_def]
    have hd_def : d = 1 + δ j := rfl
    field_simp [hd_ne, hN1, hN2]
    rw [hd_def]
    ring
  rw [hrem_eq]
  -- Bound each of the three pieces!
  have hd_inv : ‖d‖⁻¹ ≤ 2 := by
    have hpos : (0 : ℝ) < ‖d‖ := by linarith
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hd_inv2 : (‖d‖ ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]
    nlinarith [inv_nonneg.mpr (norm_nonneg d)]
  have hd_inv3 : (‖d‖ ^ 3)⁻¹ ≤ 8 := by
    rw [← inv_pow]
    have h0 : 0 ≤ ‖d‖⁻¹ := inv_nonneg.mpr (norm_nonneg d)
    have hsq : (‖d‖⁻¹) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hT1 : ‖(-(δ j) ^ 3) / d ^ 2‖ ≤ 4 * M ^ 3 := by
    rw [norm_div, norm_neg, norm_pow, norm_pow, div_eq_mul_inv]
    have h3 : ‖δ j‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hδ j) 3
    have h3nn : 0 ≤ ‖δ j‖ ^ 3 := by positivity
    calc ‖δ j‖ ^ 3 * (‖d‖ ^ 2)⁻¹ ≤ M ^ 3 * 4 := mul_le_mul h3 hd_inv2 (by positivity) (by positivity)
      _ = 4 * M ^ 3 := by ring
  have hS2_norm : ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
    calc ‖S2‖ ≤ ∑ k : Fin (n - 1), ‖(δ k) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (n - 1), M ^ 2 := by
            apply Finset.sum_le_sum; intro k _
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ k) 2
      _ = ((n - 1 : ℕ) : ℝ) * M ^ 2 := by simp
  have hN1_norm : ‖N1‖ = ((n - 1 : ℕ) : ℝ) := by dsimp [N1]; simp
  have hN2_norm : ‖N2‖ = ((n - 2 : ℕ) : ℝ) := by dsimp [N2]; simp
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_ge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hB_norm : ‖S2 / (N1 * N2)‖ ≤ M ^ 2 := by
    rw [norm_div, norm_mul, hN1_norm, hN2_norm]
    rw [div_le_iff₀ (by positivity)]
    calc ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := hS2_norm
      _ = M ^ 2 * (((n - 1 : ℕ) : ℝ) * 1) := by ring
      _ ≤ M ^ 2 * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hN2_ge1 (le_of_lt hN1_pos)
  have h2d : ‖(2 : ℂ) + δ j‖ ≤ 3 := by
    calc ‖(2 : ℂ) + δ j‖ ≤ ‖(2 : ℂ)‖ + ‖δ j‖ := norm_add_le _ _
      _ ≤ 2 + M := by rw [Complex.norm_ofNat]; linarith [hδ j]
      _ ≤ 3 := by linarith
  have hT2 : ‖(S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2‖ ≤ 12 * M ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
    have hmul1 : ‖δ j‖ * ‖(2 : ℂ) + δ j‖ ≤ M * 3 :=
      mul_le_mul (hδ j) h2d (norm_nonneg _) hM0
    have hmul2 : ‖S2 / (N1 * N2)‖ * (‖δ j‖ * ‖(2 : ℂ) + δ j‖) ≤ M ^ 2 * (M * 3) :=
      mul_le_mul hB_norm hmul1 (by positivity) (by positivity)
    calc ‖S2 / (N1 * N2)‖ * (‖δ j‖ * ‖(2 : ℂ) + δ j‖) * (‖d‖ ^ 2)⁻¹
        ≤ (M ^ 2 * (M * 3)) * 4 := mul_le_mul hmul2 hd_inv2 (by positivity) (by positivity)
      _ = 12 * M ^ 3 := by ring
  have hdiff_le : ∀ k : Fin (n - 1), ‖d_diff k‖ ≤ 2 * M := by
    intro k
    dsimp [d_diff]
    calc ‖δ k - δ j‖ ≤ ‖δ k‖ + ‖δ j‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hδ k) (hδ j)
      _ = 2 * M := by ring
  have hT3 : ‖(1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
        ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
          (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3)‖ ≤
      64 * ((n - 3 : ℕ) : ℝ) * M ^ 3 := by
    rw [norm_mul, norm_div, norm_one, norm_pow]
    have hsum_le : ‖∑ s ∈ Finset.range (n - 3),
          ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
            (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3)‖ ≤
        ((n - 3 : ℕ) : ℝ) * (8 * M ^ 3) := by
      calc ‖∑ s ∈ Finset.range (n - 3), _‖
          ≤ ∑ s ∈ Finset.range (n - 3),
              ‖((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
                (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3)‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range (n - 3), 8 * M ^ 3 := by
              apply Finset.sum_le_sum; intro s hs
              have hsn : s + 3 ≤ n - 1 := by have := Finset.mem_range.mp hs; omega
              have hc_pos : (0 : ℝ) < (Nat.choose (n - 1) (s + 3) : ℝ) := by
                exact_mod_cast Nat.choose_pos hsn
              rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
                Complex.norm_natCast, norm_pow, norm_div, norm_one, one_div, one_div]
              have he_le := norm_elemSym_le (n - 1) d_diff (by linarith) hdiff_le (s + 3)
              have hd_s : (‖d‖⁻¹) ^ s ≤ 2 ^ s := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg d)) hd_inv s
              have h4M : (4 * M) ^ s ≤ 1 := by
                calc (4 * M) ^ s ≤ (1 : ℝ) ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
                  _ = 1 := one_pow s
              have hprod_le : (‖d‖⁻¹) ^ s * ‖elemSym (n - 1) d_diff (s + 3)‖ ≤
                  2 ^ s * ((Nat.choose (n - 1) (s + 3) : ℝ) * (2 * M) ^ (s + 3)) :=
                mul_le_mul hd_s he_le (norm_nonneg _) (by positivity)
              calc (Nat.choose (n - 1) (s + 3) : ℝ)⁻¹ * (‖d‖⁻¹) ^ s * ‖elemSym (n - 1) d_diff (s + 3)‖
                  = (Nat.choose (n - 1) (s + 3) : ℝ)⁻¹ * ((‖d‖⁻¹) ^ s * ‖elemSym (n - 1) d_diff (s + 3)‖) := by ring
                _ ≤ (Nat.choose (n - 1) (s + 3) : ℝ)⁻¹ *
                      (2 ^ s * ((Nat.choose (n - 1) (s + 3) : ℝ) * (2 * M) ^ (s + 3))) :=
                      mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr (le_of_lt hc_pos))
                _ = (4 * M) ^ s * (8 * M ^ 3) := by
                      have hc_ne : (Nat.choose (n - 1) (s + 3) : ℝ) ≠ 0 := ne_of_gt hc_pos
                      have h4s : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
                      rw [pow_add, mul_pow, mul_pow, mul_pow, h4s]
                      field_simp [hc_ne]
                      ring
                _ ≤ 1 * (8 * M ^ 3) := mul_le_mul_of_nonneg_right h4M (by positivity)
                _ = 8 * M ^ 3 := one_mul _
        _ = ((n - 3 : ℕ) : ℝ) * (8 * M ^ 3) := by simp
    rw [one_div]
    calc (‖d‖ ^ 3)⁻¹ * ‖∑ s ∈ Finset.range (n - 3), _‖
        ≤ 8 * (((n - 3 : ℕ) : ℝ) * (8 * M ^ 3)) :=
          mul_le_mul hd_inv3 hsum_le (norm_nonneg _) (by norm_num)
      _ = 64 * ((n - 3 : ℕ) : ℝ) * M ^ 3 := by ring
  calc ‖(-(δ j) ^ 3) / d ^ 2 + (S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2 + _‖
      ≤ ‖(-(δ j) ^ 3) / d ^ 2 + (S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2‖ + _ := norm_add_le _ _
    _ ≤ (‖(-(δ j) ^ 3) / d ^ 2‖ + ‖(S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2‖) + _ := by
          linarith [norm_add_le ((-(δ j) ^ 3) / d ^ 2) ((S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2)]
    _ ≤ (4 * M ^ 3 + 12 * M ^ 3) + 64 * ((n - 3 : ℕ) : ℝ) * M ^ 3 := by linarith
    _ = (16 + 64 * ((n - 3 : ℕ) : ℝ)) * M ^ 3 := by ring

private lemma cs2_abs_le {a b c d A B : ℝ} (h1 : a ^ 2 + b ^ 2 ≤ A ^ 2)
    (h2 : c ^ 2 + d ^ 2 ≤ B ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |a * c + b * d| ≤ A * B := by
  have hcs : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have hprod : (a * c + b * d) ^ 2 ≤ (A * B) ^ 2 := by
    calc (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := hcs
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (A * B) ^ 2 := by ring
  exact abs_le_of_sq_le_sq hprod (mul_nonneg hA hB)

/-- **TRUE MULTIVARIATE OPEN-BALL STRICT LOCAL MINIMUM (All `n ≥ 3`, All `p > n / (n - 2)`)**:
    There exists a uniform radius `r > 0` such that for EVERY nonzero centered perturbation
    `δ : Fin (n - 1) → ℂ` in the open ball `∀ k, ‖δ k‖ < r`,
      `1 < Φ_{n,p}(1 + δ)`. -/
theorem phase_transition_supercritical_ball {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : (n : ℝ) / ((n - 2 : ℕ) : ℝ) < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : Fin (n - 1) → ℂ,
      (∑ k : Fin (n - 1), δ k = 0) → (∃ k, δ k ≠ 0) → (∀ k, ‖δ k‖ < r) →
        1 < phiLp n p (fun k => 1 + δ k) := by
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_pos : 0 < p := lt_trans (div_pos hn_pos hN2_pos) hp
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  set c_x : ℝ := (p / (2 * ((n - 1 : ℕ) : ℝ))) *
    (((p - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ))
  set c_y : ℝ := (p / (2 * ((n - 1 : ℕ) : ℝ))) * ((n : ℝ) / ((n - 2 : ℕ) : ℝ))
  have hcx_pos : 0 < c_x := by
    dsimp [c_x]
    apply mul_pos (by positivity)
    rw [div_pos_iff_of_pos_right hN2_pos]
    have h1 : (n : ℝ) < p * ((n - 2 : ℕ) : ℝ) := (div_lt_iff₀ hN2_pos).mp hp
    linarith
  have hcy_pos : 0 < c_y := by dsimp [c_y]; positivity
  set c_min : ℝ := min c_x c_y
  have hcmin_pos : 0 < c_min := lt_min hcx_pos hcy_pos
  rcases n_mul_quotient_uniform_cubic_bound hn with ⟨C_R, hCR_nn, hCR⟩
  set C_E : ℝ := 3 + 6 * C_R + C_R ^ 2
  have hCE_nn : 0 ≤ C_E := by dsimp [C_E]; positivity
  set C_u : ℝ := 5 + C_E
  have hCu_pos : 0 < C_u := by dsimp [C_u]; linarith
  set q : ℝ := p / 2
  set C_3 : ℝ := |q| * C_E + |q * (q - 1) / 2| * ((3 + C_E) * (C_u + 2))
  have hC3_nn : 0 ≤ C_3 := by dsimp [C_3]; positivity
  -- Extract uniform o(u^2) bound from rpow_one_add_second_order_tendsto q
  set η : ℝ := c_min / (4 * C_u ^ 2)
  have hη_pos : 0 < η := by positivity
  have htend := Metric.tendsto_nhdsWithin_nhds.mp (rpow_one_add_second_order_tendsto q) η hη_pos
  rcases htend with ⟨u₀, hu₀_pos, hu₀_prop⟩
  have hscalar : ∀ u : ℝ, |u| < u₀ →
      |(1 + u) ^ q - 1 - q * u - (q * (q - 1) / 2) * u ^ 2| ≤ η * u ^ 2 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hdist := hu₀_prop hu0 (by simpa [Real.dist_eq] using hu)
      rw [Real.dist_eq] at hdist
      have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
      have hdiv : ((1 + u) ^ q - 1 - q * u - q * (q - 1) / 2 * u ^ 2) / u ^ 2 =
          ((1 + u) ^ q - 1 - q * u) / u ^ 2 - q * (q - 1) / 2 := by
        field_simp [hu0]
      have h1 : |((1 + u) ^ q - 1 - q * u - q * (q - 1) / 2 * u ^ 2) / u ^ 2| ≤ η := by
        rw [hdiv]; exact le_of_lt hdist
      rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq] at h1
      exact h1
  set r : ℝ := min (min (1 / 4 : ℝ) (u₀ / C_u)) (c_min / (2 * (C_3 + 1)))
  have hr_pos : 0 < r := lt_min (lt_min (by norm_num) (div_pos hu₀_pos hCu_pos)) (by positivity)
  refine ⟨r, hr_pos, ?_⟩
  intro δ hsum hne hlt
  have hne_univ : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.univ.sup' hne_univ (fun k => ‖δ k‖)
  have hδ_le_M : ∀ k : Fin (n - 1), ‖δ k‖ ≤ M := fun k => Finset.le_sup' (fun k => ‖δ k‖) (Finset.mem_univ k)
  have hM_lt_r : M < r := (Finset.sup'_lt_iff hne_univ).mpr (fun k _ => hlt k)
  have hM_pos : 0 < M := by
    rcases hne with ⟨k₀, hk₀⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hk₀) (hδ_le_M k₀)
  have hM4 : M ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hM_lt_r (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hMu : M * C_u < u₀ := by
    have h1 : M < u₀ / C_u := lt_of_lt_of_le hM_lt_r (le_trans (min_le_left _ _) (min_le_right _ _))
    exact (lt_div_iff₀ hCu_pos).mp h1
  have hMC3 : C_3 * M < c_min / 2 := by
    have h1 : M < c_min / (2 * (C_3 + 1)) := lt_of_lt_of_le hM_lt_r (min_le_right _ _)
    have h2 : M * (2 * (C_3 + 1)) < c_min := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith
  set S2 : ℂ := ∑ k : Fin (n - 1), (δ k) ^ 2
  set B : ℂ := -S2 / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ))
  set Sx : ℝ := ∑ k : Fin (n - 1), (δ k).re ^ 2
  set Sy : ℝ := ∑ k : Fin (n - 1), (δ k).im ^ 2
  have hS2_re : S2.re = Sx - Sy := by
    dsimp [S2, Sx, Sy]
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp [pow_two, Complex.mul_re]
  have hsum_re : ∑ k : Fin (n - 1), (δ k).re = 0 := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have hB_re : B.re = -(Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
    dsimp [B]
    have hcast : (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) =
        ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_re, Complex.neg_re, hS2_re]
  have hB_norm : ‖B‖ ≤ M ^ 2 := by
    dsimp [B]
    rw [norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hS2_norm : ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
      calc ‖S2‖ ≤ ∑ k : Fin (n - 1), ‖(δ k) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (n - 1), M ^ 2 := by
              apply Finset.sum_le_sum; intro k _
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ_le_M k) 2
        _ = ((n - 1 : ℕ) : ℝ) * M ^ 2 := by simp
    have hN2_ge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
    rw [div_le_iff₀ (by positivity)]
    calc ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := hS2_norm
      _ = M ^ 2 * (((n - 1 : ℕ) : ℝ) * 1) := by ring
      _ ≤ M ^ 2 * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2_ge1 (le_of_lt hN1_pos)) (by positivity)
  have hM2_le_S : M ^ 2 ≤ Sx + Sy := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne_univ (fun k => ‖δ k‖)
    have hns : M ^ 2 = (δ k₀).re ^ 2 + (δ k₀).im ^ 2 := by
      dsimp only [M]
      rw [hk₀, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 : (δ k₀).re ^ 2 ≤ Sx :=
      Finset.single_le_sum (f := fun k => (δ k).re ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
    have h2 : (δ k₀).im ^ 2 ≤ Sy :=
      Finset.single_le_sum (f := fun k => (δ k).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
    linarith
  -- Per-term lower bound for each j : Fin (n - 1)
  have hcs2 : ∀ a b c d : ℝ, (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    intro a b c d
    have h := sq_nonneg (a * d - b * c)
    linarith [show (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 by ring]
  have hterm_ge : ∀ j : Fin (n - 1),
      (q * ((δ j).re ^ 2 + (δ j).im ^ 2 + 2 * B.re) +
        (q * (q - 1) / 2) * (2 * (δ j).re) ^ 2) - C_3 * M ^ 3 - η * C_u ^ 2 * M ^ 2 ≤
      ‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + δ k) j‖ ^ p - 1 - p * (δ j).re := by
    intro j
    set Qj : ℂ := (n : ℂ) * dualSmaleQuotient n (fun k => 1 + δ k) j
    set Rj : ℂ := Qj - (1 + δ j + B)
    have hRj_norm : ‖Rj‖ ≤ C_R * M ^ 3 := by
      have h := hCR δ M (le_of_lt hM_pos) hM4 hsum hδ_le_M j
      have heq : Qj - (1 + δ j + B) = Qj - (1 + δ j - S2 / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ))) := by
        dsimp [B]; ring
      dsimp only [Rj]; rw [heq]; exact h
    set a_j : ℝ := 2 * (δ j).re
    set b_j : ℝ := (δ j).re ^ 2 + (δ j).im ^ 2 + 2 * B.re
    set E_j : ℝ := 2 * ((δ j).re * B.re + (δ j).im * B.im + Rj.re) +
      (B.re ^ 2 + B.im ^ 2) + 2 * ((δ j).re * Rj.re + (δ j).im * Rj.im) +
      2 * (B.re * Rj.re + B.im * Rj.im) + (Rj.re ^ 2 + Rj.im ^ 2)
    set u_j : ℝ := a_j + b_j + E_j
    have hQj_sq : ‖Qj‖ ^ 2 = 1 + u_j := by
      have hQj_eq : Qj = 1 + δ j + B + Rj := by dsimp [Rj]; ring
      rw [hQj_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      dsimp only [u_j, a_j, b_j, E_j]; ring
    have hQj_p : ‖Qj‖ ^ p = (1 + u_j) ^ q := by
      rw [← hQj_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; dsimp [q]; ring
    have hEj_abs : |E_j| ≤ C_E * M ^ 3 := by
      have hre_d : |(δ j).re| ≤ M := le_trans (Complex.abs_re_le_norm _) (hδ_le_M j)
      have him_d : |(δ j).im| ≤ M := le_trans (Complex.abs_im_le_norm _) (hδ_le_M j)
      have hre_B : |B.re| ≤ M ^ 2 := le_trans (Complex.abs_re_le_norm _) hB_norm
      have him_B : |B.im| ≤ M ^ 2 := le_trans (Complex.abs_im_le_norm _) hB_norm
      have hre_R : |Rj.re| ≤ C_R * M ^ 3 := le_trans (Complex.abs_re_le_norm _) hRj_norm
      have him_R : |Rj.im| ≤ C_R * M ^ 3 := le_trans (Complex.abs_im_le_norm _) hRj_norm
      have hB2 : B.re ^ 2 + B.im ^ 2 ≤ M ^ 4 := by
        have hns : B.re ^ 2 + B.im ^ 2 = ‖B‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]
        calc ‖B‖ ^ 2 ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB_norm 2
          _ = M ^ 4 := by ring
      have hR2 : Rj.re ^ 2 + Rj.im ^ 2 ≤ C_R ^ 2 * M ^ 6 := by
        have hns : Rj.re ^ 2 + Rj.im ^ 2 = ‖Rj‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]
        calc ‖Rj‖ ^ 2 ≤ (C_R * M ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRj_norm 2
          _ = C_R ^ 2 * M ^ 6 := by ring
      have hdb : |(δ j).re * B.re + (δ j).im * B.im| ≤ M ^ 3 := by
        have hcs := hcs2 (δ j).re (δ j).im B.re B.im
        have hd2 : (δ j).re ^ 2 + (δ j).im ^ 2 ≤ M ^ 2 := by
          have hns : (δ j).re ^ 2 + (δ j).im ^ 2 = ‖δ j‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [hns]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ_le_M j) 2
        have hprod : ((δ j).re * B.re + (δ j).im * B.im) ^ 2 ≤ (M ^ 3) ^ 2 := by
          calc ((δ j).re * B.re + (δ j).im * B.im) ^ 2
              ≤ ((δ j).re ^ 2 + (δ j).im ^ 2) * (B.re ^ 2 + B.im ^ 2) := hcs
            _ ≤ M ^ 2 * M ^ 4 := mul_le_mul hd2 hB2 (by positivity) (by positivity)
            _ = (M ^ 3) ^ 2 := by ring
        exact abs_le_of_sq_le_sq hprod (by positivity)
      have hdr : |(δ j).re * Rj.re + (δ j).im * Rj.im| ≤ C_R * M ^ 4 := by
        have hcs := hcs2 (δ j).re (δ j).im Rj.re Rj.im
        have hd2 : (δ j).re ^ 2 + (δ j).im ^ 2 ≤ M ^ 2 := by
          have hns : (δ j).re ^ 2 + (δ j).im ^ 2 = ‖δ j‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [hns]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ_le_M j) 2
        have hprod : ((δ j).re * Rj.re + (δ j).im * Rj.im) ^ 2 ≤ (C_R * M ^ 4) ^ 2 := by
          calc ((δ j).re * Rj.re + (δ j).im * Rj.im) ^ 2
              ≤ ((δ j).re ^ 2 + (δ j).im ^ 2) * (Rj.re ^ 2 + Rj.im ^ 2) := hcs
            _ ≤ M ^ 2 * (C_R ^ 2 * M ^ 6) := mul_le_mul hd2 hR2 (by positivity) (by positivity)
            _ = (C_R * M ^ 4) ^ 2 := by ring
        exact abs_le_of_sq_le_sq hprod (by positivity)
      have hbr : |B.re * Rj.re + B.im * Rj.im| ≤ C_R * M ^ 5 := by
        have hcs := hcs2 B.re B.im Rj.re Rj.im
        have hprod : (B.re * Rj.re + B.im * Rj.im) ^ 2 ≤ (C_R * M ^ 5) ^ 2 := by
          calc (B.re * Rj.re + B.im * Rj.im) ^ 2
              ≤ (B.re ^ 2 + B.im ^ 2) * (Rj.re ^ 2 + Rj.im ^ 2) := hcs
            _ ≤ M ^ 4 * (C_R ^ 2 * M ^ 6) := mul_le_mul hB2 hR2 (by positivity) (by positivity)
            _ = (C_R * M ^ 5) ^ 2 := by ring
        exact abs_le_of_sq_le_sq hprod (by positivity)
      have hM_le1 : M ≤ 1 := by linarith
      have hM4_le3 : M ^ 4 ≤ M ^ 3 := pow_le_pow_of_le_one (le_of_lt hM_pos) hM_le1 (by omega)
      have hM5_le3 : M ^ 5 ≤ M ^ 3 := pow_le_pow_of_le_one (le_of_lt hM_pos) hM_le1 (by omega)
      have hM6_le3 : M ^ 6 ≤ M ^ 3 := pow_le_pow_of_le_one (le_of_lt hM_pos) hM_le1 (by omega)
      have hstep : |E_j| ≤ 2 * (|(δ j).re * B.re + (δ j).im * B.im| + |Rj.re|) +
          (B.re ^ 2 + B.im ^ 2) + 2 * |(δ j).re * Rj.re + (δ j).im * Rj.im| +
          2 * |B.re * Rj.re + B.im * Rj.im| + (Rj.re ^ 2 + Rj.im ^ 2) := by
        dsimp only [E_j]
        have ht1 := abs_add_le (2 * ((δ j).re * B.re + (δ j).im * B.im + Rj.re) +
          (B.re ^ 2 + B.im ^ 2) + 2 * ((δ j).re * Rj.re + (δ j).im * Rj.im) +
          2 * (B.re * Rj.re + B.im * Rj.im)) (Rj.re ^ 2 + Rj.im ^ 2)
        have ht2 := abs_add_le (2 * ((δ j).re * B.re + (δ j).im * B.im + Rj.re) +
          (B.re ^ 2 + B.im ^ 2) + 2 * ((δ j).re * Rj.re + (δ j).im * Rj.im))
          (2 * (B.re * Rj.re + B.im * Rj.im))
        have ht3 := abs_add_le (2 * ((δ j).re * B.re + (δ j).im * B.im + Rj.re) +
          (B.re ^ 2 + B.im ^ 2)) (2 * ((δ j).re * Rj.re + (δ j).im * Rj.im))
        have ht4 := abs_add_le (2 * ((δ j).re * B.re + (δ j).im * B.im + Rj.re)) (B.re ^ 2 + B.im ^ 2)
        have ht5 := abs_add_le ((δ j).re * B.re + (δ j).im * B.im) Rj.re
        simp only [abs_of_nonneg (by positivity : 0 ≤ Rj.re ^ 2 + Rj.im ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ B.re ^ 2 + B.im ^ 2),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht1 ht2 ht3 ht4
        linarith
      have hCR4 : C_R * M ^ 4 ≤ C_R * M ^ 3 := mul_le_mul_of_nonneg_left hM4_le3 hCR_nn
      have hCR5 : C_R * M ^ 5 ≤ C_R * M ^ 3 := mul_le_mul_of_nonneg_left hM5_le3 hCR_nn
      have hCR6 : C_R ^ 2 * M ^ 6 ≤ C_R ^ 2 * M ^ 3 := mul_le_mul_of_nonneg_left hM6_le3 (sq_nonneg _)
      dsimp only [C_E]
      linarith
    have haj_abs : |a_j| ≤ 2 * M := by
      dsimp only [a_j]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [le_trans (Complex.abs_re_le_norm _) (hδ_le_M j)]
    have hbj_abs : |b_j| ≤ 3 * M ^ 2 := by
      dsimp only [b_j]
      have hd2 : (δ j).re ^ 2 + (δ j).im ^ 2 ≤ M ^ 2 := by
        have hns : (δ j).re ^ 2 + (δ j).im ^ 2 = ‖δ j‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ_le_M j) 2
      have hre_B : |B.re| ≤ M ^ 2 := le_trans (Complex.abs_re_le_norm _) hB_norm
      have ht := abs_add_le ((δ j).re ^ 2 + (δ j).im ^ 2) (2 * B.re)
      rw [abs_of_nonneg (by positivity : 0 ≤ (δ j).re ^ 2 + (δ j).im ^ 2),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
      linarith
    have huj_abs : |u_j| ≤ C_u * M := by
      dsimp only [u_j, C_u]
      have hM_le1 : M ≤ 1 := by linarith
      have hM2_le : M ^ 2 ≤ M := by simpa using pow_le_pow_of_le_one (le_of_lt hM_pos) hM_le1 (show 1 ≤ 2 by omega)
      have hM3_le : M ^ 3 ≤ M := by simpa using pow_le_pow_of_le_one (le_of_lt hM_pos) hM_le1 (show 1 ≤ 3 by omega)
      have hCE3 : C_E * M ^ 3 ≤ C_E * M := mul_le_mul_of_nonneg_left hM3_le hCE_nn
      have ht1 := abs_add_le (a_j + b_j) E_j
      have ht2 := abs_add_le a_j b_j
      linarith
    have huj_lt : |u_j| < u₀ := by
      calc |u_j| ≤ C_u * M := huj_abs
        _ = M * C_u := mul_comm _ _
        _ < u₀ := hMu
    have hsc := hscalar u_j huj_lt
    have hsc_lo : (1 + u_j) ^ q ≥ 1 + q * u_j + (q * (q - 1) / 2) * u_j ^ 2 - η * u_j ^ 2 := by
      linarith [(abs_le.mp hsc).1]
    have huj_sq_le : u_j ^ 2 ≤ C_u ^ 2 * M ^ 2 := by
      have : |u_j| ^ 2 ≤ (C_u * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huj_abs 2
      rw [sq_abs] at this; linarith
    have hu2_diff : |u_j ^ 2 - a_j ^ 2| ≤ ((3 + C_E) * (C_u + 2)) * M ^ 3 := by
      have hfac : u_j ^ 2 - a_j ^ 2 = (b_j + E_j) * (u_j + a_j) := by dsimp [u_j]; ring
      rw [hfac, abs_mul]
      have h1 : |b_j + E_j| ≤ (3 + C_E) * M ^ 2 := by
        have hM_le1 : M ≤ 1 := by linarith
        have hM3_le2 : M ^ 3 ≤ M ^ 2 := pow_le_pow_of_le_one (le_of_lt hM_pos) hM_le1 (by omega)
        have hCE32 : C_E * M ^ 3 ≤ C_E * M ^ 2 := mul_le_mul_of_nonneg_left hM3_le2 hCE_nn
        have := abs_add_le b_j E_j
        linarith
      have h2 : |u_j + a_j| ≤ (C_u + 2) * M := by
        have := abs_add_le u_j a_j
        linarith
      calc |b_j + E_j| * |u_j + a_j| ≤ ((3 + C_E) * M ^ 2) * ((C_u + 2) * M) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = ((3 + C_E) * (C_u + 2)) * M ^ 3 := by ring
    have hqE : -(q * E_j) ≤ |q| * C_E * M ^ 3 := by
      calc -(q * E_j) ≤ |q * E_j| := neg_le_abs _
        _ = |q| * |E_j| := abs_mul q E_j
        _ ≤ |q| * (C_E * M ^ 3) := mul_le_mul_of_nonneg_left hEj_abs (abs_nonneg _)
        _ = |q| * C_E * M ^ 3 := by ring
    have hq2u : -((q * (q - 1) / 2) * (u_j ^ 2 - a_j ^ 2)) ≤
        |q * (q - 1) / 2| * ((3 + C_E) * (C_u + 2)) * M ^ 3 := by
      calc -((q * (q - 1) / 2) * (u_j ^ 2 - a_j ^ 2))
          ≤ |(q * (q - 1) / 2) * (u_j ^ 2 - a_j ^ 2)| := neg_le_abs _
        _ = |q * (q - 1) / 2| * |u_j ^ 2 - a_j ^ 2| := abs_mul _ _
        _ ≤ |q * (q - 1) / 2| * (((3 + C_E) * (C_u + 2)) * M ^ 3) :=
            mul_le_mul_of_nonneg_left hu2_diff (abs_nonneg _)
        _ = |q * (q - 1) / 2| * ((3 + C_E) * (C_u + 2)) * M ^ 3 := by ring
    have hpa : q * a_j = p * (δ j).re := by dsimp [q, a_j]; ring
    have hsplit : q * u_j + (q * (q - 1) / 2) * u_j ^ 2 =
        p * (δ j).re + (q * b_j + (q * (q - 1) / 2) * a_j ^ 2) +
        q * E_j + (q * (q - 1) / 2) * (u_j ^ 2 - a_j ^ 2) := by
      dsimp only [u_j]; rw [← hpa]; ring
    change _ ≤ ‖Qj‖ ^ p - 1 - p * (δ j).re
    rw [hQj_p]
    have hη_bound : η * u_j ^ 2 ≤ η * C_u ^ 2 * M ^ 2 := by
      have := mul_le_mul_of_nonneg_left huj_sq_le (le_of_lt hη_pos)
      linarith
    dsimp only [C_3, a_j, b_j] at hqE hq2u hsplit ⊢
    linarith
  -- Sum hterm_ge over j : Fin (n - 1) and divide by (n - 1)
  have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n - 1)))) (fun j _ => hterm_ge j)
  have hN1_ne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := ne_of_gt hN1_pos
  have hN2_ne : (((n - 2 : ℕ) : ℝ)) ≠ 0 := ne_of_gt hN2_pos
  have hquad_sum : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1),
      (q * ((δ j).re ^ 2 + (δ j).im ^ 2 + 2 * B.re) +
        (q * (q - 1) / 2) * (2 * (δ j).re) ^ 2) =
      c_x * Sx + c_y * Sy := by
    rw [hB_re]
    have hexp : ∑ j : Fin (n - 1),
        (q * ((δ j).re ^ 2 + (δ j).im ^ 2 + 2 * (-(Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) +
          (q * (q - 1) / 2) * (2 * (δ j).re) ^ 2) =
        ∑ j : Fin (n - 1), (((p / 2) * (p - 1)) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
          p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) := by
      apply Finset.sum_congr rfl; intro j _; dsimp [q]; ring
    rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c_x, c_y, Sx, Sy]
    rw [hncast]
    field_simp [hN1_ne, hN2_ne]
    ring
  have hphi_sum : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1),
      (‖(n : ℂ) * dualSmaleQuotient n (fun k => 1 + δ k) j‖ ^ p - 1 - p * (δ j).re) =
      phiLp n p (fun k => 1 + δ k) - 1 := by
    unfold phiLp
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_re, mul_zero, sub_zero]
    field_simp [hN1_ne]
  have havg_ge : c_x * Sx + c_y * Sy - C_3 * M ^ 3 - η * C_u ^ 2 * M ^ 2 ≤
      phiLp n p (fun k => 1 + δ k) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ))
    rw [hphi_sum] at hmul
    have hL : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1),
        ((q * ((δ j).re ^ 2 + (δ j).im ^ 2 + 2 * B.re) +
          (q * (q - 1) / 2) * (2 * (δ j).re) ^ 2) - C_3 * M ^ 3 - η * C_u ^ 2 * M ^ 2) =
        c_x * Sx + c_y * Sy - C_3 * M ^ 3 - η * C_u ^ 2 * M ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_sub, mul_sub, hquad_sum]
      field_simp [hN1_ne]
    linarith
  have hquad_ge : c_min * M ^ 2 ≤ c_x * Sx + c_y * Sy := by
    have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSy_nn : 0 ≤ Sy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc c_min * M ^ 2 ≤ c_min * (Sx + Sy) := mul_le_mul_of_nonneg_left hM2_le_S (le_of_lt hcmin_pos)
      _ = c_min * Sx + c_min * Sy := mul_add _ _ _
      _ ≤ c_x * Sx + c_y * Sy :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hSx_nn)
                     (mul_le_mul_of_nonneg_right (min_le_right _ _) hSy_nn)
  have hηCu : η * C_u ^ 2 = c_min / 4 := by
    dsimp only [η]
    have hCu2 : C_u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hCu_pos)
    field_simp [hCu2]
  have hrem_pos : 0 < (c_min - C_3 * M - c_min / 4) * M ^ 2 := by
    apply mul_pos (by linarith) (sq_pos_of_ne_zero (ne_of_gt hM_pos))
  have hfinal : (c_min - C_3 * M - c_min / 4) * M ^ 2 ≤ phiLp n p (fun k => 1 + δ k) - 1 := by
    rw [hηCu] at havg_ge
    have hexp : (c_min - C_3 * M - c_min / 4) * M ^ 2 =
        c_min * M ^ 2 - C_3 * M ^ 3 - c_min / 4 * M ^ 2 := by ring
    linarith
  linarith

/-- **Open-Ball Strict Local Minimum for `L^2` Dual Smale for ALL `n ≥ 5`**. -/
theorem L2_dual_smale_strict_local_min_ball_all_n_ge_5 {n : ℕ} (hn : 5 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : Fin (n - 1) → ℂ,
      (∑ k : Fin (n - 1), δ k = 0) → (∃ k, δ k ≠ 0) → (∀ k, ‖δ k‖ < r) →
        1 < phiL2 n (fun k => 1 + δ k) := by
  have hp : (n : ℝ) / ((n - 2 : ℕ) : ℝ) < (2 : ℝ) := by
    have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    rw [div_lt_iff₀ hN2_pos]
    have hnat : n < 2 * (n - 2) := by omega
    have hreal : (n : ℝ) < (2 * (n - 2) : ℕ) := by exact_mod_cast hnat
    push_cast at hreal; linarith
  rcases phase_transition_supercritical_ball (by omega : 3 ≤ n) hp with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun δ hsum hne hlt => by rw [← phiLp_two_eq_phiL2]; exact hball δ hsum hne hlt⟩

/-- **Open-Ball Strict Local Minimum for `L^4` Dual Smale for ALL `n ≥ 3`**. -/
theorem L4_dual_smale_strict_local_min_ball_all_n {n : ℕ} (hn : 3 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : Fin (n - 1) → ℂ,
      (∑ k : Fin (n - 1), δ k = 0) → (∃ k, δ k ≠ 0) → (∀ k, ‖δ k‖ < r) →
        1 < phiL4 n (fun k => 1 + δ k) := by
  have hp : (n : ℝ) / ((n - 2 : ℕ) : ℝ) < (4 : ℝ) := by
    have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    rw [div_lt_iff₀ hN2_pos]
    have hnat : n < 4 * (n - 2) := by omega
    have hreal : (n : ℝ) < (4 * (n - 2) : ℕ) := by exact_mod_cast hnat
    push_cast at hreal; linarith
  rcases phase_transition_supercritical_ball hn hp with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun δ hsum hne hlt => by rw [← phiLp_four_eq_phiL4]; exact hball δ hsum hne hlt⟩

end DualSmaleLp
