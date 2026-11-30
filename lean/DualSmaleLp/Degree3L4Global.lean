/-
  DualSmaleLp/Degree3L4Global.lean

  Unconditional pure algebraic Sum-of-Squares proof of the global L^4 Dual Smale
  Mean Value Inequality for ALL complex cubic polynomials (`n = 3`), with strict
  equality characterization:
    Φ_{3,4}(P) = (1/2) * (‖3 P(ζ_1)/ζ_1‖^4 + ‖3 P(ζ_2)/ζ_2‖^4) ≥ 1,
  with equality if and only if ζ_1 = ζ_2 (i.e. `P` is the extremal cubic
  `P(z) = (1 - (1 - c*z)^3) / (3*c)`).

  Key exact algebraic identity (for `w = (1, z)`, `t = ‖z‖ > 0`, `d = 2*(t - Re z) ≥ 0`):
    32 * t^4 * (Φ_{3,4}(1, z) - 1)
      = (t - 1)^2 * Q_6(t)
        + 6 * d * (t^4 * (t - 3)^2 + (3 * t - 1)^2)
        + 9 * d^2 * (t^4 + 1),
  where
    Q_6(t) = (1/4)*(t^3 - 5*t^2 - 5*t + 1)^2 + (3/4)*(t^3 - 5*t^2 + 5*t - 1)^2 + 3*t^2*(t - 1)^2 > 0
  for ALL real `t : ℝ`.
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-- Explicit evaluation of `3 * dualSmaleQuotient 3 ![1, z] 0 = (3 - z) / 2`. -/
lemma three_mul_quotient_zero (z : ℂ) :
    (3 : ℂ) * dualSmaleQuotient 3 ![1, z] 0 = (3 - z) / 2 := by
  unfold dualSmaleQuotient
  simp [Finset.sum_range_succ, elemSym]
  ring

/-- Explicit evaluation of `3 * dualSmaleQuotient 3 ![1, z] 1 = (3 * z - 1) / (2 * z)` for `z ≠ 0`. -/
lemma three_mul_quotient_one {z : ℂ} (hz : z ≠ 0) :
    (3 : ℂ) * dualSmaleQuotient 3 ![1, z] 1 = (3 * z - 1) / (2 * z) := by
  unfold dualSmaleQuotient
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hz]
  ring

/-- The palindromic sextic `Q_6(t) = t^6 - 10*t^5 + 33*t^4 - 32*t^3 + 33*t^2 - 10*t + 1` is
    an explicit sum of three squares and is strictly positive for ALL `t : ℝ`. -/
lemma degree3_Q6_pos (t : ℝ) :
    0 < t ^ 6 - 10 * t ^ 5 + 33 * t ^ 4 - 32 * t ^ 3 + 33 * t ^ 2 - 10 * t + 1 := by
  have hsos :
      t ^ 6 - 10 * t ^ 5 + 33 * t ^ 4 - 32 * t ^ 3 + 33 * t ^ 2 - 10 * t + 1 =
        (1 / 4 : ℝ) * (t ^ 3 - 5 * t ^ 2 - 5 * t + 1) ^ 2 +
        (3 / 4 : ℝ) * (t ^ 3 - 5 * t ^ 2 + 5 * t - 1) ^ 2 +
        3 * t ^ 2 * (t - 1) ^ 2 := by
    ring
  rw [hsos]
  have h1 : 0 ≤ (1 / 4 : ℝ) * (t ^ 3 - 5 * t ^ 2 - 5 * t + 1) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 4 : ℝ) * (t ^ 3 - 5 * t ^ 2 + 5 * t - 1) ^ 2 := by positivity
  have h3 : 0 ≤ 3 * t ^ 2 * (t - 1) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hz1 : t ^ 3 - 5 * t ^ 2 - 5 * t + 1 = 0 := by nlinarith
  have hz2 : t ^ 3 - 5 * t ^ 2 + 5 * t - 1 = 0 := by nlinarith
  have ht : t = 1 / 5 := by linarith
  subst ht
  norm_num at hz1

/-- Exact global SOS identity for `n = 3, L^4` at `w = ![1, z]` (`z ≠ 0`). -/
theorem degree3_L4_exact_sos {z : ℂ} (hz : z ≠ 0) :
    32 * ‖z‖ ^ 4 * (phiL4 3 ![1, z] - 1) =
      (‖z‖ - 1) ^ 2 * (‖z‖ ^ 6 - 10 * ‖z‖ ^ 5 + 33 * ‖z‖ ^ 4 - 32 * ‖z‖ ^ 3 +
          33 * ‖z‖ ^ 2 - 10 * ‖z‖ + 1) +
      6 * (2 * (‖z‖ - z.re)) * (‖z‖ ^ 4 * (‖z‖ - 3) ^ 2 + (3 * ‖z‖ - 1) ^ 2) +
      9 * (2 * (‖z‖ - z.re)) ^ 2 * (‖z‖ ^ 4 + 1) := by
  have htpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have htne : ‖z‖ ≠ 0 := ne_of_gt htpos
  have hphi : phiL4 3 ![1, z] =
      (1 / 2 : ℝ) * (‖(3 - z) / 2‖ ^ 4 + ‖(3 * z - 1) / (2 * z)‖ ^ 4) := by
    unfold phiL4
    rw [Fin.sum_univ_two]
    have h3 : ((3 : ℕ) : ℂ) = 3 := by norm_num
    rw [h3, three_mul_quotient_zero, three_mul_quotient_one hz]
    norm_num
  rw [hphi]
  have hn1 : ‖(3 - z) / 2‖ ^ 2 = (9 - 6 * z.re + ‖z‖ ^ 2) / 4 := by
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    norm_num
    ring
  have hn2 : ‖(3 * z - 1) / (2 * z)‖ ^ 2 = (9 * ‖z‖ ^ 2 - 6 * z.re + 1) / (4 * ‖z‖ ^ 2) := by
    rw [norm_div, norm_mul, div_pow, mul_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im]
    norm_num
    ring
  have hp1 : ‖(3 - z) / 2‖ ^ 4 = ((9 - 6 * z.re + ‖z‖ ^ 2) / 4) ^ 2 := by
    calc ‖(3 - z) / 2‖ ^ 4 = (‖(3 - z) / 2‖ ^ 2) ^ 2 := by ring
      _ = ((9 - 6 * z.re + ‖z‖ ^ 2) / 4) ^ 2 := by rw [hn1]
  have hp2 : ‖(3 * z - 1) / (2 * z)‖ ^ 4 =
      ((9 * ‖z‖ ^ 2 - 6 * z.re + 1) / (4 * ‖z‖ ^ 2)) ^ 2 := by
    calc ‖(3 * z - 1) / (2 * z)‖ ^ 4 = (‖(3 * z - 1) / (2 * z)‖ ^ 2) ^ 2 := by ring
      _ = ((9 * ‖z‖ ^ 2 - 6 * z.re + 1) / (4 * ‖z‖ ^ 2)) ^ 2 := by rw [hn2]
  rw [hp1, hp2]
  field_simp [htne]
  ring

/-- **Global L^4 Dual Smale Inequality for `n = 3` (on inverse critical points `w : Fin 2 → ℂ`)**,
    with strict equality iff `w 0 = w 1`. -/
theorem degree3_L4_global (w : Fin 2 → ℂ) (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiL4 3 w ∧ (phiL4 3 w = 1 ↔ w 0 = w 1) := by
  have hw0 : w 0 ≠ 0 := hw 0
  have hw1 : w 1 ≠ 0 := hw 1
  set z : ℂ := w 1 / w 0
  have hz : z ≠ 0 := div_ne_zero hw1 hw0
  have hscale : phiL4 3 w = phiL4 3 ![1, z] := by
    have hfun : (fun k : Fin 2 => (w 0)⁻¹ * w k) = ![1, z] := by
      ext k
      fin_cases k
      · simp [inv_mul_cancel₀ hw0]
      · simp [z, div_eq_inv_mul]
    rw [← phiL4_scale (n := 3) w (inv_ne_zero hw0), hfun]
  rw [hscale]
  have hid := degree3_L4_exact_sos hz
  have htpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hQpos := degree3_Q6_pos ‖z‖
  have hd_nn : 0 ≤ 2 * (‖z‖ - z.re) := by linarith [Complex.re_le_norm z]
  have hterm1 : 0 ≤ (‖z‖ - 1) ^ 2 *
      (‖z‖ ^ 6 - 10 * ‖z‖ ^ 5 + 33 * ‖z‖ ^ 4 - 32 * ‖z‖ ^ 3 + 33 * ‖z‖ ^ 2 - 10 * ‖z‖ + 1) :=
    mul_nonneg (sq_nonneg _) (le_of_lt hQpos)
  have hterm2 : 0 ≤ 6 * (2 * (‖z‖ - z.re)) * (‖z‖ ^ 4 * (‖z‖ - 3) ^ 2 + (3 * ‖z‖ - 1) ^ 2) := by
    positivity
  have hterm3 : 0 ≤ 9 * (2 * (‖z‖ - z.re)) ^ 2 * (‖z‖ ^ 4 + 1) := by positivity
  have hge0 : 0 ≤ 32 * ‖z‖ ^ 4 * (phiL4 3 ![1, z] - 1) := by linarith
  have hfac_pos : (0 : ℝ) < 32 * ‖z‖ ^ 4 := by positivity
  have hge1 : 1 ≤ phiL4 3 ![1, z] := by nlinarith
  refine ⟨hge1, ?_⟩
  constructor
  · intro heq
    have h0 : 32 * ‖z‖ ^ 4 * (phiL4 3 ![1, z] - 1) = 0 := by rw [heq]; ring
    have ht1 : (‖z‖ - 1) ^ 2 = 0 := by nlinarith
    have hnorm1 : ‖z‖ = 1 := by nlinarith
    have hd0 : 2 * (‖z‖ - z.re) = 0 := by nlinarith
    have hre1 : z.re = 1 := by linarith
    have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at hsq
      nlinarith
    have him0 : z.im = 0 := by nlinarith
    have hz1 : z = 1 := Complex.ext (by simpa using hre1) (by simpa using him0)
    have hdiv : w 1 / w 0 = 1 := hz1
    exact ((div_eq_one_iff_eq hw0).mp hdiv).symm
  · intro heq
    have hz1 : z = 1 := by simp [z, heq, hw1]
    rw [hz1]
    have h0 : 32 * ‖(1 : ℂ)‖ ^ 4 * (phiL4 3 ![1, 1] - 1) = 0 := by
      rw [degree3_L4_exact_sos one_ne_zero]
      norm_num
    have h32 : (32 : ℝ) * ‖(1 : ℂ)‖ ^ 4 ≠ 0 := by norm_num
    have := mul_eq_zero.mp h0
    rcases this with h | h
    · exact absurd h h32
    · linarith

/-- **LITERAL `P : ℂ[X]` THEOREM (Global L^4 Dual Smale Inequality for All Complex Cubics)**:
    For EVERY normalized cubic polynomial `P : ℂ[X]` (`P.natDegree = 3`, `P(0) = 0`, `P'(0) = 1`):
      1. `1 ≤ polyPhiLp 3 4 P`, and
      2. equality `polyPhiLp 3 4 P = 1` holds if and only if `P` is an extremal cubic
         `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z)^3) / (3 * c)`. -/
theorem degree3_L4_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 3)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 3 4 P ∧
      (polyPhiLp 3 4 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 3) / (3 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 3) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiLp_eq_phiLp 4 P w hw hP hroots, phiLp_four_eq_phiL4]
  have hmain := degree3_L4_global w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · intro heq
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 2 => w 0 := by
      ext k; fin_cases k
      · rfl
      · exact heq.symm
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 3) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : P = polyFromInvCrits 3 (fun _ => c) := by
      apply Polynomial.funext
      intro z
      rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 3) (by omega) c hc z).symm
    have hderiv : derivative (polyFromInvCrits 3 w) = derivative (polyFromInvCrits 3 (fun _ => c)) := by
      rw [← hP, hPeq]
    -- Both (w 0)⁻¹ and (w 1)⁻¹ are roots of derivative (polyFromInvCrits 3 (fun _ => c)) = (1 - c X)^2
    have hroot : ∀ j : Fin 2, w j = c := by
      intro j
      have hr : (derivative (polyFromInvCrits 3 (fun _ => c))).eval (w j)⁻¹ = 0 := by
        rw [← hderiv]
        exact is_critical_point_inv (n := 3) (by omega) w j (hw j)
      have hev : (derivative (polyFromInvCrits 3 (fun _ => c))).eval (w j)⁻¹ = (1 - c * (w j)⁻¹) ^ 2 := by
        rw [derivative_polyFromInvCrits]
        have h1 : (∑ m ∈ Finset.range 3, C ((-1 : ℂ) ^ m * elemSym 2 (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
            ∑ m ∈ Finset.range 3, (-1 : ℂ) ^ m * elemSym 2 (fun _ => c) m * ((w j)⁻¹) ^ m := by
          change (Polynomial.evalRingHom (w j)⁻¹) _ = _
          rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
        rw [h1, ← prod_one_sub_eq_sum_elemSym]
        simp [pow_two]
      rw [hev] at hr
      have h1 : 1 - c * (w j)⁻¹ = 0 := eq_zero_of_pow_eq_zero hr
      have h2 : c * (w j)⁻¹ = 1 := by linear_combination -h1
      have h3 : c = w j := by
        calc c = c * (w j)⁻¹ * w j := by rw [mul_assoc, inv_mul_cancel₀ (hw j), mul_one]
          _ = 1 * w j := by rw [h2]
          _ = w j := one_mul _
      exact h3.symm
    rw [hroot 0, hroot 1]

end DualSmaleLp
