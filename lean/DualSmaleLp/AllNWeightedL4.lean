/-
  DualSmaleLp/AllNWeightedL4.lean

  The Master All-(n, p, k) Weighted L^p Dual Smale Phase-Transition Theorem,
  the All-(n, k) Cauchy-Schwarz L^4 Functional Ψ_{n,k}, the All-n Denominator-Clearing
  Polynomial Identity, Uniform Open-Ball Strict Local Minimality, and Unconditional
  Global Pure-Polynomial Weighted-L^2 SOS Proofs (implying Classical Dual Smale!)
  for Degrees n = 3, 4, and 5.

  Core functionals:
    Φ^{(k)}_{n,p}(w) := (∑_j ‖w_j‖^(2k) * ‖n * Q_j(w)‖^p) / (∑_j ‖w_j‖^(2k)),
    Ψ_{n,k}(w)       := (∑_j ‖w_j‖^(2k) * ‖n * Q_j(w)‖^2)^2 / ((n - 1) * ∑_j ‖w_j‖^(4k)).

  Key results proved (pure kernel verification, zero external trust):
  1. Classical Dual Smale & L^4 bridges:
       Φ^{(k)}_{n,p}(w) ≥ 1  ==>  ∃ j, ‖n * Q_j(w)‖ ≥ 1   (for ALL n ≥ 2, p > 0, k ∈ ℝ),
       Ψ_{n,k}(w) ≤ Φ_{n,4}(w)                             (for ALL n ≥ 2, k ∈ ℝ).
  2. Master All-(n, p, k) Weighted Phase-Transition Theorem (all n ≥ 3, p, k ∈ ℝ, centered δ):
       lim_{ε→0} (Φ^{(k)}_{n,p}(1 + ε*δ) - 1) / ε^2
         = (p / (2*(n-1))) * ((((p + 4k - 1)*(n - 2) - 2)/(n - 2)) * ∑(Re δ_j)^2
                              + (n / (n - 2)) * ∑(Im δ_j)^2).
     Hence the phase-transition threshold shifts linearly by -4k:
       p_c(n, k) = n / (n - 2) - 4k   <==>   p + 4k > n / (n - 2).
     In particular, at the denominator-clearing exponent k = n - 2 and p = 2,
     Φ^{(n-2)}_{n,2} is strictly locally minimal on a uniform open ball for ALL n ≥ 3!
  3. Master All-(n, k) Cauchy-Schwarz Ψ_{n,k} Phase-Transition Theorem (all n ≥ 3, k ∈ ℝ):
       lim_{ε→0} (Ψ_{n,k}(1 + ε*δ) - 1) / ε^2
         = (2 / (n - 1)) * ((((3 - 2*(k - 1)^2)*(n - 2) - 2)/(n - 2)) * ∑(Re δ_j)^2
                            + (n / (n - 2)) * ∑(Im δ_j)^2).
     Uniquely maximized at k = 1 for ALL n ≥ 3, matching the exact 2nd-order Hessian of Φ_{n,4}!
  4. Exact All-n Denominator-Clearing Polynomial Identity:
       w_j^(n-2) * (n * Q_j(w)) = ∑_{m=0}^{n-2} ((-1)^m * n / (m + 1)) * e_m(w) * w_j^(n-2-m)
                                  + (-1)^(n-1) * ∏_{i ≠ j} w_i
     is a pure homogeneous degree-(n-2) polynomial in w with zero divisions.
  5. Uniform Multivariate Open-Ball Strict Local Minimality for Φ^{(k)}_{n,p} whenever
     p > 0 and p + 4k > n / (n - 2) (and in particular for Φ^{(n-2)}_{n,2} for all n ≥ 3).
  6. Unconditional Global Pure-Polynomial Weighted-L^2 SOS Certificates & Classical Dual Smale:
     - Degree n = 3 (k = 1): pure degree-2 SOS `6 * ‖w0 - w1‖^2`.
     - Degree n = 4 (k = 2): pure degree-4 3-term integer SOS:
         6*‖a^2+b^2+c^2-ab-bc-ca‖^2 + 2*∑_cyc ‖2a^2-b^2-c^2-a(b+c)+2bc‖^2 + (9/2)*∑_cyc (‖a‖^2-‖b‖^2)^2.
     - Degree n = 5 (k = 3): pure degree-6 S_4-isotypic exact rational SOS (8 blocks, zero multiplier!)
       proving unconditional global Φ^{(3)}_{5,2}(P) ≥ 1 (with strict uniqueness) and
       Classical Dual Smale `∃ ζ, P'(ζ) = 0 ∧ 1 ≤ ‖5 * P(ζ) / ζ‖` for ALL complex quintics!
-/

import DualSmaleLp.Defs
import DualSmaleLp.AllNPhaseTransition
import DualSmaleLp.EqualModulusL2

open scoped BigOperators Topology
open Polynomial Complex Filter

namespace DualSmaleLp

/-! ### Part 1: Weighted `L^p` & Cauchy-Schwarz `Ψ_{n,k}` Definitions and Core Bridges -/

/-- Weighted `L^p` Dual Smale functional:
    `Φ^{(k)}_{n,p}(w) = (∑_j ‖w_j‖^(2k) * ‖n * Q_j(w)‖^p) / (∑_j ‖w_j‖^(2k))`. -/
noncomputable def phiWeighted (n : ℕ) (p k : ℝ) (w : Fin (n - 1) → ℂ) : ℝ :=
  (∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p) /
    (∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k))

/-- Cauchy-Schwarz weighted `L^4` lower-bound functional:
    `Ψ_{n,k}(w) = (∑_j ‖w_j‖^(2k) * ‖n * Q_j(w)‖^2)^2 / ((n - 1) * ∑_j ‖w_j‖^(4k))`. -/
noncomputable def psiWeighted (n : ℕ) (k : ℝ) (w : Fin (n - 1) → ℂ) : ℝ :=
  (∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℕ)) ^ 2 /
    (((n - 1 : ℕ) : ℝ) * ∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k))

/-- Intrinsic weighted `L^p` Dual Smale functional on any polynomial `P : ℂ[X]`,
    weighting each critical point `ζ` by `‖ζ‖^(-2k) = ‖w‖^(2k)`. -/
noncomputable def polyPhiWeighted (n : ℕ) (p k : ℝ) (P : ℂ[X]) : ℝ :=
  ((derivative P).roots.map (fun ζ => ‖ζ‖ ^ (-(2 * k)) * ‖(n : ℂ) * (P.eval ζ / ζ)‖ ^ p)).sum /
    ((derivative P).roots.map (fun ζ => ‖ζ‖ ^ (-(2 * k)))).sum

lemma phiWeighted_zero_eq_phiLp {n : ℕ} (p : ℝ) (w : Fin (n - 1) → ℂ) :
    phiWeighted n p 0 w = phiLp n p w := by
  unfold phiWeighted phiLp
  simp only [mul_zero, Real.rpow_zero, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma phiWeighted_scale {n : ℕ} (p k : ℝ) (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    phiWeighted n p k (fun j => c * w j) = phiWeighted n p k w := by
  unfold phiWeighted
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcr_ne : ‖c‖ ^ (2 * k) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc_pos (2 * k))
  have hnum : ∑ j : Fin (n - 1),
      ‖c * w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n (fun i => c * w i) j‖ ^ p =
      ‖c‖ ^ (2 * k) * ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (w j)),
      dualSmaleQuotient_scale w j hc, mul_assoc]
  have hden : ∑ j : Fin (n - 1), ‖c * w j‖ ^ (2 * k) =
      ‖c‖ ^ (2 * k) * ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (w j))]
  rw [hnum, hden, mul_div_mul_left _ _ hcr_ne]

lemma psiWeighted_scale {n : ℕ} (k : ℝ) (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    psiWeighted n k (fun j => c * w j) = psiWeighted n k w := by
  unfold psiWeighted
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcr_ne : ‖c‖ ^ (4 * k) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc_pos (4 * k))
  have hnum : (∑ j : Fin (n - 1),
      ‖c * w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n (fun i => c * w i) j‖ ^ (2 : ℕ)) ^ 2 =
      ‖c‖ ^ (4 * k) * (∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℕ)) ^ 2 := by
    have h1 : ∑ j : Fin (n - 1),
        ‖c * w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n (fun i => c * w i) j‖ ^ (2 : ℕ) =
        ‖c‖ ^ (2 * k) * ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℕ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (w j)),
        dualSmaleQuotient_scale w j hc, mul_assoc]
    rw [h1, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg c)]
    congr 2; ring
  have hden : ((n - 1 : ℕ) : ℝ) * ∑ j : Fin (n - 1), ‖c * w j‖ ^ (4 * k) =
      ‖c‖ ^ (4 * k) * (((n - 1 : ℕ) : ℝ) * ∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k)) := by
    have h2 : ∑ j : Fin (n - 1), ‖c * w j‖ ^ (4 * k) =
        ‖c‖ ^ (4 * k) * ∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (w j))]
    rw [h2]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hcr_ne]

/-- **Bridge connecting `polyPhiWeighted` on `P : ℂ[X]` to `phiWeighted` on `w`**. -/
theorem polyPhiWeighted_eq_phiWeighted {n : ℕ} (p k : ℝ) (P : ℂ[X]) (w : Fin (n - 1) → ℂ)
    (hw : ∀ j, w j ≠ 0)
    (hP : P = polyFromInvCrits n w)
    (hroots : (derivative P).roots = (List.ofFn (fun j => (w j)⁻¹) : Multiset ℂ)) :
    polyPhiWeighted n p k P = phiWeighted n p k w := by
  unfold polyPhiWeighted phiWeighted
  have hwt : ∀ j : Fin (n - 1), ‖(w j)⁻¹‖ ^ (-(2 * k)) = ‖w j‖ ^ (2 * k) := by
    intro j
    rw [norm_inv, Real.inv_rpow (norm_nonneg (w j)), Real.rpow_neg (norm_nonneg (w j)), inv_inv]
  congr 1
  · rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [Function.comp_apply]
    rw [hwt j, hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
  · rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [Function.comp_apply]
    exact hwt j

/-- **Classical Dual Smale Implication**:
    For EVERY `n ≥ 2`, `p > 0`, `k : ℝ`, and nonzero `w`, `1 ≤ Φ^{(k)}_{n,p}(w)` implies
    `∃ j, 1 ≤ ‖n * Q_j(w)‖`. -/
theorem exists_ge_one_of_phiWeighted_ge_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (k : ℝ)
    (w : Fin (n - 1) → ℂ) (hw : ∀ j, w j ≠ 0) (hge : 1 ≤ phiWeighted n p k w) :
    ∃ j : Fin (n - 1), 1 ≤ ‖(n : ℂ) * dualSmaleQuotient n w j‖ := by
  by_contra hlt
  push Not at hlt
  have hwt_pos : ∀ j : Fin (n - 1), 0 < ‖w j‖ ^ (2 * k) :=
    fun j => Real.rpow_pos_of_pos (norm_pos_iff.mpr (hw j)) (2 * k)
  have hden_pos : 0 < ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) :=
    Finset.sum_pos (fun j _ => hwt_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstrict : ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p <
      ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * k) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    intro j _
    have hq_lt : ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p < 1 := by
      calc ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ p < (1 : ℝ) ^ p :=
            Real.rpow_lt_rpow (norm_nonneg _) (hlt j) hp
        _ = 1 := Real.one_rpow p
    have := mul_lt_mul_of_pos_left hq_lt (hwt_pos j)
    linarith
  have hphi_lt : phiWeighted n p k w < 1 := by
    unfold phiWeighted
    exact (div_lt_one hden_pos).mpr hstrict
  linarith

/-- **Literal `P : ℂ[X]` Classical Dual Smale Implication**:
    For EVERY normalized degree-`n` polynomial `P`, `1 ≤ polyPhiWeighted n p k P` (`p > 0`)
    immediately implies Classical Dual Smale `∃ ζ, P'(ζ) = 0 ∧ 1 ≤ ‖n * P(ζ) / ζ‖`. -/
theorem classical_dual_smale_of_polyPhiWeighted_ge_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (k : ℝ) (P : ℂ[X]) (hdeg : P.natDegree = n) (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) (hge : 1 ≤ polyPhiWeighted n p k P) :
    ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 ≤ ‖(n : ℂ) * (P.eval ζ / ζ)‖ := by
  rcases exists_invCrits_representation hn P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiWeighted_eq_phiWeighted p k P w hw hP hroots] at hge
  rcases exists_ge_one_of_phiWeighted_ge_one hn hp k w hw hge with ⟨j, hj⟩
  refine ⟨(w j)⁻¹, ?_, ?_⟩
  · rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
  · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]; exact hj

/-- **All-`(n, k)` Cauchy-Schwarz Bridge `Ψ_{n,k}(w) ≤ Φ_{n,4}(w)`**. -/
theorem psiWeighted_le_phiL4 {n : ℕ} (hn : 2 ≤ n) (k : ℝ)
    (w : Fin (n - 1) → ℂ) (hw : ∀ j, w j ≠ 0) :
    psiWeighted n k w ≤ phiL4 n w := by
  unfold psiWeighted phiL4
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hden_pos : 0 < ∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (norm_pos_iff.mpr (hw j)) (4 * k))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [div_le_iff₀ (mul_pos hN1_pos hden_pos)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n - 1)))
    (fun j => ‖w j‖ ^ (2 * k))
    (fun j => ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℕ))
  have hsq_w : ∑ j : Fin (n - 1), (‖w j‖ ^ (2 * k)) ^ 2 = ∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k) := by
    apply Finset.sum_congr rfl; intro j _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg (w j))]
    congr 1; ring
  have hsq_q : ∑ j : Fin (n - 1), (‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℕ)) ^ 2 =
      ∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (4 : ℕ) := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsq_w, hsq_q] at hcs
  have hN1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN1_pos
  have hrhs : (1 / ((n - 1 : ℕ) : ℝ)) * (∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (4 : ℕ)) *
      (((n - 1 : ℕ) : ℝ) * ∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k)) =
      (∑ j : Fin (n - 1), ‖w j‖ ^ (4 * k)) *
      (∑ j : Fin (n - 1), ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (4 : ℕ)) := by
    field_simp [hN1_ne]
  rw [hrhs]
  exact hcs

/-! ### Part 2: Master All-`(n, p, k)` Weighted Phase-Transition Theorem -/

private lemma tendsto_finset_sum_w {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Exact 2nd-order perturbation of `‖1 + ε * z‖^(2k)`:
    `(‖1 + ε * z‖^(2k) - 1 - 2k*(Re z)*ε) / ε^2 → k*((2k - 1)*(Re z)^2 + (Im z)^2)`. -/
lemma norm_one_add_rpow_second_order (k : ℝ) (z : ℂ) :
    Tendsto
      (fun ε : ℝ => (‖(1 : ℂ) + (ε : ℂ) * z‖ ^ (2 * k) - 1 - 2 * k * z.re * ε) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (k * ((2 * k - 1) * z.re ^ 2 + z.im ^ 2))) := by
  have hlim := rpow_perturbed_second_order_tendsto k (2 * z.re) (z.re ^ 2 + z.im ^ 2)
    (fun _ => (0 : ℝ)) continuousAt_const
  have hval : k * (z.re ^ 2 + z.im ^ 2) + k * (k - 1) / 2 * (2 * z.re) ^ 2 =
      k * ((2 * k - 1) * z.re ^ 2 + z.im ^ 2) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hns : ‖(1 : ℂ) + (ε : ℂ) * z‖ ^ 2 = 1 + 2 * z.re * ε + (z.re ^ 2 + z.im ^ 2) * ε ^ 2 + ε ^ 3 * 0 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hrpow : ‖(1 : ℂ) + (ε : ℂ) * z‖ ^ (2 * k) =
      (1 + 2 * z.re * ε + (z.re ^ 2 + z.im ^ 2) * ε ^ 2 + ε ^ 3 * 0) ^ k := by
    rw [← hns, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_cast
  rw [hrpow]
  congr 1; ring

/-- Exact 1st-order limit `(‖1 + ε * z‖^(2k) - 1) / ε → 2 * k * z.re`. -/
lemma norm_one_add_rpow_first_order (k : ℝ) (z : ℂ) :
    Tendsto
      (fun ε : ℝ => (‖(1 : ℂ) + (ε : ℂ) * z‖ ^ (2 * k) - 1) / ε)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (2 * k * z.re)) := by
  have h2 := norm_one_add_rpow_second_order k z
  have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hmul := (h2.mul hid).add_const (2 * k * z.re)
  rw [mul_zero, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  field_simp [hε0]
  ring

/-- Exact 2nd-order limit of `‖n * Q_j(1 + ε δ)‖^p` (reusing `n_mul_quotient_perturbation_exact`). -/
lemma norm_quotient_rpow_second_order {n : ℕ} (hn : 3 ≤ n) (p : ℝ)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), δ k = 0) (j : Fin (n - 1)) :
    Tendsto
      (fun ε : ℝ => (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ p -
        1 - p * (δ j).re * ε) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
        p * ((∑ i : Fin (n - 1), (δ i).re ^ 2) - (∑ i : Fin (n - 1), (δ i).im ^ 2)) /
          (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) := by
  set S2 : ℂ := ∑ i : Fin (n - 1), (δ i) ^ 2
  set Sx : ℝ := ∑ i : Fin (n - 1), (δ i).re ^ 2
  set Sy : ℝ := ∑ i : Fin (n - 1), (δ i).im ^ 2
  have hS2_re : S2.re = Sx - Sy := by
    dsimp [S2, Sx, Sy]
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp [pow_two, Complex.mul_re]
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
    dsimp only [H]; fun_prop
  have hlim := rpow_perturbed_second_order_tendsto (p / 2) a b H hH_cont
  have hlim_eq : (p / 2) * b + (p / 2) * (p / 2 - 1) / 2 * a ^ 2 =
      (p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
        p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
    dsimp [a, b]; rw [hB_re]; ring
  rw [hlim_eq] at hlim
  have hd_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, (1 : ℂ) + (ε : ℂ) * δ j ≠ 0 := by
    have hc : ContinuousAt (fun ε : ℝ => (1 : ℂ) + (ε : ℂ) * δ j) 0 := by fun_prop
    exact (hc.eventually_ne (by simp : (1 : ℂ) + ((0 : ℝ) : ℂ) * δ j ≠ 0)).filter_mono nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [hd_ev] with ε hε
  have hQ := hR_eq ε hε
  have hnorm_sq : ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ 2 =
      1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε := by
    rw [hQ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hBdef : 1 + (ε : ℂ) * δ j - ((ε : ℂ) ^ 2 * S2) / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) +
        (ε : ℂ) ^ 3 * R ε = 1 + (ε : ℂ) * δ j + (ε : ℂ) ^ 2 * B + (ε : ℂ) ^ 3 * R ε := by
      dsimp [B]; ring
    rw [hBdef]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_succ, pow_zero]
    dsimp only [a, b, H]; ring
  have hrpow : ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ p =
      (1 + a * ε + b * ε ^ 2 + ε ^ 3 * H ε) ^ (p / 2) := by
    rw [← hnorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [hrpow]
  have hpa : p / 2 * a * ε = p * (δ j).re * ε := by dsimp [a]; ring
  rw [hpa]

/-- **MASTER ALL-`(n, p, k)` WEIGHTED PHASE-TRANSITION THEOREM**:
    For EVERY degree `n ≥ 3`, EVERY `p, k : ℝ`, and EVERY centered perturbation
    `δ : Fin (n - 1) → ℂ` (`∑ i, δ i = 0`):
      `lim_{ε → 0, ε ≠ 0} (Φ^{(k)}_{n,p}(1 + ε * δ) - 1) / ε^2`
      `= (p / (2 * (n - 1))) * ((((p + 4*k - 1)*(n - 2) - 2) / (n - 2)) * ∑ (Re δ_i)^2`
                              `+ (n / (n - 2)) * ∑ (Im δ_i)^2)`. -/
theorem master_all_n_p_k_weighted_phase_transition {n : ℕ} (hn : 3 ≤ n) (p k : ℝ)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ i : Fin (n - 1), δ i = 0) :
    Tendsto
      (fun ε : ℝ => (phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) - 1) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((p / (2 * ((n - 1 : ℕ) : ℝ))) *
        ((((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) *
          (∑ i : Fin (n - 1), (δ i).re ^ 2) +
         ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).im ^ 2)))) := by
  set Sx : ℝ := ∑ i : Fin (n - 1), (δ i).re ^ 2
  set Sy : ℝ := ∑ i : Fin (n - 1), (δ i).im ^ 2
  have hsum_re : ∑ i : Fin (n - 1), (δ i).re = 0 := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have hN1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  -- Denominator limit: ∑_j ‖1 + ε δ_j‖^(2k) → n - 1
  have hden_lim : Tendsto (fun ε : ℝ => ∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((n - 1 : ℕ) : ℝ)) := by
    have ht : ∀ j : Fin (n - 1),
        Tendsto (fun ε : ℝ => ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      intro j
      have h1 : ContinuousAt (fun ε : ℝ => ‖(1 : ℂ) + (ε : ℂ) * δ j‖) 0 := by fun_prop
      have h2 : ContinuousAt (fun ε : ℝ => ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k)) 0 :=
        h1.rpow_const (Or.inl (by simp))
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
    have hsum_t := tendsto_finset_sum_w Finset.univ (fun j _ => ht j)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum_t
  -- Per-term numerator limit:
  -- (‖1 + ε δ_j‖^(2k) * (‖n Q_j‖^p - 1) - p * x_j * ε) / ε^2
  --   = (‖1 + ε δ_j‖^(2k) - 1)/ε * (‖n Q_j‖^p - 1)/ε + (‖n Q_j‖^p - 1 - p * x_j * ε)/ε^2
  have hterm : ∀ j : Fin (n - 1),
      Tendsto
        (fun ε : ℝ =>
          (‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k) *
            (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ p - 1) -
            p * (δ j).re * ε) / ε ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (2 * k * p * (δ j).re ^ 2 +
          (p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
          p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) := by
    intro j
    have hq2 := norm_quotient_rpow_second_order hn p δ hsum j
    have hw1 := norm_one_add_rpow_first_order k (δ j)
    have hq1 : Tendsto
        (fun ε : ℝ => (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ p - 1) / ε)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (p * (δ j).re)) := by
      have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      have hm := (hq2.mul hid).add_const (p * (δ j).re)
      rw [mul_zero, zero_add] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      field_simp [hε0]; ring
    have hcomb := (hw1.mul hq1).add hq2
    have hval : 2 * k * (δ j).re * (p * (δ j).re) +
        ((p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
          p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) =
        2 * k * p * (δ j).re ^ 2 + (p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
          p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    field_simp [hε0]; ring
  have hnum_lim := tendsto_finset_sum_w Finset.univ (fun j _ => hterm j)
  have hquot := hnum_lim.div hden_lim hN1_ne
  -- Simplify the limit expression
  have hlim_eq : (∑ j : Fin (n - 1),
        (2 * k * p * (δ j).re ^ 2 + (p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
          p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) / ((n - 1 : ℕ) : ℝ) =
      (p / (2 * ((n - 1 : ℕ) : ℝ))) *
        ((((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * Sx +
         ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * Sy) := by
    have hrearr : ∑ j : Fin (n - 1),
        (2 * k * p * (δ j).re ^ 2 + (p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
          p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) =
        (2 * k * p + p * (p - 1) / 2) * Sx + (p / 2) * Sy - p * (Sx - Sy) / ((n - 2 : ℕ) : ℝ) := by
      have hexp : ∑ j : Fin (n - 1),
          (2 * k * p * (δ j).re ^ 2 + (p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
            p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) =
          ∑ j : Fin (n - 1),
            ((2 * k * p + p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 -
              p * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN1_ne, hN2_ne]; ring
    rw [hrearr, hncast]
    field_simp [hN1_ne, hN2_ne]; ring
  rw [hlim_eq] at hquot
  have hden_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      (∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k)) ≠ 0 := by
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    exact (hden_lim.eventually (lt_mem_nhds hpos)).mono (fun _ h => ne_of_gt h)
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_ev] with ε hε hden0
  have hε0 : ε ≠ 0 := hε
  unfold phiWeighted
  have hlin : ∑ j : Fin (n - 1), p * (δ j).re * ε = 0 := by
    have : ∑ j : Fin (n - 1), p * (δ j).re * ε = p * ε * ∑ j : Fin (n - 1), (δ j).re := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this, hsum_re, mul_zero]
  have hnum_eq : ∑ j : Fin (n - 1),
      (‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k) *
        (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ p - 1) -
        p * (δ j).re * ε) =
      (∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k) *
        ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ p) -
      (∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k)) := by
    rw [Finset.sum_sub_distrib, hlin, sub_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  dsimp only [Pi.div_apply]
  rw [← Finset.sum_div, hnum_eq]
  field_simp [hε0, hden0]

/-- **Supercritical Weighted Strict Local Minimum** (all `n ≥ 3`, `p > 0`, `p + 4k > n / (n - 2)`). -/
theorem weighted_phase_transition_supercritical {n : ℕ} (hn : 3 ≤ n) {p k : ℝ}
    (hp : 0 < p) (hpk : (n : ℝ) / ((n - 2 : ℕ) : ℝ) < p + 4 * k)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ i : Fin (n - 1), δ i = 0) (hne : ∃ i, δ i ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) := by
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  have hcx_pos : 0 < ((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ) := by
    rw [div_pos_iff_of_pos_right hN2_pos]
    have h1 : (n : ℝ) < (p + 4 * k) * ((n - 2 : ℕ) : ℝ) := (div_lt_iff₀ hN2_pos).mp hpk
    linarith
  have hcy_pos : 0 < (n : ℝ) / ((n - 2 : ℕ) : ℝ) := div_pos hn_pos hN2_pos
  have hS_pos : 0 < (∑ i : Fin (n - 1), (δ i).re ^ 2) + (∑ i : Fin (n - 1), (δ i).im ^ 2) := by
    rcases hne with ⟨i₀, hi₀⟩
    have hns : 0 < (δ i₀).re ^ 2 + (δ i₀).im ^ 2 := by
      simpa [Complex.normSq_apply, pow_two] using Complex.normSq_pos.mpr hi₀
    have h1 := Finset.single_le_sum (f := fun i => (δ i).re ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    have h2 := Finset.single_le_sum (f := fun i => (δ i).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  set Q : ℝ := (p / (2 * ((n - 1 : ℕ) : ℝ))) *
    ((((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).re ^ 2) +
     ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).im ^ 2))
  have hQ_pos : 0 < Q := by
    apply mul_pos (by positivity)
    have hSx : 0 ≤ ∑ i : Fin (n - 1), (δ i).re ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSy : 0 ≤ ∑ i : Fin (n - 1), (δ i).im ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hSx0 : 0 < ∑ i : Fin (n - 1), (δ i).re ^ 2
    · exact add_pos_of_pos_of_nonneg (mul_pos hcx_pos hSx0) (mul_nonneg (le_of_lt hcy_pos) hSy)
    · have hSy0 : 0 < ∑ i : Fin (n - 1), (δ i).im ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hcx_pos) hSx) (mul_pos hcy_pos hSy0)
  have htend := master_all_n_p_k_weighted_phase_transition hn p k δ hsum
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      0 < (phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) - 1) / ε ^ 2 :=
    htend.eventually (lt_mem_nhds hQ_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε₀, hε₀, hprop⟩
  refine ⟨ε₀, hε₀, fun ε hε0 hlt => ?_⟩
  have hpos := hprop (by simpa [Real.dist_eq] using hlt) hε0
  have hsub : 0 < phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) - 1 :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hε0)).mp hpos
  linarith

/-- **Subcritical Weighted Refutation on Literal Polynomials `P : ℂ[X]`**:
    Whenever `0 < p` and `p + 4k < n / (n - 2)`, there exists a normalized degree-`n` polynomial
    `P : ℂ[X]` with `polyPhiWeighted n p k P < 1`. -/
theorem weighted_phase_transition_subcritical_refutation {n : ℕ} (hn : 3 ≤ n) {p k : ℝ}
    (hp : 0 < p) (hpk : p + 4 * k < (n : ℝ) / ((n - 2 : ℕ) : ℝ)) :
    ∃ P : ℂ[X], P.natDegree = n ∧ P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      polyPhiWeighted n p k P < 1 := by
  let δ : Fin (n - 1) → ℂ := fun i =>
    if i.val = 0 then (1 : ℂ) else if i.val = 1 then (-1 : ℂ) else 0
  have hsum : ∑ i : Fin (n - 1), δ i = 0 := by
    have h0mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ _
    have h1mem : (⟨1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)) := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1))).erase (⟨1, by omega⟩ : Fin (n - 1)), δ i = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_erase] at hi
      have hi1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      simp [δ, hi0, hi1]
    rw [hrest]; simp [δ]
  have hSx : ∑ i : Fin (n - 1), (δ i).re ^ 2 = 2 := by
    have h0mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ _
    have h1mem : (⟨1, by omega⟩ : Fin (n - 1)) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)) := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1))).erase (⟨1, by omega⟩ : Fin (n - 1)), (δ i).re ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_erase] at hi
      have hi1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      simp [δ, hi0, hi1]
    rw [hrest]; simp [δ]; norm_num
  have hSy : ∑ i : Fin (n - 1), (δ i).im ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro i _
    dsimp [δ]; split_ifs <;> simp
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  have hcx_neg : ((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ) < 0 := by
    apply div_neg_of_neg_of_pos _ hN2_pos
    have h1 : (p + 4 * k) * ((n - 2 : ℕ) : ℝ) < (n : ℝ) := (lt_div_iff₀ hN2_pos).mp hpk
    linarith
  have hQ_neg : (p / (2 * ((n - 1 : ℕ) : ℝ))) *
      ((((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).re ^ 2) +
       ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).im ^ 2)) < 0 := by
    rw [hSx, hSy, mul_zero, add_zero]
    have hfac : 0 < p / (2 * ((n - 1 : ℕ) : ℝ)) := by positivity
    nlinarith
  have htend := master_all_n_p_k_weighted_phase_transition hn p k δ hsum
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      (phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) - 1) / ε ^ 2 < 0 :=
    htend.eventually (gt_mem_nhds hQ_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε₀, hε₀, hprop⟩
  set ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt_ε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have hneg := hprop (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_ε₀) (ne_of_gt hε_pos)
  have hlt1 : phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) < 1 := by
    have hsub : phiWeighted n p k (fun i => 1 + (ε : ℂ) * δ i) - 1 < 0 := by
      have := (div_lt_iff₀ (sq_pos_of_ne_zero (ne_of_gt hε_pos))).mp hneg
      linarith
    linarith
  set w : Fin (n - 1) → ℂ := fun i => 1 + (ε : ℂ) * δ i
  have hw_ne : ∀ i : Fin (n - 1), w i ≠ 0 := by
    intro i; dsimp [w, δ]; split_ifs
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · simp
  refine ⟨polyFromInvCrits n w, ?_, polyFromInvCrits_eval_zero n w, ?_, ?_⟩
  · have hle : (polyFromInvCrits n w).natDegree ≤ n := by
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
        have he_top : elemSym (n - 1) w (n - 1) = ∏ i : Fin (n - 1), w i := by
          clear hle hlt1 hneg hprop htend hQ_neg hSx hSy hsum
          suffices ∀ (m : ℕ) (v : Fin m → ℂ), elemSym m v m = ∏ i : Fin m, v i from this (n - 1) w
          intro m; induction m with
          | zero => intro v; simp [elemSym]
          | succ m ihm =>
            intro v; simp only [elemSym, Fin.prod_univ_castSucc]
            rw [elemSym_eq_zero_of_lt m _ (m + 1) (by omega), zero_add, ihm]; ring
        rw [he_top]
        refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))) ?_
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hw_ne i)
      · intro m hm hne
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hmn : m < n := Finset.mem_range.mp hm
        rw [ite_eq_right_iff]; intro h; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_n)
  · rw [derivative_polyFromInvCrits]
    have hev0 : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval 0 =
        ∑ m ∈ Finset.range n, (C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval 0 := by
      change (Polynomial.evalRingHom 0) _ = _; exact map_sum _ _ _
    rw [hev0]
    have hrng : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    rw [hrng, Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range (n - 1),
        (C ((-1 : ℂ) ^ (x + 1) * elemSym (n - 1) w (x + 1)) * X ^ (x + 1)).eval 0 = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [hrest, zero_add]; simp [elemSym_zero_right]
  · have hroots : (derivative (polyFromInvCrits n w)).roots = (List.ofFn (fun i => (w i)⁻¹) : Multiset ℂ) := by
      have hderiv_fac : derivative (polyFromInvCrits n w) =
          C (∏ i : Fin (n - 1), (-w i)) * ∏ i : Fin (n - 1), (X - C (w i)⁻¹) := by
        apply Polynomial.funext; intro z
        rw [derivative_polyFromInvCrits]
        have hL : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval z =
            ∏ i : Fin (n - 1), (1 - w i * z) := by
          have hrng : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
          rw [hrng, prod_one_sub_eq_sum_elemSym]
          change (Polynomial.evalRingHom z) _ = _
          rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
        rw [hL, eval_mul, eval_C]
        have hR : (∏ i : Fin (n - 1), (X - C (w i)⁻¹)).eval z = ∏ i : Fin (n - 1), (z - (w i)⁻¹) := by
          change (Polynomial.evalRingHom z) _ = _
          rw [map_prod]; apply Finset.prod_congr rfl; intro i _; simp
        rw [hR, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        have hwi := hw_ne i; field_simp [hwi]; ring
      rw [hderiv_fac]
      have hlc_ne : (∏ i : Fin (n - 1), (-w i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hw_ne i))
      rw [Polynomial.roots_C_mul _ hlc_ne]
      have hprod_ne : (∏ i : Fin (n - 1), (X - C (w i)⁻¹)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.roots_prod _ _ hprod_ne]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hfin : (Finset.univ : Finset (Fin (n - 1))).val = (List.finRange (n - 1) : Multiset (Fin (n - 1))) := rfl
      rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    rw [polyPhiWeighted_eq_phiWeighted p k _ w hw_ne rfl hroots]
    exact hlt1

/-- **Denominator-Clearing Exponent `k = n - 2`, `p = 2`**:
    Strictly locally minimal along every nonzero centered perturbation for **ALL** `n ≥ 3`! -/
theorem denom_clearing_L2_strict_local_min_all_n {n : ℕ} (hn : 3 ≤ n)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ i : Fin (n - 1), δ i = 0) (hne : ∃ i, δ i ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < phiWeighted n 2 ((n - 2 : ℕ) : ℝ) (fun i => 1 + (ε : ℂ) * δ i) := by
  apply weighted_phase_transition_supercritical hn (by norm_num) _ δ hsum hne
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  rw [div_lt_iff₀ hN2_pos]
  have hm : 1 ≤ n - 2 := by omega
  have hne2 : n = (n - 2) + 2 := by omega
  have hnat : n < (2 + 4 * (n - 2)) * (n - 2) := by nlinarith
  have hreal : (n : ℝ) < ((2 + 4 * (n - 2)) * (n - 2) : ℕ) := by exact_mod_cast hnat
  push_cast at hreal; linarith

/-! ### Part 3: Master All-`(n, k)` Cauchy-Schwarz `Ψ_{n,k}` Phase-Transition Theorem -/

/-- **MASTER ALL-`(n, k)` CAUCHY-SCHWARZ `Ψ_{n,k}` PHASE-TRANSITION THEOREM**:
    For EVERY `n ≥ 3`, EVERY `k : ℝ`, and EVERY centered perturbation `δ`:
      `lim_{ε → 0, ε ≠ 0} (Ψ_{n,k}(1 + ε * δ) - 1) / ε^2`
      `= (2 / (n - 1)) * ((((3 - 2*(k - 1)^2)*(n - 2) - 2) / (n - 2)) * ∑ (Re δ_i)^2`
                        `+ (n / (n - 2)) * ∑ (Im δ_i)^2)`.
    The radial curvature `3 - 2(k - 1)^2 - 2/(n - 2)` is UNIQUELY maximized at `k = 1`
    for EVERY degree `n ≥ 3`, where it matches the exact 2nd-order Hessian of `Φ_{n,4}`! -/
theorem master_all_n_k_psi_phase_transition {n : ℕ} (hn : 3 ≤ n) (k : ℝ)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ i : Fin (n - 1), δ i = 0) :
    Tendsto
      (fun ε : ℝ => (psiWeighted n k (fun i => 1 + (ε : ℂ) * δ i) - 1) / ε ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((2 / ((n - 1 : ℕ) : ℝ)) *
        ((((3 - 2 * (k - 1) ^ 2) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) *
          (∑ i : Fin (n - 1), (δ i).re ^ 2) +
         ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).im ^ 2)))) := by
  set Sx : ℝ := ∑ i : Fin (n - 1), (δ i).re ^ 2
  set Sy : ℝ := ∑ i : Fin (n - 1), (δ i).im ^ 2
  have hsum_re : ∑ i : Fin (n - 1), (δ i).re = 0 := by
    have h := congrArg Complex.re hsum; simpa [Complex.re_sum] using h
  have hN1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  -- Let A(ε) = (1/(n-1)) ∑ ‖w_j‖^(2k) ‖n Q_j‖^2 and B(ε) = (1/(n-1)) ∑ ‖w_j‖^(4k).
  -- Then Ψ(ε) = A(ε)^2 / B(ε), and (Ψ(ε) - 1) / ε^2 = ((A(ε) - 1)/ε^2 * (A(ε) + 1) - (B(ε) - 1)/ε^2) / B(ε).
  set A : ℝ → ℝ := fun ε => (1 / ((n - 1 : ℕ) : ℝ)) *
    ∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k) *
      ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ (2 : ℕ)
  set B : ℝ → ℝ := fun ε => (1 / ((n - 1 : ℕ) : ℝ)) *
    ∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (4 * k)
  -- Step 1: (B(ε) - 1) / ε^2 → (1/(n-1)) * (2k*(4k - 1)*Sx + 2k*Sy)
  have hB2 : Tendsto (fun ε : ℝ => (B ε - 1) / ε ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((1 / ((n - 1 : ℕ) : ℝ)) * (2 * k * (4 * k - 1) * Sx + 2 * k * Sy))) := by
    have ht : ∀ j : Fin (n - 1),
        Tendsto (fun ε : ℝ => (‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (4 * k) - 1 - 4 * k * (δ j).re * ε) / ε ^ 2)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * k * ((4 * k - 1) * (δ j).re ^ 2 + (δ j).im ^ 2))) := by
      intro j
      have h := norm_one_add_rpow_second_order (2 * k) (δ j)
      have hval : 2 * k * ((2 * (2 * k) - 1) * (δ j).re ^ 2 + (δ j).im ^ 2) =
          2 * k * ((4 * k - 1) * (δ j).re ^ 2 + (δ j).im ^ 2) := by ring
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      have h4 : 2 * (2 * k) = 4 * k := by ring
      rw [h4]
    have hs := (tendsto_finset_sum_w Finset.univ (fun j _ => ht j)).const_mul (1 / ((n - 1 : ℕ) : ℝ))
    have hval : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1),
        (2 * k * ((4 * k - 1) * (δ j).re ^ 2 + (δ j).im ^ 2)) =
        (1 / ((n - 1 : ℕ) : ℝ)) * (2 * k * (4 * k - 1) * Sx + 2 * k * Sy) := by
      congr 1
      have : ∑ j : Fin (n - 1), (2 * k * ((4 * k - 1) * (δ j).re ^ 2 + (δ j).im ^ 2)) =
          ∑ j : Fin (n - 1), (2 * k * (4 * k - 1) * (δ j).re ^ 2 + 2 * k * (δ j).im ^ 2) := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hval] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    dsimp only [B]
    have hlin : ∑ j : Fin (n - 1), 4 * k * (δ j).re * ε = 0 := by
      have : ∑ j : Fin (n - 1), 4 * k * (δ j).re * ε = 4 * k * ε * ∑ j : Fin (n - 1), (δ j).re := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, hsum_re, mul_zero]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlin, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hN1_ne, hε0]
  -- Step 2: (A(ε) - 1) / ε^2 → (1/(n-1)) * ((2k^2 + 3k + 1 - 2/(n-2))*Sx + (k + 1 + 2/(n-2))*Sy)
  have hA2 : Tendsto (fun ε : ℝ => (A ε - 1) / ε ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((1 / ((n - 1 : ℕ) : ℝ)) *
        ((2 * k ^ 2 + 3 * k + 1) * Sx + (k + 1) * Sy - 2 * (Sx - Sy) / ((n - 2 : ℕ) : ℝ)))) := by
    have ht : ∀ j : Fin (n - 1),
        Tendsto
          (fun ε : ℝ =>
            (‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (2 * k) *
              ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ (2 : ℕ) -
              1 - 2 * (k + 1) * (δ j).re * ε) / ε ^ 2)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds ((2 * k ^ 2 + 3 * k + 1) * (δ j).re ^ 2 + (k + 1) * (δ j).im ^ 2 -
            2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)))) := by
      intro j
      have hw2 := norm_one_add_rpow_second_order k (δ j)
      have hw1 := norm_one_add_rpow_first_order k (δ j)
      have hq2 := norm_quotient_rpow_second_order hn 2 δ hsum j
      have hq1 : Tendsto
          (fun ε : ℝ => (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + (ε : ℂ) * δ i) j‖ ^ (2 : ℝ) - 1) / ε)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * (δ j).re)) := by
        have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
          continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
        have hm := (hq2.mul hid).add_const (2 * (δ j).re)
        rw [mul_zero, zero_add] at hm
        refine hm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : ε ≠ 0 := hε
        field_simp [hε0]; ring
      have hcomb := (hw2.add hq2).add (hw1.mul hq1)
      have hval : k * ((2 * k - 1) * (δ j).re ^ 2 + (δ j).im ^ 2) +
          (2 * (2 - 1) / 2 * (δ j).re ^ 2 + 2 / 2 * (δ j).im ^ 2 -
            2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) +
          2 * k * (δ j).re * (2 * (δ j).re) =
          (2 * k ^ 2 + 3 * k + 1) * (δ j).re ^ 2 + (k + 1) * (δ j).im ^ 2 -
            2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by ring
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε
      rw [Real.rpow_two]
      field_simp [hε0]; ring
    have hs := (tendsto_finset_sum_w Finset.univ (fun j _ => ht j)).const_mul (1 / ((n - 1 : ℕ) : ℝ))
    have hval : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1),
        ((2 * k ^ 2 + 3 * k + 1) * (δ j).re ^ 2 + (k + 1) * (δ j).im ^ 2 -
          2 * (Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) =
        (1 / ((n - 1 : ℕ) : ℝ)) *
          ((2 * k ^ 2 + 3 * k + 1) * Sx + (k + 1) * Sy - 2 * (Sx - Sy) / ((n - 2 : ℕ) : ℝ)) := by
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN1_ne, hN2_ne]; ring
    rw [hval] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    dsimp only [A]
    have hlin : ∑ j : Fin (n - 1), 2 * (k + 1) * (δ j).re * ε = 0 := by
      have : ∑ j : Fin (n - 1), 2 * (k + 1) * (δ j).re * ε =
          2 * (k + 1) * ε * ∑ j : Fin (n - 1), (δ j).re := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, hsum_re, mul_zero]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlin, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hN1_ne, hε0]
  -- Step 3: A(ε) → 1 and B(ε) → 1
  have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hc : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hA1 : Tendsto A (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hm := (hA2.mul hsq0).add_const 1
    rw [mul_zero, zero_add] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    field_simp [hε0]; ring
  have hB1 : Tendsto B (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hm := (hB2.mul hsq0).add_const 1
    rw [mul_zero, zero_add] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    field_simp [hε0]; ring
  -- Step 4: Combine ((A(ε)-1)/ε^2 * (A(ε) + 1) - (B(ε) - 1)/ε^2) / B(ε)
  have hcomb := ((hA2.mul (hA1.add_const 1)).sub hB2).div hB1 one_ne_zero
  have hlim_eq : ((1 / ((n - 1 : ℕ) : ℝ)) *
        ((2 * k ^ 2 + 3 * k + 1) * Sx + (k + 1) * Sy - 2 * (Sx - Sy) / ((n - 2 : ℕ) : ℝ)) * (1 + 1) -
      (1 / ((n - 1 : ℕ) : ℝ)) * (2 * k * (4 * k - 1) * Sx + 2 * k * Sy)) / 1 =
      (2 / ((n - 1 : ℕ) : ℝ)) *
        ((((3 - 2 * (k - 1) ^ 2) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) * Sx +
         ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * Sy) := by
    rw [hncast]; field_simp [hN1_ne, hN2_ne]; ring
  rw [hlim_eq] at hcomb
  have hB_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, B ε ≠ 0 :=
    (hB1.eventually (lt_mem_nhds one_pos)).mono (fun _ h => ne_of_gt h)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hB_ev] with ε hε hB0
  have hε0 : ε ≠ 0 := hε
  have hpsi : psiWeighted n k (fun i => 1 + (ε : ℂ) * δ i) = A ε ^ 2 / B ε := by
    unfold psiWeighted; dsimp only [A, B]
    have hden_ne : ∑ j : Fin (n - 1), ‖(1 : ℂ) + (ε : ℂ) * δ j‖ ^ (4 * k) ≠ 0 := by
      intro h0; apply hB0; dsimp only [B]; rw [h0, mul_zero]
    field_simp [hN1_ne, hden_ne]
  rw [hpsi]
  dsimp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp [hε0, hB0]; ring

/-- **Corollary (`Ψ_{n,1}` is Strictly Locally Minimal and Second-Order Tight to `Φ_{n,4}` for ALL `n ≥ 3`)**. -/
theorem psi_k_one_strict_local_min_all_n {n : ℕ} (hn : 3 ≤ n)
    (δ : Fin (n - 1) → ℂ) (hsum : ∑ i : Fin (n - 1), δ i = 0) (hne : ∃ i, δ i ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      1 < psiWeighted n 1 (fun i => 1 + (ε : ℂ) * δ i) := by
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN2_ge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hcx_pos : 0 < ((3 - 2 * ((1 : ℝ) - 1) ^ 2) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ) := by
    rw [div_pos_iff_of_pos_right hN2_pos]; linarith
  have hcy_pos : 0 < (n : ℝ) / ((n - 2 : ℕ) : ℝ) := div_pos hn_pos hN2_pos
  have hS_pos : 0 < (∑ i : Fin (n - 1), (δ i).re ^ 2) + (∑ i : Fin (n - 1), (δ i).im ^ 2) := by
    rcases hne with ⟨i₀, hi₀⟩
    have hns : 0 < (δ i₀).re ^ 2 + (δ i₀).im ^ 2 := by
      simpa [Complex.normSq_apply, pow_two] using Complex.normSq_pos.mpr hi₀
    have h1 := Finset.single_le_sum (f := fun i => (δ i).re ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    have h2 := Finset.single_le_sum (f := fun i => (δ i).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  have hQ_pos : 0 < (2 / ((n - 1 : ℕ) : ℝ)) *
      ((((3 - 2 * ((1 : ℝ) - 1) ^ 2) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ)) *
        (∑ i : Fin (n - 1), (δ i).re ^ 2) +
       ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (∑ i : Fin (n - 1), (δ i).im ^ 2)) := by
    apply mul_pos (by positivity)
    have hSx : 0 ≤ ∑ i : Fin (n - 1), (δ i).re ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSy : 0 ≤ ∑ i : Fin (n - 1), (δ i).im ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hSx0 : 0 < ∑ i : Fin (n - 1), (δ i).re ^ 2
    · exact add_pos_of_pos_of_nonneg (mul_pos hcx_pos hSx0) (mul_nonneg (le_of_lt hcy_pos) hSy)
    · have hSy0 : 0 < ∑ i : Fin (n - 1), (δ i).im ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hcx_pos) hSx) (mul_pos hcy_pos hSy0)
  have htend := master_all_n_k_psi_phase_transition hn 1 δ hsum
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      0 < (psiWeighted n 1 (fun i => 1 + (ε : ℂ) * δ i) - 1) / ε ^ 2 :=
    htend.eventually (lt_mem_nhds hQ_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε₀, hε₀, hprop⟩
  refine ⟨ε₀, hε₀, fun ε hε0 hlt => ?_⟩
  have hpos := hprop (by simpa [Real.dist_eq] using hlt) hε0
  have hsub : 0 < psiWeighted n 1 (fun i => 1 + (ε : ℂ) * δ i) - 1 :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hε0)).mp hpos
  linarith

/-! ### Part 4: Exact All-`n` Denominator-Clearing Pure Polynomial Identity -/

/-- Pure homogeneous degree-`(n - 2)` polynomial clearing all denominators in `w_j^(n-2) * (n * Q_j(w))`:
      `denomClearedQuotient n w j = ∑_{m=0}^{n-2} ((-1)^m * n / (m + 1)) * e_m(w) * w_j^(n - 2 - m)`
                                   `+ (-1)^(n - 1) * ∏_{i ≠ j} w_i`. -/
noncomputable def denomClearedQuotient (n : ℕ) (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) : ℂ :=
  (∑ m ∈ Finset.range (n - 1),
    ((-1 : ℂ) ^ m * (n : ℂ) / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m * w j ^ (n - 2 - m)) +
  (-1 : ℂ) ^ (n - 1) * (∏ i ∈ Finset.univ.erase j, w i)

private lemma elemSym_top_eq_prod : ∀ (m : ℕ) (v : Fin m → ℂ), elemSym m v m = ∏ i : Fin m, v i := by
  intro m; induction m with
  | zero => intro v; simp [elemSym]
  | succ m ih =>
    intro v
    simp only [elemSym, Fin.prod_univ_castSucc]
    rw [elemSym_eq_zero_of_lt m _ (m + 1) (by omega), zero_add, ih]; ring

/-- **EXACT ALL-`n` DENOMINATOR-CLEARING POLYNOMIAL THEOREM**:
    For EVERY `n ≥ 2` and EVERY `w : Fin (n - 1) → ℂ` with `w j ≠ 0`,
      `w j ^ (n - 2) * ((n : ℂ) * dualSmaleQuotient n w j) = denomClearedQuotient n w j`.
    Consequently, `∑_j ‖w_j‖^(2*(n-2)) * ‖n * Q_j(w)‖^2 - ∑_j ‖w_j‖^(2*(n-2))`
    equals the PURE bihomogeneous degree-`(n - 2, n - 2)` polynomial
      `∑_j ‖denomClearedQuotient n w j‖^2 - ∑_j ‖w_j‖^(2*(n - 2))`. -/
theorem denomClearedQuotient_eq {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    w j ^ (n - 2) * ((n : ℂ) * dualSmaleQuotient n w j) = denomClearedQuotient n w j := by
  unfold dualSmaleQuotient denomClearedQuotient
  have hrng : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  rw [hrng, Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsc : ∀ m, elemSym (n - 1) (fun i => w i / w j) m = elemSym (n - 1) w m * (w j)⁻¹ ^ m := by
    intro m
    have : (fun i => w i / w j) = (fun i => w i * (w j)⁻¹) := by ext i; rw [div_eq_mul_inv]
    rw [this, elemSym_mul_scale]
  congr 1
  · apply Finset.sum_congr rfl; intro m hm
    have hmn : m ≤ n - 2 := by have := Finset.mem_range.mp hm; omega
    rw [hsc m]
    have hpow : w j ^ (n - 2) * (w j)⁻¹ ^ m = w j ^ (n - 2 - m) := by
      have hsplit : n - 2 = (n - 2 - m) + m := by omega
      conv_lhs => rw [hsplit, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hwj, one_pow, mul_one]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    calc w j ^ (n - 2) * ((n : ℂ) * ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ) * (elemSym (n - 1) w m * (w j)⁻¹ ^ m)))
        = ((-1 : ℂ) ^ m * (n : ℂ) / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m *
            (w j ^ (n - 2) * (w j)⁻¹ ^ m) := by field_simp [hm1]
      _ = ((-1 : ℂ) ^ m * (n : ℂ) / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m * w j ^ (n - 2 - m) := by rw [hpow]
  · rw [hsc (n - 1), elemSym_top_eq_prod]
    have hprod : ∏ i : Fin (n - 1), w i = w j * ∏ i ∈ Finset.univ.erase j, w i :=
      (Finset.mul_prod_erase Finset.univ w (Finset.mem_univ j)).symm
    rw [hprod]
    have hn_eq : ((n - 1 + 1 : ℕ) : ℂ) = (n : ℂ) := by congr 1; omega
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : w j ^ (n - 2) * w j * (w j)⁻¹ ^ (n - 1) = 1 := by
      rw [← pow_succ, show (n - 2) + 1 = n - 1 by omega, ← mul_pow, mul_inv_cancel₀ hwj, one_pow]
    rw [hn_eq]
    calc w j ^ (n - 2) * ((n : ℂ) * ((-1 : ℂ) ^ (n - 1) / (n : ℂ) * (w j * (∏ i ∈ Finset.univ.erase j, w i) * (w j)⁻¹ ^ (n - 1))))
        = (-1 : ℂ) ^ (n - 1) * (∏ i ∈ Finset.univ.erase j, w i) * (w j ^ (n - 2) * w j * (w j)⁻¹ ^ (n - 1)) := by
            field_simp [hn_ne]
      _ = (-1 : ℂ) ^ (n - 1) * (∏ i ∈ Finset.univ.erase j, w i) := by rw [hpow, mul_one]

/-- Pure-polynomial form of the denominator-clearing weighted `L^2` inequality `Φ^{(n-2)}_{n,2}(w) ≥ 1`. -/
theorem phiWeighted_denom_clearing_ge_one_iff {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiWeighted n 2 ((n - 2 : ℕ) : ℝ) w ↔
      ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * (n - 2)) ≤
        ∑ j : Fin (n - 1), ‖denomClearedQuotient n w j‖ ^ 2 := by
  unfold phiWeighted
  have hwt_eq : ∀ j : Fin (n - 1), ‖w j‖ ^ (2 * ((n - 2 : ℕ) : ℝ)) = ‖w j‖ ^ (2 * (n - 2)) := by
    intro j
    have : 2 * ((n - 2 : ℕ) : ℝ) = ((2 * (n - 2) : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hden_pos : 0 < ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * ((n - 2 : ℕ) : ℝ)) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (norm_pos_iff.mpr (hw j)) _)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [one_le_div hden_pos]
  have hL : ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * ((n - 2 : ℕ) : ℝ)) =
      ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * (n - 2)) :=
    Finset.sum_congr rfl (fun j _ => hwt_eq j)
  have hR : ∑ j : Fin (n - 1), ‖w j‖ ^ (2 * ((n - 2 : ℕ) : ℝ)) *
        ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ (2 : ℝ) =
      ∑ j : Fin (n - 1), ‖denomClearedQuotient n w j‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro j _
    rw [hwt_eq j, Real.rpow_two, ← denomClearedQuotient_eq hn w j (hw j)]
    calc ‖w j‖ ^ (2 * (n - 2)) * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ 2
        = (‖w j‖ ^ (n - 2)) ^ 2 * ‖(n : ℂ) * dualSmaleQuotient n w j‖ ^ 2 := by
            rw [← pow_mul, mul_comm (n - 2) 2]
      _ = (‖w j ^ (n - 2)‖ * ‖(n : ℂ) * dualSmaleQuotient n w j‖) ^ 2 := by
            rw [norm_pow, mul_pow]
      _ = ‖w j ^ (n - 2) * ((n : ℂ) * dualSmaleQuotient n w j)‖ ^ 2 := by
            rw [← norm_mul]
  rw [hL, hR]

/-! ### Part 5: Multivariate Open-Ball Strict Local Minimality for `Φ^{(k)}_{n,p}` -/

private lemma norm_elemSym_le_w :
    ∀ (m : ℕ) (v : Fin m → ℂ) {B : ℝ}, 0 ≤ B → (∀ i, ‖v i‖ ≤ B) →
      ∀ r : ℕ, ‖elemSym m v r‖ ≤ (Nat.choose m r : ℝ) * B ^ r := by
  intro m; induction m with
  | zero => intro v B _ _ r; cases r <;> simp [elemSym]
  | succ m ih =>
    intro v B hB hv r
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      simp only [elemSym]
      have h1 := ih (fun i => v i.castSucc) hB (fun i => hv i.castSucc) (r + 1)
      have h2 := ih (fun i => v i.castSucc) hB (fun i => hv i.castSucc) r
      calc ‖elemSym m (fun i => v i.castSucc) (r + 1) + v (Fin.last m) * elemSym m (fun i => v i.castSucc) r‖
          ≤ ‖elemSym m (fun i => v i.castSucc) (r + 1)‖ + ‖v (Fin.last m)‖ * ‖elemSym m (fun i => v i.castSucc) r‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ (Nat.choose m (r + 1) : ℝ) * B ^ (r + 1) + B * ((Nat.choose m r : ℝ) * B ^ r) := by
              have hm := mul_le_mul (hv (Fin.last m)) h2 (norm_nonneg _) hB; linarith
        _ = (Nat.choose (m + 1) (r + 1) : ℝ) * B ^ (r + 1) := by
              rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']; ring

private lemma uniform_cubic_bound_w {n : ℕ} (hn : 3 ≤ n) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ (δ : Fin (n - 1) → ℂ) (M : ℝ), 0 ≤ M → M ≤ 1 / 4 →
        (∑ i : Fin (n - 1), δ i = 0) → (∀ i, ‖δ i‖ ≤ M) →
        ∀ j : Fin (n - 1),
          ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j -
            (1 + δ j - (∑ i : Fin (n - 1), (δ i) ^ 2) /
              (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)))‖ ≤ C_R * M ^ 3 := by
  refine ⟨16 + 64 * ((n - 3 : ℕ) : ℝ), by positivity, ?_⟩
  intro δ M hM0 hM4 hsum hδ j
  set S2 : ℂ := ∑ i : Fin (n - 1), (δ i) ^ 2
  set d_diff : Fin (n - 1) → ℂ := fun i => δ i - δ j
  set N1 : ℂ := ((n - 1 : ℕ) : ℂ)
  set N2 : ℂ := ((n - 2 : ℕ) : ℂ)
  have hN1 : N1 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : N2 ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set d : ℂ := 1 + δ j
  have hd_ge : (1 / 2 : ℝ) ≤ ‖d‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-δ j)
    have hsub : (1 : ℂ) - (-δ j) = d := by dsimp [d]; ring
    rw [hsub, norm_one, norm_neg] at htri; linarith [hδ j]
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hrem_eq : (n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j -
      (1 + δ j - S2 / (N1 * N2)) =
      (-(δ j) ^ 3) / d ^ 2 +
      (S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2 +
      (1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
        ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
          (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3) := by
    have hratio : (fun i : Fin (n - 1) => (1 + δ i) / (1 + δ j)) = fun i => 1 + d_diff i * d⁻¹ := by
      ext i; have hd_ne' : (1 : ℂ) + δ j ≠ 0 := hd_ne; dsimp only [d_diff, d]; field_simp [hd_ne']; ring
    unfold dualSmaleQuotient
    rw [hratio, n_mul_quotient_one_add (by omega : 2 ≤ n)]
    have hscale : ∀ r, elemSym (n - 1) (fun i => d_diff i * d⁻¹) r = elemSym (n - 1) d_diff r * (d⁻¹) ^ r :=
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
      have hs1 : ∑ i : Fin (n - 1), d_diff i = -(N1 * δ j) := by
        simp only [d_diff, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, zero_sub, N1]
      have hs2 : ∑ i : Fin (n - 1), (d_diff i) ^ 2 = S2 + N1 * (δ j) ^ 2 := by
        have hexp : ∑ i : Fin (n - 1), (d_diff i) ^ 2 =
            (∑ i : Fin (n - 1), (δ i) ^ 2) - 2 * δ j * (∑ i : Fin (n - 1), δ i) +
            ∑ _i : Fin (n - 1), (δ j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; dsimp [d_diff]; ring
        rw [hexp, hsum, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hs1, hs2]
      have hcast : N1 = N2 + 1 := by
        have hnat : n - 1 = (n - 2) + 1 := by omega
        dsimp only [N1, N2]; rw [hnat, Nat.cast_add, Nat.cast_one]
      rw [hcast]; ring
    have hc2 : (Nat.choose (n - 1) 2 : ℂ) = N1 * N2 / 2 := by
      have hnat : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
        rw [Nat.choose_two_right, show n - 1 - 1 = n - 2 by omega]
        have heven : 2 ∣ (n - 1) * (n - 2) := by
          rcases Nat.even_or_odd (n - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact ⟨(n - 1) * m, by rw [hm]; ring⟩
          · exact ⟨(m + 1) * (n - 2), by rw [show n - 1 = 2 * (m + 1) by omega]; ring⟩
        exact Nat.mul_div_cancel' heven
      have hcast : (2 : ℂ) * (Nat.choose (n - 1) 2 : ℂ) = N1 * N2 := by dsimp [N1, N2]; exact_mod_cast hnat
      linear_combination hcast / 2
    have htail : (∑ x ∈ Finset.range (n - 3),
          (-1 : ℂ) ^ (x + 1 + 1 + 1) / (Nat.choose (n - 1) (x + 1 + 1 + 1) : ℂ) *
            (elemSym (n - 1) d_diff (x + 1 + 1 + 1) * (d⁻¹) ^ (x + 1 + 1 + 1))) =
        (1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
          ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
            (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [show s + 1 + 1 + 1 = s + 3 by omega, pow_add, one_div, one_div, ← inv_pow]; ring
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    have he2' : elemSym (n - 1) d_diff 2 = (N1 * N2 * (δ j) ^ 2 - S2) / 2 := by linear_combination he2 / 2
    have hN1_def : ((n - 1 : ℕ) : ℂ) = N1 := rfl
    rw [h11, he1, hc2, he2', htail, hN1_def]
    have hd_def : d = 1 + δ j := rfl
    field_simp [hd_ne, hN1, hN2]; rw [hd_def]; ring
  rw [hrem_eq]
  have hd_inv : ‖d‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hd_inv2 : (‖d‖ ^ 2)⁻¹ ≤ 4 := by rw [← inv_pow]; nlinarith [inv_nonneg.mpr (norm_nonneg d)]
  have hd_inv3 : (‖d‖ ^ 3)⁻¹ ≤ 8 := by
    rw [← inv_pow]; have h0 := inv_nonneg.mpr (norm_nonneg d); have : (‖d‖⁻¹) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hT1 : ‖(-(δ j) ^ 3) / d ^ 2‖ ≤ 4 * M ^ 3 := by
    rw [norm_div, norm_neg, norm_pow, norm_pow, div_eq_mul_inv]
    calc ‖δ j‖ ^ 3 * (‖d‖ ^ 2)⁻¹ ≤ M ^ 3 * 4 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hδ j) 3) hd_inv2 (by positivity) (by positivity)
      _ = 4 * M ^ 3 := by ring
  have hS2_norm : ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
    calc ‖S2‖ ≤ ∑ i : Fin (n - 1), ‖(δ i) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (n - 1), M ^ 2 := Finset.sum_le_sum (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ i) 2)
      _ = ((n - 1 : ℕ) : ℝ) * M ^ 2 := by simp
  have hB_norm : ‖S2 / (N1 * N2)‖ ≤ M ^ 2 := by
    rw [norm_div, norm_mul, show ‖N1‖ = ((n - 1 : ℕ) : ℝ) by dsimp [N1]; simp,
      show ‖N2‖ = ((n - 2 : ℕ) : ℝ) by dsimp [N2]; simp]
    have hN1p : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hN2g : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
    rw [div_le_iff₀ (by positivity)]
    calc ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := hS2_norm
      _ = M ^ 2 * (((n - 1 : ℕ) : ℝ) * 1) := by ring
      _ ≤ M ^ 2 * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2g (le_of_lt hN1p)) (by positivity)
  have hT2 : ‖(S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2‖ ≤ 12 * M ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
    have h2d : ‖(2 : ℂ) + δ j‖ ≤ 3 := by
      calc ‖(2 : ℂ) + δ j‖ ≤ ‖(2 : ℂ)‖ + ‖δ j‖ := norm_add_le _ _
        _ ≤ 2 + M := by rw [Complex.norm_ofNat]; linarith [hδ j]
        _ ≤ 3 := by linarith
    have hm1 := mul_le_mul (hδ j) h2d (norm_nonneg _) hM0
    have hm2 := mul_le_mul hB_norm hm1 (by positivity) (by positivity)
    calc ‖S2 / (N1 * N2)‖ * (‖δ j‖ * ‖(2 : ℂ) + δ j‖) * (‖d‖ ^ 2)⁻¹
        ≤ (M ^ 2 * (M * 3)) * 4 := mul_le_mul hm2 hd_inv2 (by positivity) (by positivity)
      _ = 12 * M ^ 3 := by ring
  have hdiff_le : ∀ i : Fin (n - 1), ‖d_diff i‖ ≤ 2 * M := fun i => by
    dsimp [d_diff]; calc ‖δ i - δ j‖ ≤ ‖δ i‖ + ‖δ j‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hδ i) (hδ j)
      _ = 2 * M := by ring
  have hT3 : ‖(1 / d ^ 3) * ∑ s ∈ Finset.range (n - 3),
        ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
          (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3)‖ ≤
      64 * ((n - 3 : ℕ) : ℝ) * M ^ 3 := by
    rw [norm_mul, norm_div, norm_one, norm_pow, one_div]
    have hsum_le : ‖∑ s ∈ Finset.range (n - 3),
          ((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
            (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3)‖ ≤ ((n - 3 : ℕ) : ℝ) * (8 * M ^ 3) := by
      calc ‖∑ s ∈ Finset.range (n - 3), _‖
          ≤ ∑ s ∈ Finset.range (n - 3), ‖((-1 : ℂ) ^ (s + 3) / (Nat.choose (n - 1) (s + 3) : ℂ)) *
                (1 / d) ^ s * elemSym (n - 1) d_diff (s + 3)‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range (n - 3), 8 * M ^ 3 := by
              apply Finset.sum_le_sum; intro s hs
              have hsn : s + 3 ≤ n - 1 := by have := Finset.mem_range.mp hs; omega
              have hc_pos : (0 : ℝ) < (Nat.choose (n - 1) (s + 3) : ℝ) := by exact_mod_cast Nat.choose_pos hsn
              rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
                Complex.norm_natCast, norm_pow, norm_div, norm_one, one_div, one_div]
              have he_le := norm_elemSym_le_w (n - 1) d_diff (by linarith) hdiff_le (s + 3)
              have hd_s := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg d)) hd_inv s
              have h4M : (4 * M) ^ s ≤ 1 := by
                calc (4 * M) ^ s ≤ (1 : ℝ) ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
                  _ = 1 := one_pow s
              have hprod := mul_le_mul hd_s he_le (norm_nonneg _) (by positivity)
              calc (Nat.choose (n - 1) (s + 3) : ℝ)⁻¹ * (‖d‖⁻¹) ^ s * ‖elemSym (n - 1) d_diff (s + 3)‖
                  = (Nat.choose (n - 1) (s + 3) : ℝ)⁻¹ * ((‖d‖⁻¹) ^ s * ‖elemSym (n - 1) d_diff (s + 3)‖) := by ring
                _ ≤ (Nat.choose (n - 1) (s + 3) : ℝ)⁻¹ * (2 ^ s * ((Nat.choose (n - 1) (s + 3) : ℝ) * (2 * M) ^ (s + 3))) :=
                      mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (le_of_lt hc_pos))
                _ = (4 * M) ^ s * (8 * M ^ 3) := by
                      have hc_ne := ne_of_gt hc_pos
                      have h4s : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
                      rw [pow_add, mul_pow, mul_pow, mul_pow, h4s]; field_simp [hc_ne]; ring
                _ ≤ 1 * (8 * M ^ 3) := mul_le_mul_of_nonneg_right h4M (by positivity)
                _ = 8 * M ^ 3 := one_mul _
        _ = ((n - 3 : ℕ) : ℝ) * (8 * M ^ 3) := by simp
    calc (‖d‖ ^ 3)⁻¹ * ‖∑ s ∈ Finset.range (n - 3), _‖
        ≤ 8 * (((n - 3 : ℕ) : ℝ) * (8 * M ^ 3)) := mul_le_mul hd_inv3 hsum_le (norm_nonneg _) (by norm_num)
      _ = 64 * ((n - 3 : ℕ) : ℝ) * M ^ 3 := by ring
  calc ‖(-(δ j) ^ 3) / d ^ 2 + (S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2 + _‖
      ≤ ‖(-(δ j) ^ 3) / d ^ 2 + (S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2‖ + _ := norm_add_le _ _
    _ ≤ (‖(-(δ j) ^ 3) / d ^ 2‖ + ‖(S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2‖) + _ := by
          linarith [norm_add_le ((-(δ j) ^ 3) / d ^ 2) ((S2 / (N1 * N2)) * (δ j * (2 + δ j)) / d ^ 2)]
    _ ≤ (4 * M ^ 3 + 12 * M ^ 3) + 64 * ((n - 3 : ℕ) : ℝ) * M ^ 3 := by linarith
    _ = (16 + 64 * ((n - 3 : ℕ) : ℝ)) * M ^ 3 := by ring

private lemma rpow_uniform_quad_bound (q : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, |u| < u₀ →
      |(1 + u) ^ q - 1 - q * u - (q * (q - 1) / 2) * u ^ 2| ≤ η * u ^ 2 := by
  have htend := Metric.tendsto_nhdsWithin_nhds.mp (rpow_one_add_second_order_tendsto q) η hη
  rcases htend with ⟨u₀, hu₀, hprop⟩
  refine ⟨u₀, hu₀, fun u hu => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hdist := hprop hu0 (by simpa [Real.dist_eq] using hu)
    rw [Real.dist_eq] at hdist
    have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
    have hdiv : ((1 + u) ^ q - 1 - q * u - q * (q - 1) / 2 * u ^ 2) / u ^ 2 =
        ((1 + u) ^ q - 1 - q * u) / u ^ 2 - q * (q - 1) / 2 := by field_simp [hu0]
    have h1 : |((1 + u) ^ q - 1 - q * u - q * (q - 1) / 2 * u ^ 2) / u ^ 2| ≤ η := by
      rw [hdiv]; exact le_of_lt hdist
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq] at h1
    exact h1

private lemma cs2_abs_le_w {a1 b1 c1 d1 A1 B1 : ℝ}
    (h1 : a1 ^ 2 + b1 ^ 2 ≤ A1 ^ 2) (h2 : c1 ^ 2 + d1 ^ 2 ≤ B1 ^ 2)
    (hA : 0 ≤ A1) (hB : 0 ≤ B1) : |a1 * c1 + b1 * d1| ≤ A1 * B1 := by
  have hcs : (a1 * c1 + b1 * d1) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (c1 ^ 2 + d1 ^ 2) := by
    nlinarith [sq_nonneg (a1 * d1 - b1 * c1)]
  exact abs_le_of_sq_le_sq (by calc (a1 * c1 + b1 * d1) ^ 2 ≤ _ := hcs
    _ ≤ A1 ^ 2 * B1 ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (A1 * B1) ^ 2 := by ring) (mul_nonneg hA hB)

set_option maxHeartbeats 800000 in
/-- **UNIFORM MULTIVARIATE OPEN-BALL STRICT LOCAL MINIMUM FOR `Φ^{(k)}_{n,p}`**:
    For EVERY `n ≥ 3`, `p > 0`, and `k : ℝ` with `p + 4k > n / (n - 2)`, there exists a uniform
    radius `r > 0` such that for EVERY nonzero centered perturbation `δ : Fin (n - 1) → ℂ`
    with `∀ i, ‖δ i‖ < r`, `1 < Φ^{(k)}_{n,p}(1 + δ)`. -/
theorem weighted_phase_transition_supercritical_ball {n : ℕ} (hn : 3 ≤ n) {p k : ℝ}
    (hp : 0 < p) (hpk : (n : ℝ) / ((n - 2 : ℕ) : ℝ) < p + 4 * k) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : Fin (n - 1) → ℂ,
      (∑ i : Fin (n - 1), δ i = 0) → (∃ i, δ i ≠ 0) → (∀ i, ‖δ i‖ < r) →
        1 < phiWeighted n p k (fun i => 1 + δ i) := by
  have hN1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hncast : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    exact_mod_cast this
  set c_x : ℝ := (p / 2) * (((p + 4 * k - 1) * ((n - 2 : ℕ) : ℝ) - 2) / ((n - 2 : ℕ) : ℝ))
  set c_y : ℝ := (p / 2) * ((n : ℝ) / ((n - 2 : ℕ) : ℝ))
  have hcx_pos : 0 < c_x := by
    dsimp [c_x]; apply mul_pos (by positivity)
    rw [div_pos_iff_of_pos_right hN2_pos]
    have h1 : (n : ℝ) < (p + 4 * k) * ((n - 2 : ℕ) : ℝ) := (div_lt_iff₀ hN2_pos).mp hpk
    linarith
  have hcy_pos : 0 < c_y := by dsimp [c_y]; positivity
  set c_min : ℝ := min c_x c_y
  have hcmin_pos : 0 < c_min := lt_min hcx_pos hcy_pos
  rcases uniform_cubic_bound_w hn with ⟨C_R, hCR_nn, hCR⟩
  set C_E : ℝ := 3 + 6 * C_R + C_R ^ 2
  have hCE_nn : 0 ≤ C_E := by dsimp [C_E]; positivity
  set C_u : ℝ := 5 + C_E
  have hCu_pos : 0 < C_u := by dsimp [C_u]; linarith
  set q : ℝ := p / 2
  set C_q3 : ℝ := |q| * C_E + |q * (q - 1) / 2| * ((3 + C_E) * (C_u + 2))
  have hCq3_nn : 0 ≤ C_q3 := by dsimp [C_q3]; positivity
  -- Scalar o(u^2) bounds for (1 + u)^q and (1 + v)^k
  set η_q : ℝ := c_min / (8 * ((n - 1 : ℕ) : ℝ) * C_u ^ 2)
  have hηq_pos : 0 < η_q := by positivity
  rcases rpow_uniform_quad_bound q hηq_pos with ⟨u₀, hu₀_pos, hscalar_q⟩
  -- For (1 + v)^k we only need | (1 + v)^k - 1 - k*v | ≤ C_w2 * v^2, and |v| ≤ 3 * M!
  rcases rpow_uniform_quad_bound k one_pos with ⟨v₀, hv₀_pos, hscalar_k⟩
  set C_k : ℝ := |k * (k - 1) / 2| + 1
  have hCk_pos : 0 < C_k := by dsimp [C_k]; positivity
  -- Bounds on |A_j| = |‖n Q_j‖^p - 1| ≤ C_A * M and |A_j - p x_j| ≤ C_A2 * M^2
  set C_A2 : ℝ := |q| * 3 + |q * (q - 1) / 2| * 4 + C_q3 + η_q * C_u ^ 2
  have hCA2_nn : 0 ≤ C_A2 := by dsimp [C_A2]; positivity
  set C_A : ℝ := p + C_A2
  have hCA_pos : 0 < C_A := by dsimp [C_A]; linarith
  -- Total O(M^3) error per term j in ‖w_j‖^(2k) * (‖n Q_j‖^p - 1) - (p x_j + quad_j):
  --   E_tot = (C_q3 + 2*|k|*C_A2 + (|k| + 9*C_k)*C_A) * M^3 + η_q * C_u^2 * M^2
  set C_tot3 : ℝ := C_q3 + 2 * |k| * C_A2 + (|k| + 9 * C_k) * C_A
  have hCtot3_nn : 0 ≤ C_tot3 := by dsimp [C_tot3]; positivity
  set r : ℝ := min (min (1 / 4 : ℝ) (min (u₀ / C_u) (v₀ / 3)))
    (c_min / (4 * ((n - 1 : ℕ) : ℝ) * (C_tot3 + 1)))
  have hr_pos : 0 < r := lt_min (lt_min (by norm_num) (lt_min (div_pos hu₀_pos hCu_pos) (div_pos hv₀_pos (by norm_num))))
    (by positivity)
  refine ⟨r, hr_pos, ?_⟩
  intro δ hsum hne hlt
  have hne_univ : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.univ.sup' hne_univ (fun i => ‖δ i‖)
  have hδ_le_M : ∀ i : Fin (n - 1), ‖δ i‖ ≤ M := fun i => Finset.le_sup' (fun i => ‖δ i‖) (Finset.mem_univ i)
  have hM_lt_r : M < r := (Finset.sup'_lt_iff hne_univ).mpr (fun i _ => hlt i)
  have hM_pos : 0 < M := by
    rcases hne with ⟨i₀, hi₀⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (hδ_le_M i₀)
  have hM4 : M ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hM_lt_r (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hMu : M * C_u < u₀ := by
    have h1 : M < u₀ / C_u := lt_of_lt_of_le hM_lt_r
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    exact (lt_div_iff₀ hCu_pos).mp h1
  have hMv : 3 * M < v₀ := by
    have h1 : M < v₀ / 3 := lt_of_lt_of_le hM_lt_r
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith
  have hMtot : ((n - 1 : ℕ) : ℝ) * C_tot3 * M < c_min / 4 := by
    have h1 : M < c_min / (4 * ((n - 1 : ℕ) : ℝ) * (C_tot3 + 1)) := lt_of_lt_of_le hM_lt_r (min_le_right _ _)
    have h2 : M * (4 * ((n - 1 : ℕ) : ℝ) * (C_tot3 + 1)) < c_min := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith
  -- Denominator positivity: ∀ i, ‖1 + δ i‖ > 0
  have hden_pos : 0 < ∑ i : Fin (n - 1), ‖(1 : ℂ) + δ i‖ ^ (2 * k) := by
    apply Finset.sum_pos _ hne_univ
    intro i _
    apply Real.rpow_pos_of_pos
    have htri := norm_sub_norm_le (1 : ℂ) (-δ i)
    have hsub : (1 : ℂ) - (-δ i) = 1 + δ i := by ring
    rw [hsub, norm_one, norm_neg] at htri
    linarith [hδ_le_M i]
  unfold phiWeighted
  rw [lt_div_iff₀ hden_pos, one_mul]
  -- Suffices to show 0 < ∑_j ‖1 + δ_j‖^(2k) * (‖n Q_j‖^p - 1)
  suffices hpos_num : 0 < ∑ j : Fin (n - 1),
      ‖(1 : ℂ) + δ j‖ ^ (2 * k) * (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j‖ ^ p - 1) by
    have hsub : ∑ j : Fin (n - 1),
        ‖(1 : ℂ) + δ j‖ ^ (2 * k) * (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j‖ ^ p - 1) =
        (∑ j : Fin (n - 1), ‖(1 : ℂ) + δ j‖ ^ (2 * k) *
          ‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j‖ ^ p) -
        ∑ j : Fin (n - 1), ‖(1 : ℂ) + δ j‖ ^ (2 * k) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    linarith
  set S2 : ℂ := ∑ i : Fin (n - 1), (δ i) ^ 2
  set B : ℂ := -S2 / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ))
  set Sx : ℝ := ∑ i : Fin (n - 1), (δ i).re ^ 2
  set Sy : ℝ := ∑ i : Fin (n - 1), (δ i).im ^ 2
  have hS2_re : S2.re = Sx - Sy := by
    dsimp [S2, Sx, Sy]; rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; simp [pow_two, Complex.mul_re]
  have hsum_re : ∑ i : Fin (n - 1), (δ i).re = 0 := by
    have h := congrArg Complex.re hsum; simpa [Complex.re_sum] using h
  have hB_re : B.re = -(Sx - Sy) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
    dsimp [B]
    have hcast : (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) =
        ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_re, Complex.neg_re, hS2_re]
  have hB_norm : ‖B‖ ≤ M ^ 2 := by
    dsimp [B]; rw [norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hS2_le : ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
      calc ‖S2‖ ≤ ∑ i : Fin (n - 1), ‖(δ i) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (n - 1), M ^ 2 := Finset.sum_le_sum (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ_le_M i) 2)
        _ = ((n - 1 : ℕ) : ℝ) * M ^ 2 := by simp
    have hN2g : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
    rw [div_le_iff₀ (by positivity)]
    calc ‖S2‖ ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := hS2_le
      _ = M ^ 2 * (((n - 1 : ℕ) : ℝ) * 1) := by ring
      _ ≤ M ^ 2 * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2g (le_of_lt hN1_pos)) (by positivity)
  have hB_re_abs : |B.re| ≤ M ^ 2 := le_trans (Complex.abs_re_le_norm B) hB_norm
  -- Per-term lower bound
  have hterm_lb : ∀ j : Fin (n - 1),
      p * (δ j).re +
        (2 * k * p + p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 + p * B.re -
        (C_tot3 * M ^ 3 + η_q * C_u ^ 2 * M ^ 2) ≤
      ‖(1 : ℂ) + δ j‖ ^ (2 * k) * (‖(n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j‖ ^ p - 1) := by
    intro j
    set x : ℝ := (δ j).re
    set y : ℝ := (δ j).im
    have hxy_sq : x ^ 2 + y ^ 2 ≤ M ^ 2 := by
      have h1 : x ^ 2 + y ^ 2 = ‖δ j‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [x, y]; ring
      rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) (hδ_le_M j) 2
    have hx_abs : |x| ≤ M := le_trans (Complex.abs_re_le_norm (δ j)) (hδ_le_M j)
    -- Step A: Expand ‖n Q_j‖^2 = 1 + u_j = 1 + 2x + (x^2 + y^2 + 2 B.re) + E_j with |E_j| ≤ C_E * M^3
    set Z : ℂ := (n : ℂ) * dualSmaleQuotient n (fun i => 1 + δ i) j
    set Rem : ℂ := Z - (1 + δ j + B)
    have hRem_le : ‖Rem‖ ≤ C_R * M ^ 3 := by
      have h := hCR δ M (le_of_lt hM_pos) hM4 hsum hδ_le_M j
      have hsub : 1 + δ j - (∑ i : Fin (n - 1), (δ i) ^ 2) / (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) =
          1 + δ j + B := by dsimp [B, S2]; ring
      rw [hsub] at h; exact h
    set u : ℝ := ‖Z‖ ^ 2 - 1
    set E_j : ℝ := u - (2 * x + (x ^ 2 + y ^ 2 + 2 * B.re))
    have hZ_eq : Z = 1 + δ j + B + Rem := by dsimp [Rem]; ring
    have hEj_eq : E_j = 2 * Rem.re + 2 * (x * B.re + y * B.im) + 2 * (x * Rem.re + y * Rem.im) +
        (B.re ^ 2 + B.im ^ 2) + 2 * (B.re * Rem.re + B.im * Rem.im) + (Rem.re ^ 2 + Rem.im ^ 2) := by
      dsimp only [E_j, u]
      rw [hZ_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      dsimp only [x, y]; ring
    have hB_sq : B.re ^ 2 + B.im ^ 2 ≤ (M ^ 2) ^ 2 := by
      have : B.re ^ 2 + B.im ^ 2 = ‖B‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]; exact pow_le_pow_left₀ (norm_nonneg B) hB_norm 2
    have hRem_sq : Rem.re ^ 2 + Rem.im ^ 2 ≤ (C_R * M ^ 3) ^ 2 := by
      have : Rem.re ^ 2 + Rem.im ^ 2 = ‖Rem‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]; exact pow_le_pow_left₀ (norm_nonneg Rem) hRem_le 2
    have hEj_abs : |E_j| ≤ C_E * M ^ 3 := by
      rw [hEj_eq]
      have h1 : |Rem.re| ≤ C_R * M ^ 3 := le_trans (Complex.abs_re_le_norm Rem) hRem_le
      have h2 : |x * B.re + y * B.im| ≤ M * M ^ 2 := cs2_abs_le_w hxy_sq hB_sq (le_of_lt hM_pos) (by positivity)
      have h3 : |x * Rem.re + y * Rem.im| ≤ M * (C_R * M ^ 3) := cs2_abs_le_w hxy_sq hRem_sq (le_of_lt hM_pos) (by positivity)
      have h4 : |B.re * Rem.re + B.im * Rem.im| ≤ M ^ 2 * (C_R * M ^ 3) := cs2_abs_le_w hB_sq hRem_sq (by positivity) (by positivity)
      have hM1 : M ≤ 1 := by linarith
      have hM0' : 0 ≤ M := le_of_lt hM_pos
      have hM4_le : M ^ 4 ≤ M ^ 3 := pow_le_pow_of_le_one hM0' hM1 (by omega)
      have hM5_le : M ^ 5 ≤ M ^ 3 := pow_le_pow_of_le_one hM0' hM1 (by omega)
      have hM6_le : M ^ 6 ≤ M ^ 3 := pow_le_pow_of_le_one hM0' hM1 (by omega)
      have htri1 : |2 * Rem.re + 2 * (x * B.re + y * B.im) + 2 * (x * Rem.re + y * Rem.im) +
          (B.re ^ 2 + B.im ^ 2) + 2 * (B.re * Rem.re + B.im * Rem.im) + (Rem.re ^ 2 + Rem.im ^ 2)| ≤
          2 * |Rem.re| + 2 * |x * B.re + y * B.im| + 2 * |x * Rem.re + y * Rem.im| +
          (B.re ^ 2 + B.im ^ 2) + 2 * |B.re * Rem.re + B.im * Rem.im| + (Rem.re ^ 2 + Rem.im ^ 2) := by
        have ha1 := abs_add_le (2 * Rem.re + 2 * (x * B.re + y * B.im) + 2 * (x * Rem.re + y * Rem.im) +
            (B.re ^ 2 + B.im ^ 2) + 2 * (B.re * Rem.re + B.im * Rem.im)) (Rem.re ^ 2 + Rem.im ^ 2)
        have ha2 := abs_add_le (2 * Rem.re + 2 * (x * B.re + y * B.im) + 2 * (x * Rem.re + y * Rem.im) +
            (B.re ^ 2 + B.im ^ 2)) (2 * (B.re * Rem.re + B.im * Rem.im))
        have ha3 := abs_add_le (2 * Rem.re + 2 * (x * B.re + y * B.im) + 2 * (x * Rem.re + y * Rem.im)) (B.re ^ 2 + B.im ^ 2)
        have ha4 := abs_add_le (2 * Rem.re + 2 * (x * B.re + y * B.im)) (2 * (x * Rem.re + y * Rem.im))
        have ha5 := abs_add_le (2 * Rem.re) (2 * (x * B.re + y * B.im))
        have hnn1 : 0 ≤ B.re ^ 2 + B.im ^ 2 := by positivity
        have hnn2 : 0 ≤ Rem.re ^ 2 + Rem.im ^ 2 := by positivity
        rw [abs_of_nonneg hnn1] at ha3
        rw [abs_of_nonneg hnn2] at ha1
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2 ha4 ha5
        linarith
      have hcr_m4 : C_R * M ^ 4 ≤ C_R * M ^ 3 := mul_le_mul_of_nonneg_left hM4_le hCR_nn
      have hcr_m5 : C_R * M ^ 5 ≤ C_R * M ^ 3 := mul_le_mul_of_nonneg_left hM5_le hCR_nn
      have hcr2_m6 : C_R ^ 2 * M ^ 6 ≤ C_R ^ 2 * M ^ 3 := mul_le_mul_of_nonneg_left hM6_le (sq_nonneg _)
      have hB_sq' : B.re ^ 2 + B.im ^ 2 ≤ M ^ 4 := by simpa [show (M ^ 2) ^ 2 = M ^ 4 by ring] using hB_sq
      have hRem_sq' : Rem.re ^ 2 + Rem.im ^ 2 ≤ C_R ^ 2 * M ^ 6 := by
        simpa [show (C_R * M ^ 3) ^ 2 = C_R ^ 2 * M ^ 6 by ring] using hRem_sq
      have h2' : |x * B.re + y * B.im| ≤ M ^ 3 := by simpa [show M * M ^ 2 = M ^ 3 by ring] using h2
      have h3' : |x * Rem.re + y * Rem.im| ≤ C_R * M ^ 4 := by simpa [show M * (C_R * M ^ 3) = C_R * M ^ 4 by ring] using h3
      have h4' : |B.re * Rem.re + B.im * Rem.im| ≤ C_R * M ^ 5 := by simpa [show M ^ 2 * (C_R * M ^ 3) = C_R * M ^ 5 by ring] using h4
      have hce_exp : C_E * M ^ 3 = 3 * M ^ 3 + 6 * (C_R * M ^ 3) + C_R ^ 2 * M ^ 3 := by dsimp only [C_E]; ring
      linarith
    -- Bound |u| ≤ C_u * M < u₀
    have hu_abs : |u| ≤ C_u * M := by
      have hu_eq : u = 2 * x + (x ^ 2 + y ^ 2 + 2 * B.re) + E_j := by dsimp [E_j]; ring
      rw [hu_eq]
      have h1 : |2 * x + (x ^ 2 + y ^ 2 + 2 * B.re) + E_j| ≤ 2 * |x| + (x ^ 2 + y ^ 2) + 2 * |B.re| + |E_j| := by
        have ha1 := abs_add_le (2 * x + (x ^ 2 + y ^ 2 + 2 * B.re)) E_j
        have ha2 := abs_add_le (2 * x) (x ^ 2 + y ^ 2 + 2 * B.re)
        have ha3 := abs_add_le (x ^ 2 + y ^ 2) (2 * B.re)
        rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)] at ha3
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2 ha3
        linarith
      have hM1 : M ≤ 1 := by linarith
      have hM0' : 0 ≤ M := le_of_lt hM_pos
      have hM2_le : M ^ 2 ≤ M := by simpa using pow_le_pow_of_le_one hM0' hM1 (by omega : 1 ≤ 2)
      have hM3_le : M ^ 3 ≤ M := by simpa using pow_le_pow_of_le_one hM0' hM1 (by omega : 1 ≤ 3)
      have hce_m : C_E * M ^ 3 ≤ C_E * M := mul_le_mul_of_nonneg_left hM3_le hCE_nn
      have hcu_exp : C_u * M = 5 * M + C_E * M := by dsimp only [C_u]; ring
      linarith
    -- Apply hscalar_q to u: |‖Z‖^p - 1 - q*u - (q*(q-1)/2)*u^2| ≤ η_q * u^2
    have hZp : ‖Z‖ ^ p = (1 + u) ^ q := by
      have h1u : 1 + u = ‖Z‖ ^ 2 := by dsimp [u]; ring
      rw [h1u, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg Z)]
      congr 1; dsimp [q]; ring
    have hsq_u : |‖Z‖ ^ p - 1 - q * u - (q * (q - 1) / 2) * u ^ 2| ≤ η_q * C_u ^ 2 * M ^ 2 := by
      rw [hZp]
      have hu2_le : u ^ 2 ≤ (C_u * M) ^ 2 := by
        rw [← sq_abs u, ← sq_abs (C_u * M)]
        exact pow_le_pow_left₀ (abs_nonneg u) (by rw [abs_of_nonneg (mul_nonneg (le_of_lt hCu_pos) (le_of_lt hM_pos))]; exact hu_abs) 2
      calc |(1 + u) ^ q - 1 - q * u - (q * (q - 1) / 2) * u ^ 2|
          ≤ η_q * u ^ 2 := hscalar_q u (lt_of_le_of_lt hu_abs (by linarith))
        _ ≤ η_q * (C_u * M) ^ 2 := mul_le_mul_of_nonneg_left hu2_le (le_of_lt hηq_pos)
        _ = η_q * C_u ^ 2 * M ^ 2 := by ring
    -- Compare q*u + (q*(q-1)/2)*u^2 with A_quad := p*x + (p*(p-1)/2)*x^2 + (p/2)*y^2 + p*B.re
    have hM1_all : M ≤ 1 := by linarith
    have hM0_all : 0 ≤ M := le_of_lt hM_pos
    have hM2_le_M : M ^ 2 ≤ M := by simpa using pow_le_pow_of_le_one hM0_all hM1_all (by omega : 1 ≤ 2)
    have hM3_le_M2 : M ^ 3 ≤ M ^ 2 := pow_le_pow_of_le_one hM0_all hM1_all (by omega)
    set A_val : ℝ := ‖Z‖ ^ p - 1
    set A_quad : ℝ := p * x + (p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re
    have hA_diff : |A_val - A_quad| ≤ C_q3 * M ^ 3 + η_q * C_u ^ 2 * M ^ 2 := by
      set u2_diff : ℝ := u - 2 * x
      have hu2_abs : |u2_diff| ≤ (3 + C_E) * M ^ 2 := by
        have : u2_diff = (x ^ 2 + y ^ 2 + 2 * B.re) + E_j := by dsimp [u2_diff, E_j]; ring
        rw [this]
        have ha1 := abs_add_le (x ^ 2 + y ^ 2 + 2 * B.re) E_j
        have ha2 := abs_add_le (x ^ 2 + y ^ 2) (2 * B.re)
        rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
        have hce : C_E * M ^ 3 ≤ C_E * M ^ 2 := mul_le_mul_of_nonneg_left hM3_le_M2 hCE_nn
        have hexp : (3 + C_E) * M ^ 2 = 3 * M ^ 2 + C_E * M ^ 2 := by ring
        linarith
      have hu_add_abs : |u + 2 * x| ≤ (C_u + 2) * M := by
        have ha := abs_add_le u (2 * x)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        linarith
      have hpoly_diff : q * u + (q * (q - 1) / 2) * u ^ 2 - A_quad =
          q * E_j + (q * (q - 1) / 2) * (u2_diff * (u + 2 * x)) := by
        dsimp only [A_quad, q, E_j, u2_diff]; ring
      have hpd_abs : |q * u + (q * (q - 1) / 2) * u ^ 2 - A_quad| ≤ C_q3 * M ^ 3 := by
        rw [hpoly_diff]
        have ha := abs_add_le (q * E_j) ((q * (q - 1) / 2) * (u2_diff * (u + 2 * x)))
        rw [abs_mul, abs_mul, abs_mul] at ha
        have h1 : |q| * |E_j| ≤ |q| * (C_E * M ^ 3) := mul_le_mul_of_nonneg_left hEj_abs (abs_nonneg _)
        have h2 : |u2_diff| * |u + 2 * x| ≤ ((3 + C_E) * M ^ 2) * ((C_u + 2) * M) :=
          mul_le_mul hu2_abs hu_add_abs (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (q * (q - 1) / 2))
        have hexp : C_q3 * M ^ 3 = |q| * (C_E * M ^ 3) + |q * (q - 1) / 2| * (((3 + C_E) * M ^ 2) * ((C_u + 2) * M)) := by
          dsimp only [C_q3]; ring
        linarith
      have hsplit : A_val - A_quad = (A_val - q * u - (q * (q - 1) / 2) * u ^ 2) +
          (q * u + (q * (q - 1) / 2) * u ^ 2 - A_quad) := by ring
      rw [hsplit]
      have := abs_add_le (A_val - q * u - (q * (q - 1) / 2) * u ^ 2)
        (q * u + (q * (q - 1) / 2) * u ^ 2 - A_quad)
      dsimp only [A_val] at this ⊢
      linarith
    -- Bounds |A_val - p*x| ≤ C_A2 * M^2 and |A_val| ≤ C_A * M
    have hA_sub_px : |A_val - p * x| ≤ C_A2 * M ^ 2 := by
      have hsp : A_val - p * x = (A_val - A_quad) + ((p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re) := by
        dsimp [A_quad]; ring
      rw [hsp]
      have ha1 := abs_add_le (A_val - A_quad) ((p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re)
      have hq_quad : |(p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re| ≤
          (|q| * 3 + |q * (q - 1) / 2| * 4) * M ^ 2 := by
        have heq : (p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re =
            q * (x ^ 2 + y ^ 2 + 2 * B.re) + (q * (q - 1) / 2) * (4 * x ^ 2) := by dsimp [q]; ring
        rw [heq]
        have ha := abs_add_le (q * (x ^ 2 + y ^ 2 + 2 * B.re)) ((q * (q - 1) / 2) * (4 * x ^ 2))
        rw [abs_mul, abs_mul] at ha
        have hb1 : |x ^ 2 + y ^ 2 + 2 * B.re| ≤ 3 * M ^ 2 := by
          have hb := abs_add_le (x ^ 2 + y ^ 2) (2 * B.re)
          rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
          linarith
        have hb2 : |4 * x ^ 2| ≤ 4 * M ^ 2 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 4 * x ^ 2)]
          have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
          linarith
        have hm1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg q)
        have hm2 := mul_le_mul_of_nonneg_left hb2 (abs_nonneg (q * (q - 1) / 2))
        linarith
      have hcq3 : C_q3 * M ^ 3 ≤ C_q3 * M ^ 2 := mul_le_mul_of_nonneg_left hM3_le_M2 hCq3_nn
      have hexp : C_A2 * M ^ 2 = (|q| * 3 + |q * (q - 1) / 2| * 4) * M ^ 2 + C_q3 * M ^ 2 + η_q * C_u ^ 2 * M ^ 2 := by
        dsimp only [C_A2]; ring
      linarith
    have hA_abs : |A_val| ≤ C_A * M := by
      have hsp : A_val = p * x + (A_val - p * x) := by ring
      rw [hsp]
      have ha := abs_add_le (p * x) (A_val - p * x)
      rw [abs_mul, abs_of_pos hp] at ha
      have hpx : p * |x| ≤ p * M := mul_le_mul_of_nonneg_left hx_abs (le_of_lt hp)
      have hca2 : C_A2 * M ^ 2 ≤ C_A2 * M := mul_le_mul_of_nonneg_left hM2_le_M hCA2_nn
      have hexp : C_A * M = p * M + C_A2 * M := by dsimp only [C_A]; ring
      linarith
    -- Step B: Expand ‖1 + δ_j‖^(2k) = (1 + v)^k where v = 2*x + x^2 + y^2, |v| ≤ 3*M < v₀
    set v : ℝ := 2 * x + (x ^ 2 + y ^ 2)
    have hv_abs : |v| ≤ 3 * M := by
      dsimp only [v]
      have ha := abs_add_le (2 * x) (x ^ 2 + y ^ 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)] at ha
      linarith
    have hwk_eq : ‖(1 : ℂ) + δ j‖ ^ (2 * k) = (1 + v) ^ k := by
      have hns : ‖(1 : ℂ) + δ j‖ ^ 2 = 1 + v := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
        dsimp [v, x, y]; ring
      rw [← hns, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_cast
    have hw_rem : |‖(1 : ℂ) + δ j‖ ^ (2 * k) - 1 - 2 * k * x| ≤ (|k| + 9 * C_k) * M ^ 2 := by
      rw [hwk_eq]
      have hsc := hscalar_k v (lt_of_le_of_lt hv_abs hMv)
      have hsp : (1 + v) ^ k - 1 - 2 * k * x =
          ((1 + v) ^ k - 1 - k * v - (k * (k - 1) / 2) * v ^ 2) +
          (k * (k - 1) / 2) * v ^ 2 + k * (x ^ 2 + y ^ 2) := by dsimp [v]; ring
      rw [hsp]
      have ha1 := abs_add_le (((1 + v) ^ k - 1 - k * v - (k * (k - 1) / 2) * v ^ 2) + (k * (k - 1) / 2) * v ^ 2)
        (k * (x ^ 2 + y ^ 2))
      have ha2 := abs_add_le ((1 + v) ^ k - 1 - k * v - (k * (k - 1) / 2) * v ^ 2) ((k * (k - 1) / 2) * v ^ 2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg v)] at ha2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)] at ha1
      have hv2 : v ^ 2 ≤ 9 * M ^ 2 := by
        have h1 : v ^ 2 ≤ (3 * M) ^ 2 := by
          rw [← sq_abs v, ← sq_abs (3 * M)]
          exact pow_le_pow_left₀ (abs_nonneg v) (by rw [abs_of_nonneg (by positivity : 0 ≤ 3 * M)]; exact hv_abs) 2
        linarith [show (3 * M) ^ 2 = 9 * M ^ 2 by ring]
      have h1 : C_k * v ^ 2 ≤ C_k * (9 * M ^ 2) := mul_le_mul_of_nonneg_left hv2 (le_of_lt hCk_pos)
      have h2 : |k| * (x ^ 2 + y ^ 2) ≤ |k| * M ^ 2 := mul_le_mul_of_nonneg_left hxy_sq (abs_nonneg k)
      have hck_v : C_k * v ^ 2 = 1 * v ^ 2 + |k * (k - 1) / 2| * v ^ 2 := by dsimp only [C_k]; ring
      have hexp : (|k| + 9 * C_k) * M ^ 2 = |k| * M ^ 2 + C_k * (9 * M ^ 2) := by ring
      linarith
    -- Step C: Combine ‖1 + δ_j‖^(2k) * A_val = A_val + 2kx * A_val + (‖1+δ_j‖^(2k) - 1 - 2kx) * A_val
    have hprod_split : ‖(1 : ℂ) + δ j‖ ^ (2 * k) * A_val -
        (p * x + (2 * k * p + p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re) =
        (A_val - A_quad) + (2 * k * x) * (A_val - p * x) +
        (‖(1 : ℂ) + δ j‖ ^ (2 * k) - 1 - 2 * k * x) * A_val := by
      dsimp only [A_quad]; ring
    have hprod_err : |‖(1 : ℂ) + δ j‖ ^ (2 * k) * A_val -
        (p * x + (2 * k * p + p * (p - 1) / 2) * x ^ 2 + (p / 2) * y ^ 2 + p * B.re)| ≤
        C_tot3 * M ^ 3 + η_q * C_u ^ 2 * M ^ 2 := by
      rw [hprod_split]
      have ha1 := abs_add_le ((A_val - A_quad) + (2 * k * x) * (A_val - p * x))
        ((‖(1 : ℂ) + δ j‖ ^ (2 * k) - 1 - 2 * k * x) * A_val)
      have ha2 := abs_add_le (A_val - A_quad) ((2 * k * x) * (A_val - p * x))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
      rw [abs_mul] at ha1
      have hm1 : 2 * |k| * |x| * |A_val - p * x| ≤ 2 * |k| * M * (C_A2 * M ^ 2) := by
        have h1 : |x| * |A_val - p * x| ≤ M * (C_A2 * M ^ 2) :=
          mul_le_mul hx_abs hA_sub_px (abs_nonneg _) (le_of_lt hM_pos)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * |k|)
        linarith
      have hm2 : |‖(1 : ℂ) + δ j‖ ^ (2 * k) - 1 - 2 * k * x| * |A_val| ≤
          ((|k| + 9 * C_k) * M ^ 2) * (C_A * M) :=
        mul_le_mul hw_rem hA_abs (abs_nonneg _) (by positivity)
      have hexp : C_tot3 * M ^ 3 = C_q3 * M ^ 3 + 2 * |k| * M * (C_A2 * M ^ 2) + ((|k| + 9 * C_k) * M ^ 2) * (C_A * M) := by
        dsimp only [C_tot3]; ring
      linarith
    have hlb := neg_le_of_abs_le hprod_err
    dsimp only [A_val, Z, x, y] at hlb ⊢
    linarith
  -- Sum over j : Fin (n - 1)
  have hsum_lb := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm_lb j)
  -- Evaluate the summed quadratic form = c_x * Sx + c_y * Sy
  have hquad_sum : ∑ j : Fin (n - 1),
      (p * (δ j).re + (2 * k * p + p * (p - 1) / 2) * (δ j).re ^ 2 + (p / 2) * (δ j).im ^ 2 + p * B.re) =
      c_x * Sx + c_y * Sy := by
    have hlin : ∑ j : Fin (n - 1), p * (δ j).re = 0 := by rw [← Finset.mul_sum, hsum_re, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hlin, zero_add, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB_re]
    dsimp only [c_x, c_y, Sx, Sy]
    have hN1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN1_pos
    have hN2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN2_pos
    rw [hncast]; field_simp [hN1_ne, hN2_ne]; ring
  rw [Finset.sum_sub_distrib, hquad_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_lb
  -- Compare c_x * Sx + c_y * Sy ≥ c_min * M^2 with the error term < (3/8) * c_min * M^2!
  have hSxSy_ge : M ^ 2 ≤ Sx + Sy := by
    rcases Finset.exists_mem_eq_sup' hne_univ (fun i => ‖δ i‖) with ⟨j₀, _, hj₀⟩
    have hMsq : M ^ 2 = (δ j₀).re ^ 2 + (δ j₀).im ^ 2 := by
      dsimp only [M]; rw [hj₀, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 := Finset.single_le_sum (f := fun i => (δ i).re ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
    have h2 := Finset.single_le_sum (f := fun i => (δ i).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
    linarith
  have hquad_ge : c_min * M ^ 2 ≤ c_x * Sx + c_y * Sy := by
    have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSy_nn : 0 ≤ Sy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : c_min * Sx ≤ c_x * Sx := mul_le_mul_of_nonneg_right (min_le_left _ _) hSx_nn
    have h2 : c_min * Sy ≤ c_y * Sy := mul_le_mul_of_nonneg_right (min_le_right _ _) hSy_nn
    have h3 : c_min * M ^ 2 ≤ c_min * (Sx + Sy) := mul_le_mul_of_nonneg_left hSxSy_ge (le_of_lt hcmin_pos)
    linarith
  have herr_lt : ((n - 1 : ℕ) : ℝ) * (C_tot3 * M ^ 3 + η_q * C_u ^ 2 * M ^ 2) < c_min * M ^ 2 := by
    have h1 : ((n - 1 : ℕ) : ℝ) * (η_q * C_u ^ 2 * M ^ 2) = (c_min / 8) * M ^ 2 := by
      dsimp only [η_q]
      have hN1_ne := ne_of_gt hN1_pos
      have hCu_ne := ne_of_gt hCu_pos
      field_simp [hN1_ne, hCu_ne]
    have h2 : ((n - 1 : ℕ) : ℝ) * (C_tot3 * M ^ 3) < (c_min / 4) * M ^ 2 := by
      have hm := mul_lt_mul_of_pos_right hMtot (sq_pos_of_pos hM_pos)
      linarith
    have h3 : ((n - 1 : ℕ) : ℝ) * (C_tot3 * M ^ 3 + η_q * C_u ^ 2 * M ^ 2) =
        ((n - 1 : ℕ) : ℝ) * (C_tot3 * M ^ 3) + ((n - 1 : ℕ) : ℝ) * (η_q * C_u ^ 2 * M ^ 2) := by ring
    have hpos : 0 < c_min * M ^ 2 := mul_pos hcmin_pos (sq_pos_of_pos hM_pos)
    linarith
  linarith

/-- **Corollary (Uniform Open-Ball Strict Local Minimality of Denominator-Clearing `Φ^{(n-2)}_{n,2}` for ALL `n ≥ 3`)**. -/
theorem denom_clearing_L2_ball_all_n {n : ℕ} (hn : 3 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : Fin (n - 1) → ℂ,
      (∑ i : Fin (n - 1), δ i = 0) → (∃ i, δ i ≠ 0) → (∀ i, ‖δ i‖ < r) →
        1 < phiWeighted n 2 ((n - 2 : ℕ) : ℝ) (fun i => 1 + δ i) := by
  apply weighted_phase_transition_supercritical_ball hn (by norm_num)
  have hN2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  rw [div_lt_iff₀ hN2_pos]
  have hm : 1 ≤ n - 2 := by omega
  have hne2 : n = (n - 2) + 2 := by omega
  have hnat : n < (2 + 4 * (n - 2)) * (n - 2) := by nlinarith
  have hreal : (n : ℝ) < ((2 + 4 * (n - 2)) * (n - 2) : ℕ) := by exact_mod_cast hnat
  push_cast at hreal; linarith

/-! ### Part 6a: Degree `n = 3, k = 1` Global Pure-Polynomial Weighted-`L^2` SOS & Classical Dual Smale -/

/-- **Exact Degree-3 Pure-Polynomial SOS Identity (`k = 1`)**:
    `‖3*a - b‖^2 + ‖3*b - a‖^2 - 4 * (‖a‖^2 + ‖b‖^2) = 6 * ‖a - b‖^2`. -/
theorem F3_exact_sos (a b : ℂ) :
    ‖3 * a - b‖ ^ 2 + ‖3 * b - a‖ ^ 2 - 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) = 6 * ‖a - b‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_sub, map_mul, map_ofNat]
  ring

theorem degree3_weighted_L2_global (w : Fin 2 → ℂ) (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiWeighted 3 2 1 w ∧ (phiWeighted 3 2 1 w = 1 ↔ w 0 = w 1) := by
  have hw0 := hw 0; have hw1 := hw 1
  have hq0 : (3 : ℂ) * dualSmaleQuotient 3 w 0 = (3 * w 0 - w 1) / (2 * w 0) := by
    unfold dualSmaleQuotient; simp [Finset.sum_range_succ, elemSym]; field_simp [hw0]; ring
  have hq1 : (3 : ℂ) * dualSmaleQuotient 3 w 1 = (3 * w 1 - w 0) / (2 * w 1) := by
    unfold dualSmaleQuotient; simp [Finset.sum_range_succ, elemSym]; field_simp [hw1]; ring
  have hden_pos : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    have := norm_pos_iff.mpr hw0; positivity
  have hphi : phiWeighted 3 2 1 w - 1 =
      (6 * ‖w 0 - w 1‖ ^ 2) / (4 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)) := by
    unfold phiWeighted
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h3 : ((3 : ℕ) : ℂ) = 3 := by norm_num
    simp only [h3, mul_one, Real.rpow_two, hq0, hq1, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have h0 : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have h1 : ‖w 1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
    have hd : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hid := F3_exact_sos (w 0) (w 1)
    field_simp [h0, h1, hd]
    linarith
  have hge : 1 ≤ phiWeighted 3 2 1 w := by
    have : 0 ≤ (6 * ‖w 0 - w 1‖ ^ 2) / (4 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)) := by positivity
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have h0 : (6 * ‖w 0 - w 1‖ ^ 2) / (4 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)) = 0 := by linarith
    have hnum0 : 6 * ‖w 0 - w 1‖ ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  · intro heq; rw [heq, sub_self, norm_zero] at hphi; simp at hphi; linarith

theorem degree3_weighted_L2_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 3) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiWeighted 3 2 1 P ∧
      (polyPhiWeighted 3 2 1 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 3) / (3 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 3) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiWeighted_eq_phiWeighted (n := 3) 2 1 P w hw hP hroots]
  have hmain := degree3_weighted_L2_global w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · intro h01
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 2 => w 0 := by ext i; fin_cases i <;> simp [h01]
    rw [hP, hw_const]; simpa using polyFromInvCrits_const_eval (n := 3) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 3 w = polyFromInvCrits 3 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 3) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (n := 3) (by omega) w hw c hPeq
    rw [hwc 0, hwc 1]

theorem degree3_classical_dual_smale (P : ℂ[X])
    (hdeg : P.natDegree = 3) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 ≤ ‖(3 : ℂ) * (P.eval ζ / ζ)‖ :=
  classical_dual_smale_of_polyPhiWeighted_ge_one (n := 3) (by omega) (by norm_num) 1 P hdeg hP0 hP'0
    (degree3_weighted_L2_global_polynomial P hdeg hP0 hP'0).1

/-! ### Part 6b: Degree `n = 4, k = 2` Global Pure-Polynomial 3-Term Integer SOS & Classical Dual Smale -/

/-- Scaled quartic denominator-cleared numerator `P4 a b c = 3 * a^2 * (4 * Q_a)`. -/
noncomputable def P4 (a b c : ℂ) : ℂ :=
  6 * a ^ 2 - 2 * a * (b + c) + b * c

/-- **EXACT 3-TERM INTEGER DEGREE-4 POLYNOMIAL SOS IDENTITY FOR `n = 4, k = 2`**:
    `‖P4 a b c‖^2 + ‖P4 b c a‖^2 + ‖P4 c a b‖^2 - 9 * (‖a‖^4 + ‖b‖^4 + ‖c‖^4)`
    `= 6 * ‖a^2 + b^2 + c^2 - ab - bc - ca‖^2`
    `+ 2 * (‖2a^2 - b^2 - c^2 - a(b+c) + 2bc‖^2 + cyc)`
    `+ (9/2) * ((‖a‖^2 - ‖b‖^2)^2 + (‖b‖^2 - ‖c‖^2)^2 + (‖c‖^2 - ‖a‖^2)^2)`. -/
theorem F4_exact_3term_sos (a b c : ℂ) :
    ‖P4 a b c‖ ^ 2 + ‖P4 b c a‖ ^ 2 + ‖P4 c a b‖ ^ 2 - 9 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) =
      6 * ‖a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a‖ ^ 2 +
      2 * (‖2 * a ^ 2 - b ^ 2 - c ^ 2 - a * (b + c) + 2 * b * c‖ ^ 2 +
           ‖2 * b ^ 2 - c ^ 2 - a ^ 2 - b * (c + a) + 2 * c * a‖ ^ 2 +
           ‖2 * c ^ 2 - a ^ 2 - b ^ 2 - c * (a + b) + 2 * a * b‖ ^ 2) +
      (9 / 2 : ℝ) * ((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + (‖b‖ ^ 2 - ‖c‖ ^ 2) ^ 2 + (‖c‖ ^ 2 - ‖a‖ ^ 2) ^ 2) := by
  apply Complex.ofReal_injective
  push_cast
  have h4 : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 4) = (z * starRingEnd ℂ z) ^ 2 := fun z => by
    calc ((‖z‖ : ℂ) ^ 4) = ((‖z‖ : ℂ) ^ 2) ^ 2 := by ring
      _ = (z * starRingEnd ℂ z) ^ 2 := by rw [ofReal_norm_pow_two_eq_mul_conj]
  unfold P4
  simp only [h4, ofReal_norm_pow_two_eq_mul_conj, map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem degree4_weighted_L2_global (w : Fin 3 → ℂ) (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiWeighted 4 2 2 w ∧ (phiWeighted 4 2 2 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2) := by
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
  have hq0 : (4 : ℂ) * dualSmaleQuotient 4 w 0 = P4 (w 0) (w 1) (w 2) / (3 * w 0 ^ 2) := by
    unfold dualSmaleQuotient P4; simp [Finset.sum_range_succ, elemSym]; field_simp [hw0]; ring
  have hq1 : (4 : ℂ) * dualSmaleQuotient 4 w 1 = P4 (w 1) (w 2) (w 0) / (3 * w 1 ^ 2) := by
    unfold dualSmaleQuotient P4; simp [Finset.sum_range_succ, elemSym]; field_simp [hw1]; ring
  have hq2 : (4 : ℂ) * dualSmaleQuotient 4 w 2 = P4 (w 2) (w 0) (w 1) / (3 * w 2 ^ 2) := by
    unfold dualSmaleQuotient P4; simp [Finset.sum_range_succ, elemSym]; field_simp [hw2]; ring
  have hden_pos : 0 < ‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 := by
    have := norm_pos_iff.mpr hw0; positivity
  set a := w 0; set b := w 1; set c := w 2
  set T20 : ℂ := a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a
  set u0 : ℂ := 2 * a ^ 2 - b ^ 2 - c ^ 2 - a * (b + c) + 2 * b * c
  set u1 : ℂ := 2 * b ^ 2 - c ^ 2 - a ^ 2 - b * (c + a) + 2 * c * a
  set u2 : ℂ := 2 * c ^ 2 - a ^ 2 - b ^ 2 - c * (a + b) + 2 * a * b
  have hphi : 9 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) * (phiWeighted 4 2 2 w - 1) =
      6 * ‖T20‖ ^ 2 + 2 * (‖u0‖ ^ 2 + ‖u1‖ ^ 2 + ‖u2‖ ^ 2) +
      (9 / 2 : ℝ) * ((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + (‖b‖ ^ 2 - ‖c‖ ^ 2) ^ 2 + (‖c‖ ^ 2 - ‖a‖ ^ 2) ^ 2) := by
    rw [← F4_exact_3term_sos a b c]
    unfold phiWeighted
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
    have h4r : (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
    simp only [h4, h4r, Real.rpow_natCast, Real.rpow_two, hq0, hq1, hq2, norm_div, norm_mul, norm_pow,
      Complex.norm_ofNat, div_pow, mul_pow]
    have h0 : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have h1 : ‖w 1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
    have h2 : ‖w 2‖ ≠ 0 := norm_ne_zero_iff.mpr hw2
    have hd : ‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 ≠ 0 := ne_of_gt hden_pos
    dsimp only [a, b, c]
    field_simp [h0, h1, h2, hd]
    ring
  have hge : 1 ≤ phiWeighted 4 2 2 w := by
    have hnn : 0 ≤ 9 * (‖a‖ ^ 4 + ‖b‖ ^ 4 + ‖c‖ ^ 4) * (phiWeighted 4 2 2 w - 1) := by
      rw [hphi]; positivity
    nlinarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have h0 : 6 * ‖T20‖ ^ 2 + 2 * (‖u0‖ ^ 2 + ‖u1‖ ^ 2 + ‖u2‖ ^ 2) +
        (9 / 2 : ℝ) * ((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + (‖b‖ ^ 2 - ‖c‖ ^ 2) ^ 2 + (‖c‖ ^ 2 - ‖a‖ ^ 2) ^ 2) = 0 := by
      rw [← hphi, heq]; ring
    have hnnT : 0 ≤ ‖T20‖ ^ 2 := sq_nonneg _
    have hnnu0 : 0 ≤ ‖u0‖ ^ 2 := sq_nonneg _
    have hnnu1 : 0 ≤ ‖u1‖ ^ 2 := sq_nonneg _
    have hnnu2 : 0 ≤ ‖u2‖ ^ 2 := sq_nonneg _
    have hnnm : 0 ≤ (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + (‖b‖ ^ 2 - ‖c‖ ^ 2) ^ 2 + (‖c‖ ^ 2 - ‖a‖ ^ 2) ^ 2 := by positivity
    have hT0 : T20 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu0 : u0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu1 : u1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu2 : u2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hab : a = b := by
      have hfac : 3 * (a - b) * (a + b - c) = 0 := by
        have : 3 * (a - b) * (a + b - c) = u0 - u1 := by dsimp [u0, u1]; ring
        rw [this, hu0, hu1, sub_self]
      rcases mul_eq_zero.mp hfac with h3ab | habc
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h3ab).resolve_left (by norm_num))
      · exfalso
        have hc : c = a + b := by linear_combination -habc
        have h4ab : 4 * a * b = 0 := by
          have : 4 * a * b = u2 + (a + b - c) * (2 * c + a + b) := by dsimp [u2]; ring
          rw [this, hu2, habc]; ring
        have hab0 : a * b = 0 := by linear_combination h4ab / 4
        rcases mul_eq_zero.mp hab0 with ha0 | hb0
        · exact hw0 ha0
        · exact hw1 hb0
    have hbc : b = c := by
      have hfac : 3 * (b - c) * (b + c - a) = 0 := by
        have : 3 * (b - c) * (b + c - a) = u1 - u2 := by dsimp [u1, u2]; ring
        rw [this, hu1, hu2, sub_self]
      rcases mul_eq_zero.mp hfac with h3bc | hbca
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h3bc).resolve_left (by norm_num))
      · exfalso
        have h4bc : 4 * b * c = 0 := by
          have : 4 * b * c = u0 + (b + c - a) * (2 * a + b + c) := by dsimp [u0]; ring
          rw [this, hu0, hbca]; ring
        have hbc0 : b * c = 0 := by linear_combination h4bc / 4
        rcases mul_eq_zero.mp hbc0 with hb0 | hc0
        · exact hw1 hb0
        · exact hw2 hc0
    exact ⟨hab, hbc⟩
  · rintro ⟨h01, h12⟩
    have h02 : a = c := h01.trans h12
    have hT0 : T20 = 0 := by dsimp [T20]; rw [← h01, ← h02]; ring
    have hu0 : u0 = 0 := by dsimp [u0]; rw [← h01, ← h02]; ring
    have hu1 : u1 = 0 := by dsimp [u1]; rw [← h01, ← h02]; ring
    have hu2 : u2 = 0 := by dsimp [u2]; rw [← h01, ← h02]; ring
    rw [hT0, hu0, hu1, hu2, ← h01, ← h02] at hphi
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_self, mul_zero, add_zero] at hphi
    have hpos : 0 < 9 * (‖a‖ ^ 4 + ‖a‖ ^ 4 + ‖a‖ ^ 4) := by
      have := norm_pos_iff.mpr hw0; positivity
    nlinarith

theorem degree4_weighted_L2_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 4) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiWeighted 4 2 2 P ∧
      (polyPhiWeighted 4 2 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 4) / (4 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 4) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiWeighted_eq_phiWeighted (n := 4) 2 2 P w hw hP hroots]
  have hmain := degree4_weighted_L2_global w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · rintro ⟨h01, h12⟩
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 3 => w 0 := by
      ext i; fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    rw [hP, hw_const]; simpa using polyFromInvCrits_const_eval (n := 4) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 4 w = polyFromInvCrits 4 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 4) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (n := 4) (by omega) w hw c hPeq
    exact ⟨by rw [hwc 0, hwc 1], by rw [hwc 1, hwc 2]⟩

theorem degree4_classical_dual_smale (P : ℂ[X])
    (hdeg : P.natDegree = 4) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 ≤ ‖(4 : ℂ) * (P.eval ζ / ζ)‖ :=
  classical_dual_smale_of_polyPhiWeighted_ge_one (n := 4) (by omega) (by norm_num) 2 P hdeg hP0 hP'0
    (degree4_weighted_L2_global_polynomial P hdeg hP0 hP'0).1

/-! ### Part 6c: Degree `n = 5, k = 3` Global Weighted-`L^2` Pure Degree-6 Polynomial SOS -/

/-- Scaled quintic quotient numerator `P5 a b c d = 12 * a^3 * (5 * Q_a)`. -/
noncomputable def P5 (a b c d : ℂ) : ℂ :=
  30 * a ^ 3 - 10 * a ^ 2 * (b + c + d) + 5 * a * (b * c + b * d + c * d) - 3 * b * c * d

-- The 18 `S_4 × conj` bidegree-(3,3) orbit-sum polynomials:
private noncomputable def O5_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * db ^ 3 + c ^ 3 * cb ^ 3 + b ^ 3 * bb ^ 3 + a ^ 3 * ab ^ 3
private noncomputable def O5_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * cb * db ^ 2 + d ^ 3 * bb * db ^ 2 + d ^ 3 * ab * db ^ 2 + c * d ^ 2 * db ^ 3 + c ^ 2 * d * cb ^ 3 + c ^ 3 * cb ^ 2 * db + c ^ 3 * bb * cb ^ 2 + c ^ 3 * ab * cb ^ 2 + b * d ^ 2 * db ^ 3 + b * c ^ 2 * cb ^ 3 + b ^ 2 * d * bb ^ 3 + b ^ 2 * c * bb ^ 3 + b ^ 3 * bb ^ 2 * db + b ^ 3 * bb ^ 2 * cb + b ^ 3 * ab * bb ^ 2 + a * d ^ 2 * db ^ 3 + a * c ^ 2 * cb ^ 3 + a * b ^ 2 * bb ^ 3 + a ^ 2 * d * ab ^ 3 + a ^ 2 * c * ab ^ 3 + a ^ 2 * b * ab ^ 3 + a ^ 3 * ab ^ 2 * db + a ^ 3 * ab ^ 2 * cb + a ^ 3 * ab ^ 2 * bb
private noncomputable def O5_2 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * cb ^ 2 * db + d ^ 3 * bb ^ 2 * db + d ^ 3 * ab ^ 2 * db + c * d ^ 2 * cb ^ 3 + c ^ 2 * d * db ^ 3 + c ^ 3 * cb * db ^ 2 + c ^ 3 * bb ^ 2 * cb + c ^ 3 * ab ^ 2 * cb + b * d ^ 2 * bb ^ 3 + b * c ^ 2 * bb ^ 3 + b ^ 2 * d * db ^ 3 + b ^ 2 * c * cb ^ 3 + b ^ 3 * bb * db ^ 2 + b ^ 3 * bb * cb ^ 2 + b ^ 3 * ab ^ 2 * bb + a * d ^ 2 * ab ^ 3 + a * c ^ 2 * ab ^ 3 + a * b ^ 2 * ab ^ 3 + a ^ 2 * d * db ^ 3 + a ^ 2 * c * cb ^ 3 + a ^ 2 * b * bb ^ 3 + a ^ 3 * ab * db ^ 2 + a ^ 3 * ab * cb ^ 2 + a ^ 3 * ab * bb ^ 2
private noncomputable def O5_3 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * cb ^ 3 + d ^ 3 * bb ^ 3 + d ^ 3 * ab ^ 3 + c ^ 3 * db ^ 3 + c ^ 3 * bb ^ 3 + c ^ 3 * ab ^ 3 + b ^ 3 * db ^ 3 + b ^ 3 * cb ^ 3 + b ^ 3 * ab ^ 3 + a ^ 3 * db ^ 3 + a ^ 3 * cb ^ 3 + a ^ 3 * bb ^ 3
private noncomputable def O5_4 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * bb * cb * db + d ^ 3 * ab * cb * db + d ^ 3 * ab * bb * db + c ^ 3 * bb * cb * db + c ^ 3 * ab * cb * db + c ^ 3 * ab * bb * cb + b * c * d * db ^ 3 + b * c * d * cb ^ 3 + b * c * d * bb ^ 3 + b ^ 3 * bb * cb * db + b ^ 3 * ab * bb * db + b ^ 3 * ab * bb * cb + a * c * d * db ^ 3 + a * c * d * cb ^ 3 + a * c * d * ab ^ 3 + a * b * d * db ^ 3 + a * b * d * bb ^ 3 + a * b * d * ab ^ 3 + a * b * c * cb ^ 3 + a * b * c * bb ^ 3 + a * b * c * ab ^ 3 + a ^ 3 * ab * cb * db + a ^ 3 * ab * bb * db + a ^ 3 * ab * bb * cb
private noncomputable def O5_5 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * bb * cb ^ 2 + d ^ 3 * bb ^ 2 * cb + d ^ 3 * ab * cb ^ 2 + d ^ 3 * ab * bb ^ 2 + d ^ 3 * ab ^ 2 * cb + d ^ 3 * ab ^ 2 * bb + c * d ^ 2 * bb ^ 3 + c * d ^ 2 * ab ^ 3 + c ^ 2 * d * bb ^ 3 + c ^ 2 * d * ab ^ 3 + c ^ 3 * bb * db ^ 2 + c ^ 3 * bb ^ 2 * db + c ^ 3 * ab * db ^ 2 + c ^ 3 * ab * bb ^ 2 + c ^ 3 * ab ^ 2 * db + c ^ 3 * ab ^ 2 * bb + b * d ^ 2 * cb ^ 3 + b * d ^ 2 * ab ^ 3 + b * c ^ 2 * db ^ 3 + b * c ^ 2 * ab ^ 3 + b ^ 2 * d * cb ^ 3 + b ^ 2 * d * ab ^ 3 + b ^ 2 * c * db ^ 3 + b ^ 2 * c * ab ^ 3 + b ^ 3 * cb * db ^ 2 + b ^ 3 * cb ^ 2 * db + b ^ 3 * ab * db ^ 2 + b ^ 3 * ab * cb ^ 2 + b ^ 3 * ab ^ 2 * db + b ^ 3 * ab ^ 2 * cb + a * d ^ 2 * cb ^ 3 + a * d ^ 2 * bb ^ 3 + a * c ^ 2 * db ^ 3 + a * c ^ 2 * bb ^ 3 + a * b ^ 2 * db ^ 3 + a * b ^ 2 * cb ^ 3 + a ^ 2 * d * cb ^ 3 + a ^ 2 * d * bb ^ 3 + a ^ 2 * c * db ^ 3 + a ^ 2 * c * bb ^ 3 + a ^ 2 * b * db ^ 3 + a ^ 2 * b * cb ^ 3 + a ^ 3 * cb * db ^ 2 + a ^ 3 * cb ^ 2 * db + a ^ 3 * bb * db ^ 2 + a ^ 3 * bb * cb ^ 2 + a ^ 3 * bb ^ 2 * db + a ^ 3 * bb ^ 2 * cb
private noncomputable def O5_6 (a b c d ab bb cb db : ℂ) : ℂ :=
  d ^ 3 * ab * bb * cb + c ^ 3 * ab * bb * db + b * c * d * ab ^ 3 + b ^ 3 * ab * cb * db + a * c * d * bb ^ 3 + a * b * d * cb ^ 3 + a * b * c * db ^ 3 + a ^ 3 * bb * cb * db
private noncomputable def O5_7 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * cb * db ^ 2 + c ^ 2 * d * cb ^ 2 * db + b * d ^ 2 * bb * db ^ 2 + b * c ^ 2 * bb * cb ^ 2 + b ^ 2 * d * bb ^ 2 * db + b ^ 2 * c * bb ^ 2 * cb + a * d ^ 2 * ab * db ^ 2 + a * c ^ 2 * ab * cb ^ 2 + a * b ^ 2 * ab * bb ^ 2 + a ^ 2 * d * ab ^ 2 * db + a ^ 2 * c * ab ^ 2 * cb + a ^ 2 * b * ab ^ 2 * bb
private noncomputable def O5_8 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * cb ^ 2 * db + c ^ 2 * d * cb * db ^ 2 + b * d ^ 2 * bb ^ 2 * db + b * c ^ 2 * bb ^ 2 * cb + b ^ 2 * d * bb * db ^ 2 + b ^ 2 * c * bb * cb ^ 2 + a * d ^ 2 * ab ^ 2 * db + a * c ^ 2 * ab ^ 2 * cb + a * b ^ 2 * ab ^ 2 * bb + a ^ 2 * d * ab * db ^ 2 + a ^ 2 * c * ab * cb ^ 2 + a ^ 2 * b * ab * bb ^ 2
private noncomputable def O5_9 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * bb * db ^ 2 + c * d ^ 2 * ab * db ^ 2 + c ^ 2 * d * bb * cb ^ 2 + c ^ 2 * d * ab * cb ^ 2 + b * d ^ 2 * cb * db ^ 2 + b * d ^ 2 * ab * db ^ 2 + b * c ^ 2 * cb ^ 2 * db + b * c ^ 2 * ab * cb ^ 2 + b ^ 2 * d * bb ^ 2 * cb + b ^ 2 * d * ab * bb ^ 2 + b ^ 2 * c * bb ^ 2 * db + b ^ 2 * c * ab * bb ^ 2 + a * d ^ 2 * cb * db ^ 2 + a * d ^ 2 * bb * db ^ 2 + a * c ^ 2 * cb ^ 2 * db + a * c ^ 2 * bb * cb ^ 2 + a * b ^ 2 * bb ^ 2 * db + a * b ^ 2 * bb ^ 2 * cb + a ^ 2 * d * ab ^ 2 * cb + a ^ 2 * d * ab ^ 2 * bb + a ^ 2 * c * ab ^ 2 * db + a ^ 2 * c * ab ^ 2 * bb + a ^ 2 * b * ab ^ 2 * db + a ^ 2 * b * ab ^ 2 * cb
private noncomputable def O5_10 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * bb * cb * db + c * d ^ 2 * ab * cb * db + c ^ 2 * d * bb * cb * db + c ^ 2 * d * ab * cb * db + b * d ^ 2 * bb * cb * db + b * d ^ 2 * ab * bb * db + b * c * d * cb * db ^ 2 + b * c * d * cb ^ 2 * db + b * c * d * bb * db ^ 2 + b * c * d * bb * cb ^ 2 + b * c * d * bb ^ 2 * db + b * c * d * bb ^ 2 * cb + b * c ^ 2 * bb * cb * db + b * c ^ 2 * ab * bb * cb + b ^ 2 * d * bb * cb * db + b ^ 2 * d * ab * bb * db + b ^ 2 * c * bb * cb * db + b ^ 2 * c * ab * bb * cb + a * d ^ 2 * ab * cb * db + a * d ^ 2 * ab * bb * db + a * c * d * cb * db ^ 2 + a * c * d * cb ^ 2 * db + a * c * d * ab * db ^ 2 + a * c * d * ab * cb ^ 2 + a * c * d * ab ^ 2 * db + a * c * d * ab ^ 2 * cb + a * c ^ 2 * ab * cb * db + a * c ^ 2 * ab * bb * cb + a * b * d * bb * db ^ 2 + a * b * d * bb ^ 2 * db + a * b * d * ab * db ^ 2 + a * b * d * ab * bb ^ 2 + a * b * d * ab ^ 2 * db + a * b * d * ab ^ 2 * bb + a * b * c * bb * cb ^ 2 + a * b * c * bb ^ 2 * cb + a * b * c * ab * cb ^ 2 + a * b * c * ab * bb ^ 2 + a * b * c * ab ^ 2 * cb + a * b * c * ab ^ 2 * bb + a * b ^ 2 * ab * bb * db + a * b ^ 2 * ab * bb * cb + a ^ 2 * d * ab * cb * db + a ^ 2 * d * ab * bb * db + a ^ 2 * c * ab * cb * db + a ^ 2 * c * ab * bb * cb + a ^ 2 * b * ab * bb * db + a ^ 2 * b * ab * bb * cb
private noncomputable def O5_11 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * bb * cb ^ 2 + c * d ^ 2 * bb ^ 2 * db + c * d ^ 2 * ab * cb ^ 2 + c * d ^ 2 * ab ^ 2 * db + c ^ 2 * d * bb * db ^ 2 + c ^ 2 * d * bb ^ 2 * cb + c ^ 2 * d * ab * db ^ 2 + c ^ 2 * d * ab ^ 2 * cb + b * d ^ 2 * cb ^ 2 * db + b * d ^ 2 * bb ^ 2 * cb + b * d ^ 2 * ab * bb ^ 2 + b * d ^ 2 * ab ^ 2 * db + b * c ^ 2 * cb * db ^ 2 + b * c ^ 2 * bb ^ 2 * db + b * c ^ 2 * ab * bb ^ 2 + b * c ^ 2 * ab ^ 2 * cb + b ^ 2 * d * cb * db ^ 2 + b ^ 2 * d * bb * cb ^ 2 + b ^ 2 * d * ab * db ^ 2 + b ^ 2 * d * ab ^ 2 * bb + b ^ 2 * c * cb ^ 2 * db + b ^ 2 * c * bb * db ^ 2 + b ^ 2 * c * ab * cb ^ 2 + b ^ 2 * c * ab ^ 2 * bb + a * d ^ 2 * cb ^ 2 * db + a * d ^ 2 * bb ^ 2 * db + a * d ^ 2 * ab ^ 2 * cb + a * d ^ 2 * ab ^ 2 * bb + a * c ^ 2 * cb * db ^ 2 + a * c ^ 2 * bb ^ 2 * cb + a * c ^ 2 * ab ^ 2 * db + a * c ^ 2 * ab ^ 2 * bb + a * b ^ 2 * bb * db ^ 2 + a * b ^ 2 * bb * cb ^ 2 + a * b ^ 2 * ab ^ 2 * db + a * b ^ 2 * ab ^ 2 * cb + a ^ 2 * d * cb * db ^ 2 + a ^ 2 * d * bb * db ^ 2 + a ^ 2 * d * ab * cb ^ 2 + a ^ 2 * d * ab * bb ^ 2 + a ^ 2 * c * cb ^ 2 * db + a ^ 2 * c * bb * cb ^ 2 + a ^ 2 * c * ab * db ^ 2 + a ^ 2 * c * ab * bb ^ 2 + a ^ 2 * b * bb ^ 2 * db + a ^ 2 * b * bb ^ 2 * cb + a ^ 2 * b * ab * db ^ 2 + a ^ 2 * b * ab * cb ^ 2
private noncomputable def O5_12 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * bb ^ 2 * cb + c * d ^ 2 * ab ^ 2 * cb + c ^ 2 * d * bb ^ 2 * db + c ^ 2 * d * ab ^ 2 * db + b * d ^ 2 * bb * cb ^ 2 + b * d ^ 2 * ab ^ 2 * bb + b * c ^ 2 * bb * db ^ 2 + b * c ^ 2 * ab ^ 2 * bb + b ^ 2 * d * cb ^ 2 * db + b ^ 2 * d * ab ^ 2 * db + b ^ 2 * c * cb * db ^ 2 + b ^ 2 * c * ab ^ 2 * cb + a * d ^ 2 * ab * cb ^ 2 + a * d ^ 2 * ab * bb ^ 2 + a * c ^ 2 * ab * db ^ 2 + a * c ^ 2 * ab * bb ^ 2 + a * b ^ 2 * ab * db ^ 2 + a * b ^ 2 * ab * cb ^ 2 + a ^ 2 * d * cb ^ 2 * db + a ^ 2 * d * bb ^ 2 * db + a ^ 2 * c * cb * db ^ 2 + a ^ 2 * c * bb ^ 2 * cb + a ^ 2 * b * bb * db ^ 2 + a ^ 2 * b * bb * cb ^ 2
private noncomputable def O5_13 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * ab * bb * db + c ^ 2 * d * ab * bb * cb + b * d ^ 2 * ab * cb * db + b * c * d * ab * db ^ 2 + b * c * d * ab * cb ^ 2 + b * c * d * ab * bb ^ 2 + b * c ^ 2 * ab * cb * db + b ^ 2 * d * ab * bb * cb + b ^ 2 * c * ab * bb * db + a * d ^ 2 * bb * cb * db + a * c * d * bb * db ^ 2 + a * c * d * bb * cb ^ 2 + a * c * d * ab ^ 2 * bb + a * c ^ 2 * bb * cb * db + a * b * d * cb * db ^ 2 + a * b * d * bb ^ 2 * cb + a * b * d * ab ^ 2 * cb + a * b * c * cb ^ 2 * db + a * b * c * bb ^ 2 * db + a * b * c * ab ^ 2 * db + a * b ^ 2 * bb * cb * db + a ^ 2 * d * ab * bb * cb + a ^ 2 * c * ab * bb * db + a ^ 2 * b * ab * cb * db
private noncomputable def O5_14 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * ab * bb * cb + c ^ 2 * d * ab * bb * db + b * d ^ 2 * ab * bb * cb + b * c * d * ab ^ 2 * db + b * c * d * ab ^ 2 * cb + b * c * d * ab ^ 2 * bb + b * c ^ 2 * ab * bb * db + b ^ 2 * d * ab * cb * db + b ^ 2 * c * ab * cb * db + a * d ^ 2 * ab * bb * cb + a * c * d * bb ^ 2 * db + a * c * d * bb ^ 2 * cb + a * c * d * ab * bb ^ 2 + a * c ^ 2 * ab * bb * db + a * b * d * cb ^ 2 * db + a * b * d * bb * cb ^ 2 + a * b * d * ab * cb ^ 2 + a * b * c * cb * db ^ 2 + a * b * c * bb * db ^ 2 + a * b * c * ab * db ^ 2 + a * b ^ 2 * ab * cb * db + a ^ 2 * d * bb * cb * db + a ^ 2 * c * bb * cb * db + a ^ 2 * b * bb * cb * db
private noncomputable def O5_15 (a b c d ab bb cb db : ℂ) : ℂ :=
  c * d ^ 2 * ab * bb ^ 2 + c * d ^ 2 * ab ^ 2 * bb + c ^ 2 * d * ab * bb ^ 2 + c ^ 2 * d * ab ^ 2 * bb + b * d ^ 2 * ab * cb ^ 2 + b * d ^ 2 * ab ^ 2 * cb + b * c ^ 2 * ab * db ^ 2 + b * c ^ 2 * ab ^ 2 * db + b ^ 2 * d * ab * cb ^ 2 + b ^ 2 * d * ab ^ 2 * cb + b ^ 2 * c * ab * db ^ 2 + b ^ 2 * c * ab ^ 2 * db + a * d ^ 2 * bb * cb ^ 2 + a * d ^ 2 * bb ^ 2 * cb + a * c ^ 2 * bb * db ^ 2 + a * c ^ 2 * bb ^ 2 * db + a * b ^ 2 * cb * db ^ 2 + a * b ^ 2 * cb ^ 2 * db + a ^ 2 * d * bb * cb ^ 2 + a ^ 2 * d * bb ^ 2 * cb + a ^ 2 * c * bb * db ^ 2 + a ^ 2 * c * bb ^ 2 * db + a ^ 2 * b * cb * db ^ 2 + a ^ 2 * b * cb ^ 2 * db
private noncomputable def O5_16 (a b c d ab bb cb db : ℂ) : ℂ :=
  b * c * d * bb * cb * db + a * c * d * ab * cb * db + a * b * d * ab * bb * db + a * b * c * ab * bb * cb
private noncomputable def O5_17 (a b c d ab bb cb db : ℂ) : ℂ :=
  b * c * d * ab * cb * db + b * c * d * ab * bb * db + b * c * d * ab * bb * cb + a * c * d * bb * cb * db + a * c * d * ab * bb * db + a * c * d * ab * bb * cb + a * b * d * bb * cb * db + a * b * d * ab * cb * db + a * b * d * ab * bb * cb + a * b * c * bb * cb * db + a * b * c * ab * cb * db + a * b * c * ab * bb * db

-- Explicit integer-coefficient `S_4`-isotypic basis polynomials (vanishing at `a = b = c = d`):
private noncomputable def f5_B30_triv_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  (3 : ℂ) * a ^ 3 + -(a ^ 2 * b) + -(a ^ 2 * c) + -(a ^ 2 * d) + -(a * b ^ 2) + -(a * c ^ 2) + -(a * d ^ 2) + (3 : ℂ) * b ^ 3 + -(b ^ 2 * c) + -(b ^ 2 * d) + -(b * c ^ 2) + -(b * d ^ 2) + (3 : ℂ) * c ^ 3 + -(c ^ 2 * d) + -(c * d ^ 2) + (3 : ℂ) * d ^ 3
private noncomputable def f5_B30_triv_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * b + a ^ 2 * c + a ^ 2 * d + a * b ^ 2 + (-3 : ℂ) * a * b * c + (-3 : ℂ) * a * b * d + a * c ^ 2 + (-3 : ℂ) * a * c * d + a * d ^ 2 + b ^ 2 * c + b ^ 2 * d + b * c ^ 2 + (-3 : ℂ) * b * c * d + b * d ^ 2 + c ^ 2 * d + c * d ^ 2
private noncomputable def f5_B30_V2_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  (2 : ℂ) * a ^ 2 * b + -(a ^ 2 * c) + -(a ^ 2 * d) + (2 : ℂ) * a * b ^ 2 + -(a * c ^ 2) + -(a * d ^ 2) + -(b ^ 2 * c) + -(b ^ 2 * d) + -(b * c ^ 2) + -(b * d ^ 2) + (2 : ℂ) * c ^ 2 * d + (2 : ℂ) * c * d ^ 2
private noncomputable def f5_B30_V3_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 3 + b ^ 3 + -(c ^ 3) + -(d ^ 3)
private noncomputable def f5_B30_V3_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * b + a * b ^ 2 + -(c ^ 2 * d) + -(c * d ^ 2)
private noncomputable def f5_B30_V3_2 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * c + a ^ 2 * d + -(a * c ^ 2) + -(a * d ^ 2) + b ^ 2 * c + b ^ 2 * d + -(b * c ^ 2) + -(b * d ^ 2)
private noncomputable def f5_B30_V3_3 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * b * c + a * b * d + -(a * c * d) + -(b * c * d)
private noncomputable def f5_B30_V3p_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * c + -(a ^ 2 * d) + -(a * c ^ 2) + a * d ^ 2 + -(b ^ 2 * c) + b ^ 2 * d + b * c ^ 2 + -(b * d ^ 2)
private noncomputable def f5_B21_triv_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  (3 : ℂ) * a ^ 2 * ab + -(a ^ 2 * bb) + -(a ^ 2 * cb) + -(a ^ 2 * db) + -(b ^ 2 * ab) + (3 : ℂ) * b ^ 2 * bb + -(b ^ 2 * cb) + -(b ^ 2 * db) + -(c ^ 2 * ab) + -(c ^ 2 * bb) + (3 : ℂ) * c ^ 2 * cb + -(c ^ 2 * db) + -(d ^ 2 * ab) + -(d ^ 2 * bb) + -(d ^ 2 * cb) + (3 : ℂ) * d ^ 2 * db
private noncomputable def f5_B21_triv_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * bb + a ^ 2 * cb + a ^ 2 * db + -(a * b * ab) + -(a * b * bb) + -(a * c * ab) + -(a * c * cb) + -(a * d * ab) + -(a * d * db) + b ^ 2 * ab + b ^ 2 * cb + b ^ 2 * db + -(b * c * bb) + -(b * c * cb) + -(b * d * bb) + -(b * d * db) + c ^ 2 * ab + c ^ 2 * bb + c ^ 2 * db + -(c * d * cb) + -(c * d * db) + d ^ 2 * ab + d ^ 2 * bb + d ^ 2 * cb
private noncomputable def f5_B21_triv_2 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * b * ab + a * b * bb + -(a * b * cb) + -(a * b * db) + a * c * ab + -(a * c * bb) + a * c * cb + -(a * c * db) + a * d * ab + -(a * d * bb) + -(a * d * cb) + a * d * db + -(b * c * ab) + b * c * bb + b * c * cb + -(b * c * db) + -(b * d * ab) + b * d * bb + -(b * d * cb) + b * d * db + -(c * d * ab) + -(c * d * bb) + c * d * cb + c * d * db
private noncomputable def f5_B21_V2_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  (2 : ℂ) * a ^ 2 * bb + -(a ^ 2 * cb) + -(a ^ 2 * db) + (2 : ℂ) * b ^ 2 * ab + -(b ^ 2 * cb) + -(b ^ 2 * db) + -(c ^ 2 * ab) + -(c ^ 2 * bb) + (2 : ℂ) * c ^ 2 * db + -(d ^ 2 * ab) + -(d ^ 2 * bb) + (2 : ℂ) * d ^ 2 * cb
private noncomputable def f5_B21_V2_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  (2 : ℂ) * a * b * ab + (2 : ℂ) * a * b * bb + -(a * c * ab) + -(a * c * cb) + -(a * d * ab) + -(a * d * db) + -(b * c * bb) + -(b * c * cb) + -(b * d * bb) + -(b * d * db) + (2 : ℂ) * c * d * cb + (2 : ℂ) * c * d * db
private noncomputable def f5_B21_V2_2 (a b c d ab bb cb db : ℂ) : ℂ :=
  (2 : ℂ) * a * b * cb + (2 : ℂ) * a * b * db + -(a * c * bb) + -(a * c * db) + -(a * d * bb) + -(a * d * cb) + -(b * c * ab) + -(b * c * db) + -(b * d * ab) + -(b * d * cb) + (2 : ℂ) * c * d * ab + (2 : ℂ) * c * d * bb
private noncomputable def f5_B21_V3_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * bb + b ^ 2 * ab + -(c ^ 2 * db) + -(d ^ 2 * cb)
private noncomputable def f5_B21_V3_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * cb + a ^ 2 * db + b ^ 2 * cb + b ^ 2 * db + -(c ^ 2 * ab) + -(c ^ 2 * bb) + -(d ^ 2 * ab) + -(d ^ 2 * bb)
private noncomputable def f5_B21_V3_2 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * b * ab + a * b * bb + -(c * d * cb) + -(c * d * db)
private noncomputable def f5_B21_V3_3 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * c * ab + -(a * c * cb) + a * d * ab + -(a * d * db) + b * c * bb + -(b * c * cb) + b * d * bb + -(b * d * db)
private noncomputable def f5_B21_V3_4 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * b * cb + a * b * db + -(c * d * ab) + -(c * d * bb)
private noncomputable def f5_B21_V3_5 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * c * bb + -(a * c * db) + a * d * bb + -(a * d * cb) + b * c * ab + -(b * c * db) + b * d * ab + -(b * d * cb)
private noncomputable def f5_B21_V3_6 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * ab + a * b * ab + a * b * bb + -(a * c * ab) + a * c * cb + -(a * d * ab) + a * d * db + b ^ 2 * bb + -(b * c * bb) + b * c * cb + -(b * d * bb) + b * d * db + -(c ^ 2 * cb) + -(c * d * cb) + -(c * d * db) + -(d ^ 2 * db)
private noncomputable def f5_B21_V3p_0 (a b c d ab bb cb db : ℂ) : ℂ :=
  a ^ 2 * cb + -(a ^ 2 * db) + -(b ^ 2 * cb) + b ^ 2 * db + -(c ^ 2 * ab) + c ^ 2 * bb + d ^ 2 * ab + -(d ^ 2 * bb)
private noncomputable def f5_B21_V3p_1 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * c * ab + -(a * c * cb) + -(a * d * ab) + a * d * db + -(b * c * bb) + b * c * cb + b * d * bb + -(b * d * db)
private noncomputable def f5_B21_V3p_2 (a b c d ab bb cb db : ℂ) : ℂ :=
  a * c * bb + -(a * c * db) + -(a * d * bb) + a * d * cb + -(b * c * ab) + b * c * db + b * d * ab + -(b * d * cb)

private noncomputable def pairSq (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)
    (ir_mode : ℕ) (a b c d : ℂ) : ℝ :=
  let ab := starRingEnd ℂ a; let bb := starRingEnd ℂ b
  let cb := starRingEnd ℂ c; let db := starRingEnd ℂ d
  if ir_mode = 0 then ‖f a b c d ab bb cb db‖ ^ 2
  else if ir_mode = 1 then
    ‖f a b c d ab bb cb db‖ ^ 2 + ‖f a c d b ab cb db bb‖ ^ 2 + ‖f a d b c ab db bb cb‖ ^ 2
  else
    ‖f a b c d ab bb cb db‖ ^ 2 + ‖f a c b d ab cb bb db‖ ^ 2 + ‖f a d b c ab db bb cb‖ ^ 2

private lemma pairSq_nonneg (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (m : ℕ) (a b c d : ℂ) :
    0 ≤ pairSq f m a b c d := by
  unfold pairSq; dsimp only; split_ifs <;> positivity

noncomputable def F5Block_B30_triv (a b c d : ℂ) : ℝ :=
  ((25 : ℝ) / (6 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_triv_0 a b c d ab bb cb db + ((-213 : ℂ) / (200 : ℂ)) * f5_B30_triv_1 a b c d ab bb cb db) 0 a b c d +
  ((16231 : ℝ) / (9600 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_triv_1 a b c d ab bb cb db) 0 a b c d

private lemma F5Block_B30_triv_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B30_triv a b c d := by
  unfold F5Block_B30_triv
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B30_triv (a b c d ab bb cb db : ℂ) : ℂ :=
  ((25 : ℂ) / (6 : ℂ)) * ((f5_B30_triv_0 a b c d ab bb cb db + ((-213 : ℂ) / (200 : ℂ)) * f5_B30_triv_1 a b c d ab bb cb db) * (f5_B30_triv_0 ab bb cb db a b c d + ((-213 : ℂ) / (200 : ℂ)) * f5_B30_triv_1 ab bb cb db a b c d)) +
  ((16231 : ℂ) / (9600 : ℂ)) * ((f5_B30_triv_1 a b c d ab bb cb db) * (f5_B30_triv_1 ab bb cb db a b c d))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B30_triv_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B30_triv a b c d ab bb cb db = ((75 : ℂ) / (2 : ℂ)) * O5_0 a b c d ab bb cb db + ((-413 : ℂ) / (16 : ℂ)) * O5_1 a b c d ab bb cb db + ((-413 : ℂ) / (16 : ℂ)) * O5_2 a b c d ab bb cb db + ((75 : ℂ) / (2 : ℂ)) * O5_3 a b c d ab bb cb db + ((639 : ℂ) / (16 : ℂ)) * O5_4 a b c d ab bb cb db + ((-413 : ℂ) / (16 : ℂ)) * O5_5 a b c d ab bb cb db + ((639 : ℂ) / (16 : ℂ)) * O5_6 a b c d ab bb cb db + ((467 : ℂ) / (24 : ℂ)) * O5_7 a b c d ab bb cb db + ((467 : ℂ) / (24 : ℂ)) * O5_8 a b c d ab bb cb db + ((467 : ℂ) / (24 : ℂ)) * O5_9 a b c d ab bb cb db + ((-521 : ℂ) / (16 : ℂ)) * O5_10 a b c d ab bb cb db + ((467 : ℂ) / (24 : ℂ)) * O5_11 a b c d ab bb cb db + ((467 : ℂ) / (24 : ℂ)) * O5_12 a b c d ab bb cb db + ((-521 : ℂ) / (16 : ℂ)) * O5_13 a b c d ab bb cb db + ((-521 : ℂ) / (16 : ℂ)) * O5_14 a b c d ab bb cb db + ((467 : ℂ) / (24 : ℂ)) * O5_15 a b c d ab bb cb db + ((231 : ℂ) / (4 : ℂ)) * O5_16 a b c d ab bb cb db + ((231 : ℂ) / (4 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B30_triv f5_B30_triv_0 f5_B30_triv_1 O5_0 O5_1 O5_2 O5_3 O5_4 O5_5 O5_6 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_16 O5_17
  ring

noncomputable def F5Block_B30_V2 (a b c d : ℂ) : ℝ :=
  ((47 : ℝ) / (72 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_V2_0 a b c d ab bb cb db) 1 a b c d

private lemma F5Block_B30_V2_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B30_V2 a b c d := by
  unfold F5Block_B30_V2
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B30_V2 (a b c d ab bb cb db : ℂ) : ℂ :=
  ((47 : ℂ) / (72 : ℂ)) * ((f5_B30_V2_0 a b c d ab bb cb db) * (f5_B30_V2_0 ab bb cb db a b c d) + (f5_B30_V2_0 a c d b ab cb db bb) * (f5_B30_V2_0 ab cb db bb a c d b) + (f5_B30_V2_0 a d b c ab db bb cb) * (f5_B30_V2_0 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B30_V2_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B30_V2 a b c d ab bb cb db = ((47 : ℂ) / (12 : ℂ)) * O5_7 a b c d ab bb cb db + ((47 : ℂ) / (12 : ℂ)) * O5_8 a b c d ab bb cb db + ((-47 : ℂ) / (24 : ℂ)) * O5_9 a b c d ab bb cb db + ((-47 : ℂ) / (24 : ℂ)) * O5_11 a b c d ab bb cb db + ((-47 : ℂ) / (24 : ℂ)) * O5_12 a b c d ab bb cb db + ((47 : ℂ) / (12 : ℂ)) * O5_15 a b c d ab bb cb db := by
  unfold F5BlockAlg_B30_V2 f5_B30_V2_0 O5_7 O5_8 O5_9 O5_11 O5_12 O5_15
  ring

noncomputable def F5Block_B30_V3 (a b c d : ℂ) : ℝ :=
  (25 : ℝ) * pairSq (fun a b c d ab bb cb db => f5_B30_V3_0 a b c d ab bb cb db + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 a b c d ab bb cb db + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 a b c d ab bb cb db + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 a b c d ab bb cb db) 2 a b c d +
  ((3551 : ℝ) / (6400 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_V3_1 a b c d ab bb cb db + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 a b c d ab bb cb db + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 a b c d ab bb cb db) 2 a b c d +
  ((58007 : ℝ) / (56816 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_V3_2 a b c d ab bb cb db + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 a b c d ab bb cb db) 2 a b c d +
  ((66818 : ℝ) / (58007 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_V3_3 a b c d ab bb cb db) 2 a b c d

private lemma F5Block_B30_V3_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B30_V3 a b c d := by
  unfold F5Block_B30_V3
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B30_V3_a (a b c d ab bb cb db : ℂ) : ℂ :=
  (25 : ℂ) * ((f5_B30_V3_0 a b c d ab bb cb db + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 a b c d ab bb cb db + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 a b c d ab bb cb db + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 a b c d ab bb cb db) * (f5_B30_V3_0 ab bb cb db a b c d + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 ab bb cb db a b c d + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 ab bb cb db a b c d + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 ab bb cb db a b c d) + (f5_B30_V3_0 a c b d ab cb bb db + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 a c b d ab cb bb db + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 a c b d ab cb bb db + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 a c b d ab cb bb db) * (f5_B30_V3_0 ab cb bb db a c b d + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 ab cb bb db a c b d + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 ab cb bb db a c b d + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 ab cb bb db a c b d) + (f5_B30_V3_0 a d b c ab db bb cb + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 a d b c ab db bb cb + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 a d b c ab db bb cb + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 a d b c ab db bb cb) * (f5_B30_V3_0 ab db bb cb a d b c + ((-193 : ℂ) / (400 : ℂ)) * f5_B30_V3_1 ab db bb cb a d b c + ((-329 : ℂ) / (400 : ℂ)) * f5_B30_V3_2 ab db bb cb a d b c + ((49 : ℂ) / (80 : ℂ)) * f5_B30_V3_3 ab db bb cb a d b c)) +
  ((3551 : ℂ) / (6400 : ℂ)) * ((f5_B30_V3_1 a b c d ab bb cb db + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 a b c d ab bb cb db + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 a b c d ab bb cb db) * (f5_B30_V3_1 ab bb cb db a b c d + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 ab bb cb db a b c d + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 ab bb cb db a b c d) + (f5_B30_V3_1 a c b d ab cb bb db + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 a c b d ab cb bb db + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 a c b d ab cb bb db) * (f5_B30_V3_1 ab cb bb db a c b d + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 ab cb bb db a c b d + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 ab cb bb db a c b d) + (f5_B30_V3_1 a d b c ab db bb cb + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 a d b c ab db bb cb + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 a d b c ab db bb cb) * (f5_B30_V3_1 ab db bb cb a d b c + ((-297 : ℂ) / (3551 : ℂ)) * f5_B30_V3_2 ab db bb cb a d b c + ((-1915 : ℂ) / (3551 : ℂ)) * f5_B30_V3_3 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B30_V3_a_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B30_V3_a a b c d ab bb cb db = (75 : ℂ) * O5_0 a b c d ab bb cb db + ((-851 : ℂ) / (16 : ℂ)) * O5_1 a b c d ab bb cb db + ((465 : ℂ) / (16 : ℂ)) * O5_2 a b c d ab bb cb db + (-25 : ℂ) * O5_3 a b c d ab bb cb db + ((245 : ℂ) / (16 : ℂ)) * O5_4 a b c d ab bb cb db + ((193 : ℂ) / (16 : ℂ)) * O5_5 a b c d ab bb cb db + ((-735 : ℂ) / (16 : ℂ)) * O5_6 a b c d ab bb cb db + ((1142231 : ℂ) / (28408 : ℂ)) * O5_7 a b c d ab bb cb db + ((-780029 : ℂ) / (28408 : ℂ)) * O5_8 a b c d ab bb cb db + ((1041623 : ℂ) / (28408 : ℂ)) * O5_9 a b c d ab bb cb db + ((-123 : ℂ) / (16 : ℂ)) * O5_10 a b c d ab bb cb db + ((-480565 : ℂ) / (28408 : ℂ)) * O5_11 a b c d ab bb cb db + ((-80493 : ℂ) / (28408 : ℂ)) * O5_12 a b c d ab bb cb db + ((-991525 : ℂ) / (56816 : ℂ)) * O5_13 a b c d ab bb cb db + ((1865071 : ℂ) / (56816 : ℂ)) * O5_14 a b c d ab bb cb db + ((-51 : ℂ) / (8 : ℂ)) * O5_15 a b c d ab bb cb db + ((203265 : ℂ) / (7102 : ℂ)) * O5_16 a b c d ab bb cb db + ((-67755 : ℂ) / (7102 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B30_V3_a f5_B30_V3_0 f5_B30_V3_1 f5_B30_V3_2 f5_B30_V3_3 O5_0 O5_1 O5_2 O5_3 O5_4 O5_5 O5_6 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_16 O5_17
  ring

private noncomputable def F5BlockAlg_B30_V3_b (a b c d ab bb cb db : ℂ) : ℂ :=
  ((58007 : ℂ) / (56816 : ℂ)) * ((f5_B30_V3_2 a b c d ab bb cb db + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 a b c d ab bb cb db) * (f5_B30_V3_2 ab bb cb db a b c d + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 ab bb cb db a b c d) + (f5_B30_V3_2 a c b d ab cb bb db + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 a c b d ab cb bb db) * (f5_B30_V3_2 ab cb bb db a c b d + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 ab cb bb db a c b d) + (f5_B30_V3_2 a d b c ab db bb cb + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 a d b c ab db bb cb) * (f5_B30_V3_2 ab db bb cb a d b c + ((-13806 : ℂ) / (58007 : ℂ)) * f5_B30_V3_3 ab db bb cb a d b c)) +
  ((66818 : ℂ) / (58007 : ℂ)) * ((f5_B30_V3_3 a b c d ab bb cb db) * (f5_B30_V3_3 ab bb cb db a b c d) + (f5_B30_V3_3 a c b d ab cb bb db) * (f5_B30_V3_3 ab cb bb db a c b d) + (f5_B30_V3_3 a d b c ab db bb cb) * (f5_B30_V3_3 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B30_V3_b_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B30_V3_b a b c d ab bb cb db = ((58007 : ℂ) / (28408 : ℂ)) * O5_7 a b c d ab bb cb db + ((-58007 : ℂ) / (28408 : ℂ)) * O5_8 a b c d ab bb cb db + ((58007 : ℂ) / (56816 : ℂ)) * O5_9 a b c d ab bb cb db + ((-58007 : ℂ) / (56816 : ℂ)) * O5_11 a b c d ab bb cb db + ((58007 : ℂ) / (56816 : ℂ)) * O5_12 a b c d ab bb cb db + ((-6903 : ℂ) / (14204 : ℂ)) * O5_13 a b c d ab bb cb db + ((6903 : ℂ) / (14204 : ℂ)) * O5_14 a b c d ab bb cb db + ((51549 : ℂ) / (14204 : ℂ)) * O5_16 a b c d ab bb cb db + ((-17183 : ℂ) / (14204 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B30_V3_b f5_B30_V3_2 f5_B30_V3_3 O5_7 O5_8 O5_9 O5_11 O5_12 O5_13 O5_14 O5_16 O5_17
  ring

noncomputable def F5Block_B30_V3p (a b c d : ℂ) : ℝ :=
  ((175 : ℝ) / (16 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B30_V3p_0 a b c d ab bb cb db) 2 a b c d

private lemma F5Block_B30_V3p_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B30_V3p a b c d := by
  unfold F5Block_B30_V3p
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B30_V3p (a b c d ab bb cb db : ℂ) : ℂ :=
  ((175 : ℂ) / (16 : ℂ)) * ((f5_B30_V3p_0 a b c d ab bb cb db) * (f5_B30_V3p_0 ab bb cb db a b c d) + (f5_B30_V3p_0 a c b d ab cb bb db) * (f5_B30_V3p_0 ab cb bb db a c b d) + (f5_B30_V3p_0 a d b c ab db bb cb) * (f5_B30_V3p_0 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B30_V3p_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B30_V3p a b c d ab bb cb db = ((175 : ℂ) / (8 : ℂ)) * O5_7 a b c d ab bb cb db + ((-175 : ℂ) / (8 : ℂ)) * O5_8 a b c d ab bb cb db + ((-175 : ℂ) / (16 : ℂ)) * O5_9 a b c d ab bb cb db + ((175 : ℂ) / (16 : ℂ)) * O5_11 a b c d ab bb cb db + ((-175 : ℂ) / (16 : ℂ)) * O5_12 a b c d ab bb cb db := by
  unfold F5BlockAlg_B30_V3p f5_B30_V3p_0 O5_7 O5_8 O5_9 O5_11 O5_12
  ring

noncomputable def F5Block_B21_triv (a b c d : ℂ) : ℝ :=
  (47 : ℝ) * pairSq (fun a b c d ab bb cb db => f5_B21_triv_0 a b c d ab bb cb db + ((125 : ℂ) / (188 : ℂ)) * f5_B21_triv_1 a b c d ab bb cb db + ((-121 : ℂ) / (188 : ℂ)) * f5_B21_triv_2 a b c d ab bb cb db) 0 a b c d +
  ((543 : ℝ) / (752 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_triv_1 a b c d ab bb cb db + ((-103 : ℂ) / (543 : ℂ)) * f5_B21_triv_2 a b c d ab bb cb db) 0 a b c d +
  ((1639 : ℝ) / (2172 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_triv_2 a b c d ab bb cb db) 0 a b c d

private lemma F5Block_B21_triv_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B21_triv a b c d := by
  unfold F5Block_B21_triv
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B21_triv (a b c d ab bb cb db : ℂ) : ℂ :=
  (47 : ℂ) * ((f5_B21_triv_0 a b c d ab bb cb db + ((125 : ℂ) / (188 : ℂ)) * f5_B21_triv_1 a b c d ab bb cb db + ((-121 : ℂ) / (188 : ℂ)) * f5_B21_triv_2 a b c d ab bb cb db) * (f5_B21_triv_0 ab bb cb db a b c d + ((125 : ℂ) / (188 : ℂ)) * f5_B21_triv_1 ab bb cb db a b c d + ((-121 : ℂ) / (188 : ℂ)) * f5_B21_triv_2 ab bb cb db a b c d)) +
  ((543 : ℂ) / (752 : ℂ)) * ((f5_B21_triv_1 a b c d ab bb cb db + ((-103 : ℂ) / (543 : ℂ)) * f5_B21_triv_2 a b c d ab bb cb db) * (f5_B21_triv_1 ab bb cb db a b c d + ((-103 : ℂ) / (543 : ℂ)) * f5_B21_triv_2 ab bb cb db a b c d)) +
  ((1639 : ℂ) / (2172 : ℂ)) * ((f5_B21_triv_2 a b c d ab bb cb db) * (f5_B21_triv_2 ab bb cb db a b c d))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B21_triv_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B21_triv a b c d ab bb cb db = (423 : ℂ) * O5_0 a b c d ab bb cb db + ((-927 : ℂ) / (4 : ℂ)) * O5_1 a b c d ab bb cb db + ((-55 : ℂ) / (2 : ℂ)) * O5_2 a b c d ab bb cb db + (6 : ℂ) * O5_3 a b c d ab bb cb db + ((521 : ℂ) / (4 : ℂ)) * O5_4 a b c d ab bb cb db + (-4 : ℂ) * O5_5 a b c d ab bb cb db + (-30 : ℂ) * O5_6 a b c d ab bb cb db + ((-1123 : ℂ) / (4 : ℂ)) * O5_7 a b c d ab bb cb db + ((2179 : ℂ) / (4 : ℂ)) * O5_8 a b c d ab bb cb db + ((1079 : ℂ) / (4 : ℂ)) * O5_9 a b c d ab bb cb db + ((-347 : ℂ) / (2 : ℂ)) * O5_10 a b c d ab bb cb db + (-78 : ℂ) * O5_11 a b c d ab bb cb db + ((263 : ℂ) / (4 : ℂ)) * O5_12 a b c d ab bb cb db + ((-203 : ℂ) / (4 : ℂ)) * O5_13 a b c d ab bb cb db + ((59 : ℂ) / (2 : ℂ)) * O5_14 a b c d ab bb cb db + ((25 : ℂ) / (4 : ℂ)) * O5_15 a b c d ab bb cb db + ((2217 : ℂ) / (4 : ℂ)) * O5_16 a b c d ab bb cb db + ((253 : ℂ) / (4 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B21_triv f5_B21_triv_0 f5_B21_triv_1 f5_B21_triv_2 O5_0 O5_1 O5_2 O5_3 O5_4 O5_5 O5_6 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_16 O5_17
  ring

noncomputable def F5Block_B21_V2 (a b c d : ℂ) : ℝ :=
  ((5 : ℝ) / (4 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V2_0 a b c d ab bb cb db + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 a b c d ab bb cb db + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 a b c d ab bb cb db) 1 a b c d +
  ((4 : ℝ) / (5 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V2_1 a b c d ab bb cb db + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 a b c d ab bb cb db) 1 a b c d +
  ((51 : ℝ) / (64 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V2_2 a b c d ab bb cb db) 1 a b c d

private lemma F5Block_B21_V2_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B21_V2 a b c d := by
  unfold F5Block_B21_V2
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B21_V2 (a b c d ab bb cb db : ℂ) : ℂ :=
  ((5 : ℂ) / (4 : ℂ)) * ((f5_B21_V2_0 a b c d ab bb cb db + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 a b c d ab bb cb db + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 a b c d ab bb cb db) * (f5_B21_V2_0 ab bb cb db a b c d + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 ab bb cb db a b c d + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 ab bb cb db a b c d) + (f5_B21_V2_0 a c d b ab cb db bb + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 a c d b ab cb db bb + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 a c d b ab cb db bb) * (f5_B21_V2_0 ab cb db bb a c d b + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 ab cb db bb a c d b + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 ab cb db bb a c d b) + (f5_B21_V2_0 a d b c ab db bb cb + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 a d b c ab db bb cb + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 a d b c ab db bb cb) * (f5_B21_V2_0 ab db bb cb a d b c + ((-3 : ℂ) / (5 : ℂ)) * f5_B21_V2_1 ab db bb cb a d b c + ((3 : ℂ) / (5 : ℂ)) * f5_B21_V2_2 ab db bb cb a d b c)) +
  ((4 : ℂ) / (5 : ℂ)) * ((f5_B21_V2_1 a b c d ab bb cb db + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 a b c d ab bb cb db) * (f5_B21_V2_1 ab bb cb db a b c d + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 ab bb cb db a b c d) + (f5_B21_V2_1 a c d b ab cb db bb + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 a c d b ab cb db bb) * (f5_B21_V2_1 ab cb db bb a c d b + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 ab cb db bb a c d b) + (f5_B21_V2_1 a d b c ab db bb cb + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 a d b c ab db bb cb) * (f5_B21_V2_1 ab db bb cb a d b c + ((-1 : ℂ) / (16 : ℂ)) * f5_B21_V2_2 ab db bb cb a d b c)) +
  ((51 : ℂ) / (64 : ℂ)) * ((f5_B21_V2_2 a b c d ab bb cb db) * (f5_B21_V2_2 ab bb cb db a b c d) + (f5_B21_V2_2 a c d b ab cb db bb) * (f5_B21_V2_2 ab cb db bb a c d b) + (f5_B21_V2_2 a d b c ab db bb cb) * (f5_B21_V2_2 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B21_V2_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B21_V2 a b c d ab bb cb db = ((-9 : ℂ) / (2 : ℂ)) * O5_2 a b c d ab bb cb db + ((15 : ℂ) / (2 : ℂ)) * O5_3 a b c d ab bb cb db + ((9 : ℂ) / (2 : ℂ)) * O5_4 a b c d ab bb cb db + (-6 : ℂ) * O5_5 a b c d ab bb cb db + ((27 : ℂ) / (2 : ℂ)) * O5_6 a b c d ab bb cb db + (15 : ℂ) * O5_7 a b c d ab bb cb db + ((-3 : ℂ) / (2 : ℂ)) * O5_8 a b c d ab bb cb db + ((-15 : ℂ) / (2 : ℂ)) * O5_9 a b c d ab bb cb db + ((-21 : ℂ) / (4 : ℂ)) * O5_10 a b c d ab bb cb db + ((33 : ℂ) / (4 : ℂ)) * O5_11 a b c d ab bb cb db + (-3 : ℂ) * O5_12 a b c d ab bb cb db + ((-9 : ℂ) / (2 : ℂ)) * O5_13 a b c d ab bb cb db + (-15 : ℂ) * O5_14 a b c d ab bb cb db + ((21 : ℂ) / (2 : ℂ)) * O5_15 a b c d ab bb cb db + (21 : ℂ) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B21_V2 f5_B21_V2_0 f5_B21_V2_1 f5_B21_V2_2 O5_2 O5_3 O5_4 O5_5 O5_6 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_17
  ring

noncomputable def F5Block_B21_V3_rest (a b c d : ℂ) : ℝ :=
  ((37 : ℝ) / (2 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3_0 a b c d ab bb cb db + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 a b c d ab bb cb db + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 a b c d ab bb cb db + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 a b c d ab bb cb db + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) 2 a b c d +
  ((125 : ℝ) / (148 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3_1 a b c d ab bb cb db + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 a b c d ab bb cb db + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 a b c d ab bb cb db + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) 2 a b c d +
  ((241 : ℝ) / (40 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3_2 a b c d ab bb cb db + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 a b c d ab bb cb db + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) 2 a b c d +
  ((86809 : ℝ) / (24100 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3_3 a b c d ab bb cb db + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) 2 a b c d +
  ((533253 : ℝ) / (347236 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3_4 a b c d ab bb cb db + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) 2 a b c d +
  ((92449 : ℝ) / (152358 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3_5 a b c d ab bb cb db + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) 2 a b c d

private lemma F5Block_B21_V3_rest_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B21_V3_rest a b c d := by
  unfold F5Block_B21_V3_rest
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B21_V3_a (a b c d ab bb cb db : ℂ) : ℂ :=
  ((37 : ℂ) / (2 : ℂ)) * ((f5_B21_V3_0 a b c d ab bb cb db + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 a b c d ab bb cb db + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 a b c d ab bb cb db + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 a b c d ab bb cb db + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_0 ab bb cb db a b c d + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 ab bb cb db a b c d + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 ab bb cb db a b c d + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 ab bb cb db a b c d + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 ab bb cb db a b c d + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 ab bb cb db a b c d + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_0 a c b d ab cb bb db + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 a c b d ab cb bb db + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 a c b d ab cb bb db + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 a c b d ab cb bb db + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 a c b d ab cb bb db + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 a c b d ab cb bb db + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_0 ab cb bb db a c b d + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 ab cb bb db a c b d + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 ab cb bb db a c b d + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 ab cb bb db a c b d + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 ab cb bb db a c b d + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 ab cb bb db a c b d + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_0 a d b c ab db bb cb + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 a d b c ab db bb cb + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 a d b c ab db bb cb + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 a d b c ab db bb cb + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 a d b c ab db bb cb + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 a d b c ab db bb cb + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_0 ab db bb cb a d b c + ((-17 : ℂ) / (37 : ℂ)) * f5_B21_V3_1 ab db bb cb a d b c + ((151 : ℂ) / (74 : ℂ)) * f5_B21_V3_2 ab db bb cb a d b c + ((-82 : ℂ) / (37 : ℂ)) * f5_B21_V3_3 ab db bb cb a d b c + ((28 : ℂ) / (37 : ℂ)) * f5_B21_V3_4 ab db bb cb a d b c + ((-15 : ℂ) / (37 : ℂ)) * f5_B21_V3_5 ab db bb cb a d b c + ((-71 : ℂ) / (37 : ℂ)) * f5_B21_V3_6 ab db bb cb a d b c)) +
  ((125 : ℂ) / (148 : ℂ)) * ((f5_B21_V3_1 a b c d ab bb cb db + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 a b c d ab bb cb db + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 a b c d ab bb cb db + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_1 ab bb cb db a b c d + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 ab bb cb db a b c d + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 ab bb cb db a b c d + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 ab bb cb db a b c d + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 ab bb cb db a b c d + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_1 a c b d ab cb bb db + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 a c b d ab cb bb db + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 a c b d ab cb bb db + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 a c b d ab cb bb db + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 a c b d ab cb bb db + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_1 ab cb bb db a c b d + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 ab cb bb db a c b d + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 ab cb bb db a c b d + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 ab cb bb db a c b d + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 ab cb bb db a c b d + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_1 a d b c ab db bb cb + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 a d b c ab db bb cb + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 a d b c ab db bb cb + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 a d b c ab db bb cb + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 a d b c ab db bb cb + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_1 ab db bb cb a d b c + ((-12 : ℂ) / (25 : ℂ)) * f5_B21_V3_2 ab db bb cb a d b c + ((172 : ℂ) / (125 : ℂ)) * f5_B21_V3_3 ab db bb cb a d b c + ((27 : ℂ) / (125 : ℂ)) * f5_B21_V3_4 ab db bb cb a d b c + ((82 : ℂ) / (125 : ℂ)) * f5_B21_V3_5 ab db bb cb a d b c + ((102 : ℂ) / (125 : ℂ)) * f5_B21_V3_6 ab db bb cb a d b c)) +
  ((241 : ℂ) / (40 : ℂ)) * ((f5_B21_V3_2 a b c d ab bb cb db + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 a b c d ab bb cb db + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_2 ab bb cb db a b c d + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 ab bb cb db a b c d + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 ab bb cb db a b c d + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 ab bb cb db a b c d + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_2 a c b d ab cb bb db + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 a c b d ab cb bb db + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 a c b d ab cb bb db + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 a c b d ab cb bb db + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_2 ab cb bb db a c b d + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 ab cb bb db a c b d + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 ab cb bb db a c b d + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 ab cb bb db a c b d + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_2 a d b c ab db bb cb + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 a d b c ab db bb cb + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 a d b c ab db bb cb + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 a d b c ab db bb cb + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_2 ab db bb cb a d b c + ((-406 : ℂ) / (1205 : ℂ)) * f5_B21_V3_3 ab db bb cb a d b c + ((1054 : ℂ) / (1205 : ℂ)) * f5_B21_V3_4 ab db bb cb a d b c + ((514 : ℂ) / (1205 : ℂ)) * f5_B21_V3_5 ab db bb cb a d b c + ((-996 : ℂ) / (1205 : ℂ)) * f5_B21_V3_6 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B21_V3_a_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B21_V3_a a b c d ab bb cb db = ((2631729 : ℂ) / (12050 : ℂ)) * O5_0 a b c d ab bb cb db + ((254341 : ℂ) / (24100 : ℂ)) * O5_1 a b c d ab bb cb db + ((-245 : ℂ) / (4 : ℂ)) * O5_2 a b c d ab bb cb db + (9 : ℂ) * O5_3 a b c d ab bb cb db + ((301319 : ℂ) / (6025 : ℂ)) * O5_4 a b c d ab bb cb db + (-2 : ℂ) * O5_5 a b c d ab bb cb db + (-18 : ℂ) * O5_6 a b c d ab bb cb db + ((-208877 : ℂ) / (24100 : ℂ)) * O5_7 a b c d ab bb cb db + ((-83327 : ℂ) / (964 : ℂ)) * O5_8 a b c d ab bb cb db + ((-1712213 : ℂ) / (24100 : ℂ)) * O5_9 a b c d ab bb cb db + ((-40481 : ℂ) / (6025 : ℂ)) * O5_10 a b c d ab bb cb db + ((872221 : ℂ) / (24100 : ℂ)) * O5_11 a b c d ab bb cb db + ((919033 : ℂ) / (24100 : ℂ)) * O5_12 a b c d ab bb cb db + ((632599 : ℂ) / (24100 : ℂ)) * O5_13 a b c d ab bb cb db + ((-1103183 : ℂ) / (24100 : ℂ)) * O5_14 a b c d ab bb cb db + ((-343271 : ℂ) / (24100 : ℂ)) * O5_15 a b c d ab bb cb db + ((2235969 : ℂ) / (24100 : ℂ)) * O5_16 a b c d ab bb cb db + ((463241 : ℂ) / (24100 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B21_V3_a f5_B21_V3_0 f5_B21_V3_1 f5_B21_V3_2 f5_B21_V3_3 f5_B21_V3_4 f5_B21_V3_5 f5_B21_V3_6 O5_0 O5_1 O5_2 O5_3 O5_4 O5_5 O5_6 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_16 O5_17
  ring

private noncomputable def F5BlockAlg_B21_V3_b (a b c d ab bb cb db : ℂ) : ℂ :=
  ((86809 : ℂ) / (24100 : ℂ)) * ((f5_B21_V3_3 a b c d ab bb cb db + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 a b c d ab bb cb db + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_3 ab bb cb db a b c d + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 ab bb cb db a b c d + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 ab bb cb db a b c d + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_3 a c b d ab cb bb db + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 a c b d ab cb bb db + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 a c b d ab cb bb db + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_3 ab cb bb db a c b d + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 ab cb bb db a c b d + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 ab cb bb db a c b d + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_3 a d b c ab db bb cb + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 a d b c ab db bb cb + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 a d b c ab db bb cb + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_3 ab db bb cb a d b c + ((55469 : ℂ) / (86809 : ℂ)) * f5_B21_V3_4 ab db bb cb a d b c + ((53789 : ℂ) / (86809 : ℂ)) * f5_B21_V3_5 ab db bb cb a d b c + ((10799 : ℂ) / (86809 : ℂ)) * f5_B21_V3_6 ab db bb cb a d b c)) +
  ((533253 : ℂ) / (347236 : ℂ)) * ((f5_B21_V3_4 a b c d ab bb cb db + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 a b c d ab bb cb db + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_4 ab bb cb db a b c d + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 ab bb cb db a b c d + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_4 a c b d ab cb bb db + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 a c b d ab cb bb db + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_4 ab cb bb db a c b d + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 ab cb bb db a c b d + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_4 a d b c ab db bb cb + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 a d b c ab db bb cb + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_4 ab db bb cb a d b c + ((31346 : ℂ) / (76179 : ℂ)) * f5_B21_V3_5 ab db bb cb a d b c + ((-1111 : ℂ) / (7959 : ℂ)) * f5_B21_V3_6 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B21_V3_b_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B21_V3_b a b c d ab bb cb db = ((8215913 : ℂ) / (31968650 : ℂ)) * O5_0 a b c d ab bb cb db + ((38866664 : ℂ) / (47952975 : ℂ)) * O5_1 a b c d ab bb cb db + ((2102597 : ℂ) / (6850425 : ℂ)) * O5_4 a b c d ab bb cb db + ((70176514 : ℂ) / (15984325 : ℂ)) * O5_7 a b c d ab bb cb db + ((-21417847 : ℂ) / (3836238 : ℂ)) * O5_8 a b c d ab bb cb db + ((702082817 : ℂ) / (191811900 : ℂ)) * O5_9 a b c d ab bb cb db + ((-537647309 : ℂ) / (191811900 : ℂ)) * O5_10 a b c d ab bb cb db + ((2580137 : ℂ) / (6850425 : ℂ)) * O5_11 a b c d ab bb cb db + ((10573143193 : ℂ) / (1835913900 : ℂ)) * O5_12 a b c d ab bb cb db + ((160677431 : ℂ) / (13700850 : ℂ)) * O5_13 a b c d ab bb cb db + ((-1138697164 : ℂ) / (152992825 : ℂ)) * O5_14 a b c d ab bb cb db + ((-36227 : ℂ) / (12050 : ℂ)) * O5_15 a b c d ab bb cb db + ((66992087803 : ℂ) / (2141899550 : ℂ)) * O5_16 a b c d ab bb cb db + ((-2229185047 : ℂ) / (95905950 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B21_V3_b f5_B21_V3_3 f5_B21_V3_4 f5_B21_V3_5 f5_B21_V3_6 O5_0 O5_1 O5_4 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_16 O5_17
  ring

private noncomputable def F5BlockAlg_B21_V3_c (a b c d ab bb cb db : ℂ) : ℂ :=
  ((92449 : ℂ) / (152358 : ℂ)) * ((f5_B21_V3_5 a b c d ab bb cb db + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_5 ab bb cb db a b c d + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_5 a c b d ab cb bb db + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_5 ab cb bb db a c b d + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_5 a d b c ab db bb cb + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_5 ab db bb cb a d b c + ((-24254 : ℂ) / (92449 : ℂ)) * f5_B21_V3_6 ab db bb cb a d b c)) +
  ((105821 : ℂ) / (184898 : ℂ)) * ((f5_B21_V3_6 a b c d ab bb cb db) * (f5_B21_V3_6 ab bb cb db a b c d) + (f5_B21_V3_6 a c b d ab cb bb db) * (f5_B21_V3_6 ab cb bb db a c b d) + (f5_B21_V3_6 a d b c ab db bb cb) * (f5_B21_V3_6 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B21_V3_c_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B21_V3_c a b c d ab bb cb db = ((9775 : ℂ) / (5306 : ℂ)) * O5_0 a b c d ab bb cb db + ((-9775 : ℂ) / (15918 : ℂ)) * O5_1 a b c d ab bb cb db + ((-362 : ℂ) / (1137 : ℂ)) * O5_4 a b c d ab bb cb db + ((29325 : ℂ) / (5306 : ℂ)) * O5_7 a b c d ab bb cb db + ((-9775 : ℂ) / (7959 : ℂ)) * O5_8 a b c d ab bb cb db + ((-9775 : ℂ) / (15918 : ℂ)) * O5_9 a b c d ab bb cb db + ((-9775 : ℂ) / (7959 : ℂ)) * O5_10 a b c d ab bb cb db + ((-362 : ℂ) / (1137 : ℂ)) * O5_11 a b c d ab bb cb db + ((92449 : ℂ) / (152358 : ℂ)) * O5_12 a b c d ab bb cb db + ((1448 : ℂ) / (1137 : ℂ)) * O5_13 a b c d ab bb cb db + ((-38901 : ℂ) / (25393 : ℂ)) * O5_14 a b c d ab bb cb db + ((2611918 : ℂ) / (177751 : ℂ)) * O5_16 a b c d ab bb cb db + ((-9775 : ℂ) / (7959 : ℂ)) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B21_V3_c f5_B21_V3_5 f5_B21_V3_6 O5_0 O5_1 O5_4 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_16 O5_17
  ring

noncomputable def F5Block_B21_V3p (a b c d : ℂ) : ℝ :=
  ((35 : ℝ) / (2 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3p_0 a b c d ab bb cb db + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 a b c d ab bb cb db + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 a b c d ab bb cb db) 2 a b c d +
  ((37 : ℝ) / (7 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3p_1 a b c d ab bb cb db + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 a b c d ab bb cb db) 2 a b c d +
  ((731 : ℝ) / (1480 : ℝ)) * pairSq (fun a b c d ab bb cb db => f5_B21_V3p_2 a b c d ab bb cb db) 2 a b c d

private lemma F5Block_B21_V3p_nonneg (a b c d : ℂ) : 0 ≤ F5Block_B21_V3p a b c d := by
  unfold F5Block_B21_V3p
  have h : ∀ f m, 0 ≤ pairSq f m a b c d := fun f m => pairSq_nonneg f m a b c d
  repeat (first | apply add_nonneg | exact mul_nonneg (by norm_num) (h _ _))

private noncomputable def F5BlockAlg_B21_V3p (a b c d ab bb cb db : ℂ) : ℂ :=
  ((35 : ℂ) / (2 : ℂ)) * ((f5_B21_V3p_0 a b c d ab bb cb db + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 a b c d ab bb cb db + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 a b c d ab bb cb db) * (f5_B21_V3p_0 ab bb cb db a b c d + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 ab bb cb db a b c d + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 ab bb cb db a b c d) + (f5_B21_V3p_0 a c b d ab cb bb db + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 a c b d ab cb bb db + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 a c b d ab cb bb db) * (f5_B21_V3p_0 ab cb bb db a c b d + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 ab cb bb db a c b d + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 ab cb bb db a c b d) + (f5_B21_V3p_0 a d b c ab db bb cb + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 a d b c ab db bb cb + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 a d b c ab db bb cb) * (f5_B21_V3p_0 ab db bb cb a d b c + ((18 : ℂ) / (7 : ℂ)) * f5_B21_V3p_1 ab db bb cb a d b c + ((-33 : ℂ) / (70 : ℂ)) * f5_B21_V3p_2 ab db bb cb a d b c)) +
  ((37 : ℂ) / (7 : ℂ)) * ((f5_B21_V3p_1 a b c d ab bb cb db + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 a b c d ab bb cb db) * (f5_B21_V3p_1 ab bb cb db a b c d + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 ab bb cb db a b c d) + (f5_B21_V3p_1 a c b d ab cb bb db + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 a c b d ab cb bb db) * (f5_B21_V3p_1 ab cb bb db a c b d + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 ab cb bb db a c b d) + (f5_B21_V3p_1 a d b c ab db bb cb + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 a d b c ab db bb cb) * (f5_B21_V3p_1 ab db bb cb a d b c + ((-11 : ℂ) / (74 : ℂ)) * f5_B21_V3p_2 ab db bb cb a d b c)) +
  ((731 : ℂ) / (1480 : ℂ)) * ((f5_B21_V3p_2 a b c d ab bb cb db) * (f5_B21_V3p_2 ab bb cb db a b c d) + (f5_B21_V3p_2 a c b d ab cb bb db) * (f5_B21_V3p_2 ab cb bb db a c b d) + (f5_B21_V3p_2 a d b c ab db bb cb) * (f5_B21_V3p_2 ab db bb cb a d b c))

set_option maxHeartbeats 1600000 in
private lemma F5BlockAlg_B21_V3p_eq (a b c d ab bb cb db : ℂ) :
    F5BlockAlg_B21_V3p a b c d ab bb cb db = (90 : ℂ) * O5_2 a b c d ab bb cb db + (-35 : ℂ) * O5_3 a b c d ab bb cb db + (-90 : ℂ) * O5_4 a b c d ab bb cb db + ((103 : ℂ) / (4 : ℂ)) * O5_5 a b c d ab bb cb db + ((-99 : ℂ) / (2 : ℂ)) * O5_6 a b c d ab bb cb db + (277 : ℂ) * O5_7 a b c d ab bb cb db + (-422 : ℂ) * O5_8 a b c d ab bb cb db + ((-277 : ℂ) / (2 : ℂ)) * O5_9 a b c d ab bb cb db + ((719 : ℂ) / (4 : ℂ)) * O5_10 a b c d ab bb cb db + (23 : ℂ) * O5_11 a b c d ab bb cb db + (-112 : ℂ) * O5_12 a b c d ab bb cb db + ((33 : ℂ) / (2 : ℂ)) * O5_13 a b c d ab bb cb db + ((139 : ℂ) / (2 : ℂ)) * O5_14 a b c d ab bb cb db + ((-33 : ℂ) / (2 : ℂ)) * O5_15 a b c d ab bb cb db + (-699 : ℂ) * O5_16 a b c d ab bb cb db + (-106 : ℂ) * O5_17 a b c d ab bb cb db := by
  unfold F5BlockAlg_B21_V3p f5_B21_V3p_0 f5_B21_V3p_1 f5_B21_V3p_2 O5_2 O5_3 O5_4 O5_5 O5_6 O5_7 O5_8 O5_9 O5_10 O5_11 O5_12 O5_13 O5_14 O5_15 O5_16 O5_17
  ring

set_option maxHeartbeats 800000 in
private lemma F5_lhs_eq (a b c d ab bb cb db : ℂ) :
    P5 a b c d * P5 ab bb cb db + P5 b a c d * P5 bb ab cb db +
    P5 c b a d * P5 cb bb ab db + P5 d b c a * P5 db bb cb ab -
    144 * ((a * ab) ^ 3 + (b * bb) ^ 3 + (c * cb) ^ 3 + (d * db) ^ 3) =
    (756 : ℂ) * O5_0 a b c d ab bb cb db + (-300 : ℂ) * O5_1 a b c d ab bb cb db + (150 : ℂ) * O5_4 a b c d ab bb cb db + (-90 : ℂ) * O5_6 a b c d ab bb cb db + (100 : ℂ) * O5_7 a b c d ab bb cb db + (100 : ℂ) * O5_9 a b c d ab bb cb db + (-50 : ℂ) * O5_10 a b c d ab bb cb db + (-50 : ℂ) * O5_13 a b c d ab bb cb db + (30 : ℂ) * O5_14 a b c d ab bb cb db + (84 : ℂ) * O5_16 a b c d ab bb cb db + (20 : ℂ) * O5_17 a b c d ab bb cb db := by
  unfold P5 O5_0 O5_1 O5_4 O5_6 O5_7 O5_9 O5_10 O5_13 O5_14 O5_16 O5_17
  ring

private lemma F5_poly_identity (a b c d ab bb cb db : ℂ) :
    P5 a b c d * P5 ab bb cb db + P5 b a c d * P5 bb ab cb db +
    P5 c b a d * P5 cb bb ab db + P5 d b c a * P5 db bb cb ab -
    144 * ((a * ab) ^ 3 + (b * bb) ^ 3 + (c * cb) ^ 3 + (d * db) ^ 3) =
    F5BlockAlg_B30_triv a b c d ab bb cb db +
    F5BlockAlg_B30_V2 a b c d ab bb cb db +
    F5BlockAlg_B30_V3_a a b c d ab bb cb db +
    F5BlockAlg_B30_V3_b a b c d ab bb cb db +
    F5BlockAlg_B30_V3p a b c d ab bb cb db +
    F5BlockAlg_B21_triv a b c d ab bb cb db +
    F5BlockAlg_B21_V2 a b c d ab bb cb db +
    F5BlockAlg_B21_V3_a a b c d ab bb cb db +
    F5BlockAlg_B21_V3_b a b c d ab bb cb db +
    F5BlockAlg_B21_V3_c a b c d ab bb cb db +
    F5BlockAlg_B21_V3p a b c d ab bb cb db := by
  rw [F5_lhs_eq, F5BlockAlg_B30_triv_eq, F5BlockAlg_B30_V2_eq, F5BlockAlg_B30_V3_a_eq, F5BlockAlg_B30_V3_b_eq, F5BlockAlg_B30_V3p_eq, F5BlockAlg_B21_triv_eq, F5BlockAlg_B21_V2_eq, F5BlockAlg_B21_V3_a_eq, F5BlockAlg_B21_V3_b_eq, F5BlockAlg_B21_V3_c_eq, F5BlockAlg_B21_V3p_eq]
  ring

/-- Nonnegative residual part of the degree-5 (`k = 3`) `S_4`-symmetric SOS certificate
    (all 8 blocks except the final Hadamard uniqueness square). -/
noncomputable def F5SosRest (a b c d : ℂ) : ℝ :=
  F5Block_B30_triv a b c d + F5Block_B30_V2 a b c d + F5Block_B30_V3 a b c d +
  F5Block_B30_V3p a b c d + F5Block_B21_triv a b c d + F5Block_B21_V2 a b c d +
  F5Block_B21_V3_rest a b c d + F5Block_B21_V3p a b c d

lemma F5SosRest_nonneg (a b c d : ℂ) : 0 ≤ F5SosRest a b c d := by
  unfold F5SosRest
  have h1 := F5Block_B30_triv_nonneg a b c d
  have h2 := F5Block_B30_V2_nonneg a b c d
  have h3 := F5Block_B30_V3_nonneg a b c d
  have h4 := F5Block_B30_V3p_nonneg a b c d
  have h5 := F5Block_B21_triv_nonneg a b c d
  have h6 := F5Block_B21_V2_nonneg a b c d
  have h7 := F5Block_B21_V3_rest_nonneg a b c d
  have h8 := F5Block_B21_V3p_nonneg a b c d
  linarith

private lemma f5_conj_swap (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)
    (hreal : ∀ a b c d, starRingEnd ℂ (f a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d)) =
      f (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) a b c d)
    (m : ℕ) (a b c d : ℂ) :
    ((pairSq f m a b c d : ℝ) : ℂ) =
      let ab := starRingEnd ℂ a; let bb := starRingEnd ℂ b
      let cb := starRingEnd ℂ c; let db := starRingEnd ℂ d
      if m = 0 then f a b c d ab bb cb db * f ab bb cb db a b c d
      else if m = 1 then
        f a b c d ab bb cb db * f ab bb cb db a b c d +
        f a c d b ab cb db bb * f ab cb db bb a c d b +
        f a d b c ab db bb cb * f ab db bb cb a d b c
      else
        f a b c d ab bb cb db * f ab bb cb db a b c d +
        f a c b d ab cb bb db * f ab cb bb db a c b d +
        f a d b c ab db bb cb * f ab db bb cb a d b c := by
  unfold pairSq
  dsimp only
  split_ifs <;> push_cast <;> simp only [ofReal_norm_pow_two_eq_mul_conj, hreal]

private lemma f5_conj_0 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_triv_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_triv_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_triv_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_1 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_triv_1 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_triv_1 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_triv_1; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_2 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_V2_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_V2_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_V2_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_3 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_V3_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_V3_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_V3_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_4 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_V3_1 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_V3_1 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_V3_1; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_5 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_V3_2 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_V3_2 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_V3_2; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_6 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_V3_3 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_V3_3 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_V3_3; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_7 (x y z t : ℂ) : starRingEnd ℂ (f5_B30_V3p_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B30_V3p_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B30_V3p_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
private lemma f5_conj_8 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_triv_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_triv_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_triv_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_9 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_triv_1 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_triv_1 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_triv_1; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_10 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_triv_2 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_triv_2 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_triv_2; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_11 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V2_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V2_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V2_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_12 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V2_1 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V2_1 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V2_1; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_13 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V2_2 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V2_2 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V2_2; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_14 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_15 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_1 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_1 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_1; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_16 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_2 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_2 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_2; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_17 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_3 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_3 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_3; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_18 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_4 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_4 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_4; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_19 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_5 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_5 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_5; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_20 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3_6 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3_6 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3_6; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_21 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3p_0 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3p_0 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3p_0; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_22 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3p_1 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3p_1 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3p_1; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]
private lemma f5_conj_23 (x y z t : ℂ) : starRingEnd ℂ (f5_B21_V3p_2 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t)) = f5_B21_V3p_2 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) x y z t := by
  unfold f5_B21_V3p_2; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, starRingEnd_self_apply]

private lemma F5Block_B30_triv_cast (a b c d : ℂ) :
    ((F5Block_B30_triv a b c d : ℝ) : ℂ) = F5BlockAlg_B30_triv a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B30_triv F5BlockAlg_B30_triv pairSq; dsimp only
  simp only [↓reduceIte]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_add, map_mul, map_div₀, map_neg, map_ofNat, f5_conj_0, f5_conj_1]

private lemma F5Block_B30_V2_cast (a b c d : ℂ) :
    ((F5Block_B30_V2 a b c d : ℝ) : ℂ) = F5BlockAlg_B30_V2 a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B30_V2 F5BlockAlg_B30_V2 pairSq; dsimp only
  simp only [one_ne_zero, ↓reduceIte]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, f5_conj_2]

private lemma F5Block_B30_V3_cast (a b c d : ℂ) :
    ((F5Block_B30_V3 a b c d : ℝ) : ℂ) =
      F5BlockAlg_B30_V3_a a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) +
      F5BlockAlg_B30_V3_b a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B30_V3 F5BlockAlg_B30_V3_a F5BlockAlg_B30_V3_b pairSq; dsimp only
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_add, map_mul, map_div₀, map_neg, map_ofNat,
    f5_conj_3, f5_conj_4, f5_conj_5, f5_conj_6]; ring

private lemma F5Block_B30_V3p_cast (a b c d : ℂ) :
    ((F5Block_B30_V3p a b c d : ℝ) : ℂ) = F5BlockAlg_B30_V3p a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B30_V3p F5BlockAlg_B30_V3p pairSq; dsimp only
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, f5_conj_7]

private lemma F5Block_B21_triv_cast (a b c d : ℂ) :
    ((F5Block_B21_triv a b c d : ℝ) : ℂ) = F5BlockAlg_B21_triv a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B21_triv F5BlockAlg_B21_triv pairSq; dsimp only
  simp only [↓reduceIte]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_add, map_mul, map_div₀, map_neg, map_ofNat, f5_conj_8, f5_conj_9, f5_conj_10]

private lemma F5Block_B21_V2_cast (a b c d : ℂ) :
    ((F5Block_B21_V2 a b c d : ℝ) : ℂ) = F5BlockAlg_B21_V2 a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B21_V2 F5BlockAlg_B21_V2 pairSq; dsimp only
  simp only [one_ne_zero, ↓reduceIte]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, f5_conj_11, f5_conj_12, f5_conj_13]

private lemma F5Block_B21_V3_cast (a b c d : ℂ) :
    ((F5Block_B21_V3_rest a b c d + ((105821 : ℝ) / (184898 : ℝ)) * pairSq f5_B21_V3_6 2 a b c d : ℝ) : ℂ) =
      F5BlockAlg_B21_V3_a a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) +
      F5BlockAlg_B21_V3_b a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) +
      F5BlockAlg_B21_V3_c a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B21_V3_rest F5BlockAlg_B21_V3_a F5BlockAlg_B21_V3_b F5BlockAlg_B21_V3_c pairSq; dsimp only
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_add, map_mul, map_div₀, map_neg, map_ofNat,
    f5_conj_14, f5_conj_15, f5_conj_16, f5_conj_17, f5_conj_18, f5_conj_19, f5_conj_20]; ring

private lemma F5Block_B21_V3p_cast (a b c d : ℂ) :
    ((F5Block_B21_V3p a b c d : ℝ) : ℂ) = F5BlockAlg_B21_V3p a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  unfold F5Block_B21_V3p F5BlockAlg_B21_V3p pairSq; dsimp only
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]; push_cast
  simp only [ofReal_norm_pow_two_eq_mul_conj, map_add, map_mul, map_div₀, map_neg, map_ofNat, f5_conj_21, f5_conj_22, f5_conj_23]

/-- **EXACT GLOBAL DEGREE-5 (`k = 3`) PURE DEGREE-6 POLYNOMIAL SOS IDENTITY**:
    For ALL `a, b, c, d : ℂ`:
      `‖P5 a b c d‖^2 + ‖P5 b a c d‖^2 + ‖P5 c b a d‖^2 + ‖P5 d b c a‖^2`
        `- 144 * (‖a‖^6 + ‖b‖^6 + ‖c‖^6 + ‖d‖^6)`
      `= F5SosRest a b c d + (105821 / 184898) * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2)^2 *`
        `(‖a + b - c - d‖^2 + ‖a + c - b - d‖^2 + ‖a + d - b - c‖^2)`. -/
theorem F5_exact_sos (a b c d : ℂ) :
    ‖P5 a b c d‖ ^ 2 + ‖P5 b a c d‖ ^ 2 + ‖P5 c b a d‖ ^ 2 + ‖P5 d b c a‖ ^ 2 -
      144 * (‖a‖ ^ 6 + ‖b‖ ^ 6 + ‖c‖ ^ 6 + ‖d‖ ^ 6) =
    F5SosRest a b c d +
      ((105821 : ℝ) / (184898 : ℝ)) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) ^ 2 *
        (‖a + b - c - d‖ ^ 2 + ‖a + c - b - d‖ ^ 2 + ‖a + d - b - c‖ ^ 2) := by
  have huniq_eq : (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) ^ 2 *
      (‖a + b - c - d‖ ^ 2 + ‖a + c - b - d‖ ^ 2 + ‖a + d - b - c‖ ^ 2) =
      pairSq f5_B21_V3_6 2 a b c d := by
    unfold pairSq
    dsimp only
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega]
    have hfac : ∀ x y z t : ℂ,
        f5_B21_V3_6 x y z t (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) =
        ((‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖t‖ ^ 2 : ℝ) : ℂ) * (x + y - z - t) := by
      intro x y z t
      unfold f5_B21_V3_6
      push_cast
      simp only [ofReal_norm_pow_two_eq_mul_conj]
      ring
    rw [hfac a b c d, hfac a c b d, hfac a d b c]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖c‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖d‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2), mul_pow]
    ring
  rw [mul_assoc, huniq_eq]
  apply Complex.ofReal_injective
  push_cast
  have h6 : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 6) = (z * starRingEnd ℂ z) ^ 3 := fun z => by
    calc ((‖z‖ : ℂ) ^ 6) = ((‖z‖ : ℂ) ^ 2) ^ 3 := by ring
      _ = (z * starRingEnd ℂ z) ^ 3 := by rw [ofReal_norm_pow_two_eq_mul_conj]
  have hP5c : ∀ x y z t : ℂ, starRingEnd ℂ (P5 x y z t) =
      P5 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ z) (starRingEnd ℂ t) := by
    intro x y z t; unfold P5
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  rw [ofReal_norm_pow_two_eq_mul_conj (P5 a b c d), ofReal_norm_pow_two_eq_mul_conj (P5 b a c d),
      ofReal_norm_pow_two_eq_mul_conj (P5 c b a d), ofReal_norm_pow_two_eq_mul_conj (P5 d b c a),
      hP5c, hP5c, hP5c, hP5c, h6 a, h6 b, h6 c, h6 d]
  rw [F5_poly_identity a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d)]
  have h1 := F5Block_B30_triv_cast a b c d
  have h2 := F5Block_B30_V2_cast a b c d
  have h3 := F5Block_B30_V3_cast a b c d
  have h4 := F5Block_B30_V3p_cast a b c d
  have h5 := F5Block_B21_triv_cast a b c d
  have h6' := F5Block_B21_V2_cast a b c d
  have h7 := F5Block_B21_V3_cast a b c d
  have h8 := F5Block_B21_V3p_cast a b c d
  unfold F5SosRest
  push_cast at h7 ⊢
  linear_combination -h1 - h2 - h3 - h4 - h5 - h6' - h7 - h8

private lemma five_mul_quotient_eq_P5_0 (w : Fin 4 → ℂ) (hw0 : w 0 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 0 = P5 (w 0) (w 1) (w 2) (w 3) / (12 * w 0 ^ 3) := by
  unfold dualSmaleQuotient P5; simp [Finset.sum_range_succ, elemSym]; field_simp [hw0]; ring

private lemma five_mul_quotient_eq_P5_1 (w : Fin 4 → ℂ) (hw1 : w 1 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 1 = P5 (w 1) (w 0) (w 2) (w 3) / (12 * w 1 ^ 3) := by
  unfold dualSmaleQuotient P5; simp [Finset.sum_range_succ, elemSym]; field_simp [hw1]; ring

private lemma five_mul_quotient_eq_P5_2 (w : Fin 4 → ℂ) (hw2 : w 2 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 2 = P5 (w 2) (w 1) (w 0) (w 3) / (12 * w 2 ^ 3) := by
  unfold dualSmaleQuotient P5; simp [Finset.sum_range_succ, elemSym]; field_simp [hw2]; ring

private lemma five_mul_quotient_eq_P5_3 (w : Fin 4 → ℂ) (hw3 : w 3 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 3 = P5 (w 3) (w 1) (w 2) (w 0) / (12 * w 3 ^ 3) := by
  unfold dualSmaleQuotient P5; simp [Finset.sum_range_succ, elemSym]; field_simp [hw3]; ring

/-- **UNCONDITIONAL GLOBAL WEIGHTED-`L^2` DUAL SMALE INEQUALITY FOR DEGREE `n = 5` (`k = 3`)**:
    For ALL nonzero `w : Fin 4 → ℂ`:
      `1 ≤ Φ^{(3)}_{5,2}(w)`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3`. -/
theorem degree5_weighted_L2_global (w : Fin 4 → ℂ) (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiWeighted 5 2 3 w ∧ (phiWeighted 5 2 3 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3) := by
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3
  have hq0 := five_mul_quotient_eq_P5_0 w hw0
  have hq1 := five_mul_quotient_eq_P5_1 w hw1
  have hq2 := five_mul_quotient_eq_P5_2 w hw2
  have hq3 := five_mul_quotient_eq_P5_3 w hw3
  set a := w 0; set b := w 1; set c := w 2; set d := w 3
  have hden_pos : 0 < ‖a‖ ^ 6 + ‖b‖ ^ 6 + ‖c‖ ^ 6 + ‖d‖ ^ 6 := by
    have := norm_pos_iff.mpr hw0; positivity
  have hS_pos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    have := norm_pos_iff.mpr hw0; positivity
  have hphi : 144 * (‖a‖ ^ 6 + ‖b‖ ^ 6 + ‖c‖ ^ 6 + ‖d‖ ^ 6) * (phiWeighted 5 2 3 w - 1) =
      F5SosRest a b c d +
        ((105821 : ℝ) / (184898 : ℝ)) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) ^ 2 *
          (‖a + b - c - d‖ ^ 2 + ‖a + c - b - d‖ ^ 2 + ‖a + d - b - c‖ ^ 2) := by
    rw [← F5_exact_sos a b c d]
    unfold phiWeighted
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have h5 : ((5 : ℕ) : ℂ) = 5 := by norm_num
    have h6r : (2 * (3 : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
    simp only [h5, h6r, Real.rpow_natCast, Real.rpow_two, hq0, hq1, hq2, hq3, norm_div, norm_mul,
      norm_pow, Complex.norm_ofNat, div_pow, mul_pow]
    have h0 : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have h1 : ‖w 1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
    have h2 : ‖w 2‖ ≠ 0 := norm_ne_zero_iff.mpr hw2
    have h3 : ‖w 3‖ ≠ 0 := norm_ne_zero_iff.mpr hw3
    have hd : ‖w 0‖ ^ 6 + ‖w 1‖ ^ 6 + ‖w 2‖ ^ 6 + ‖w 3‖ ^ 6 ≠ 0 := ne_of_gt hden_pos
    dsimp only [a, b, c, d]
    field_simp [h0, h1, h2, h3, hd]
    ring
  have hrest_nn : 0 ≤ F5SosRest a b c d := F5SosRest_nonneg a b c d
  have hge : 1 ≤ phiWeighted 5 2 3 w := by
    have hnn : 0 ≤ 144 * (‖a‖ ^ 6 + ‖b‖ ^ 6 + ‖c‖ ^ 6 + ‖d‖ ^ 6) * (phiWeighted 5 2 3 w - 1) := by
      rw [hphi]; positivity
    nlinarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have h0 : F5SosRest a b c d +
        ((105821 : ℝ) / (184898 : ℝ)) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) ^ 2 *
          (‖a + b - c - d‖ ^ 2 + ‖a + c - b - d‖ ^ 2 + ‖a + d - b - c‖ ^ 2) = 0 := by
      rw [← hphi, heq]; ring
    have hS2_pos : 0 < ((105821 : ℝ) / (184898 : ℝ)) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) ^ 2 := by positivity
    have hhad_nn : 0 ≤ ‖a + b - c - d‖ ^ 2 + ‖a + c - b - d‖ ^ 2 + ‖a + d - b - c‖ ^ 2 := by positivity
    have hhad0 : ‖a + b - c - d‖ ^ 2 + ‖a + c - b - d‖ ^ 2 + ‖a + d - b - c‖ ^ 2 = 0 := by nlinarith
    have he1 : a + b - c - d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a + b - c - d‖, sq_nonneg ‖a + c - b - d‖, sq_nonneg ‖a + d - b - c‖]))
    have he2 : a + c - b - d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a + b - c - d‖, sq_nonneg ‖a + c - b - d‖, sq_nonneg ‖a + d - b - c‖]))
    have he3 : a + d - b - c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖a + b - c - d‖, sq_nonneg ‖a + c - b - d‖, sq_nonneg ‖a + d - b - c‖]))
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (he2 + he3) / 2
    · linear_combination (he1 - he2) / 2
    · linear_combination (he2 - he3) / 2
  · rintro ⟨h01, h12, h23⟩
    have h02 : a = c := h01.trans h12
    have h03 : a = d := h02.trans h23
    have hPeq : P5 a b c d = 12 * a ^ 3 ∧ P5 b a c d = 12 * a ^ 3 ∧
        P5 c b a d = 12 * a ^ 3 ∧ P5 d b c a = 12 * a ^ 3 := by
      unfold P5; rw [← h01, ← h02, ← h03]; refine ⟨by ring, by ring, by ring, by ring⟩
    have hraw : 144 * (‖a‖ ^ 6 + ‖b‖ ^ 6 + ‖c‖ ^ 6 + ‖d‖ ^ 6) * (phiWeighted 5 2 3 w - 1) = 0 := by
      rw [hphi, ← F5_exact_sos a b c d, hPeq.1, hPeq.2.1, hPeq.2.2.1, hPeq.2.2.2, ← h01, ← h02, ← h03]
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_pow]
      ring
    nlinarith

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global Weighted-`L^2` Dual Smale for ALL Complex Quintics)**:
    For EVERY normalized quintic polynomial `P : ℂ[X]` (`P.natDegree = 5`, `P(0) = 0`, `P'(0) = 1`):
      1. `1 ≤ polyPhiWeighted 5 2 3 P`, and
      2. `polyPhiWeighted 5 2 3 P = 1` iff `P` is the unique extremal quintic
         `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z)^5) / (5 * c)`. -/
theorem degree5_weighted_L2_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 5) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiWeighted 5 2 3 P ∧
      (polyPhiWeighted 5 2 3 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 5) / (5 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 5) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiWeighted_eq_phiWeighted (n := 5) 2 3 P w hw hP hroots]
  have hmain := degree5_weighted_L2_global w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · rintro ⟨h01, h12, h23⟩
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 4 => w 0 := by
      ext i; fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
    rw [hP, hw_const]; simpa using polyFromInvCrits_const_eval (n := 5) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 5 w = polyFromInvCrits 5 (fun _ => c) := by
      rw [← hP]; apply Polynomial.funext; intro z; rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 5) (by omega) c hc z).symm
    have hwc := invCrits_eq_const_of_poly_eq (n := 5) (by omega) w hw c hPeq
    exact ⟨by rw [hwc 0, hwc 1], by rw [hwc 1, hwc 2], by rw [hwc 2, hwc 3]⟩

/-- **UNCONDITIONAL CLASSICAL DUAL SMALE MEAN VALUE THEOREM FOR ALL COMPLEX QUINTICS (`n = 5`)**:
    For EVERY normalized quintic polynomial `P : ℂ[X]` (`P.natDegree = 5`, `P(0) = 0`, `P'(0) = 1`),
    there exists a critical point `ζ : ℂ` (`P'(ζ) = 0`) such that `‖5 * P(ζ) / ζ‖ ≥ 1`! -/
theorem degree5_classical_dual_smale (P : ℂ[X])
    (hdeg : P.natDegree = 5) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 ≤ ‖(5 : ℂ) * (P.eval ζ / ζ)‖ :=
  classical_dual_smale_of_polyPhiWeighted_ge_one (n := 5) (by omega) (by norm_num) 3 P hdeg hP0 hP'0
    (degree5_weighted_L2_global_polynomial P hdeg hP0 hP'0).1

end DualSmaleLp
