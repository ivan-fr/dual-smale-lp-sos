/-
  DualSmaleLp/Degree6L2Global.lean

  **Unconditional Pure Algebraic Sum-of-Squares Proof of the Global Weighted L^2
  Dual Smale Inequality and the Classical Dual Smale Mean Value Conjecture in Degree 6**,
  with strict uniqueness of the extremal sextic `P_6(z) = (1 - (1 - c*z)^6) / (6*c)`.

  Main results (100% pure algebraic SOS over ALL `w : Fin 5 → ℂ`, zero case splits,
  zero numerical interval arithmetic, zero analytic approximations):
  1. Exact 36-square rational formal multisymmetric power-sum SOS identity (`H6_exact_sos`):
       `∑ j : Fin 5, ‖P6 w j‖^2 - 100 * ∑ j : Fin 5, ‖w j‖^8`
         `= deg6GlobalSosRest w + (1 / 1250) * ∑ j : Fin 5, ‖(5 * w j - p_(1, 0)) * conj(w j) * p_(1, 1)‖^2 ≥ 0`,
     where `P6 w j = 10 * w j ^ 4 * (6 * Q_j(w))` is a pure degree-4 homogeneous polynomial
     in `w : Fin 5 → ℂ` and `p_{a,b} = ∑ k : Fin 5, w k ^ a * conj(w k) ^ b`.
  2. Global weighted `L^2` Dual Smale inequality for ALL complex sextics (`degree6_weighted_L2_global`):
       `∑ j : Fin 5, ‖w j‖^8 ≤ ∑ j : Fin 5, ‖w j‖^8 * ‖6 * Q_j(w)‖^2`,
     with strict equality iff `w 0 = w 1 = w 2 = w 3 = w 4`.
  3. **Unconditional Global Classical Dual Smale Conjecture in Degree 6**
     (`degree6_dual_smale_global_polynomial`):
     For EVERY normalized sextic polynomial `P : ℂ[X]` (`P.natDegree = 6`, `P(0) = 0`, `P'(0) = 1`):
       - `∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 ≤ ‖(6 : ℂ) * (P.eval ζ / ζ)‖`
         (equivalently `1 / 6 ≤ ‖P.eval ζ / ζ‖`), and
       - `(∀ ζ, (derivative P).eval ζ = 0 → ‖(6 : ℂ) * (P.eval ζ / ζ)‖ ≤ 1) ↔`
         `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)`.
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Multisymmetric Power Sums, Newton Identities, and Cleared Sextic Quotients -/

/-- Multisymmetric power sum `p_{a,b}(w) = ∑ j : Fin 5, w j ^ a * conj(w j) ^ b`. -/
noncomputable def psum5 (w : Fin 5 → ℂ) (a b : ℕ) : ℂ :=
  ∑ j : Fin 5, w j ^ a * (starRingEnd ℂ (w j)) ^ b

private lemma psum5_conj (w : Fin 5 → ℂ) (a b : ℕ) :
    starRingEnd ℂ (psum5 w a b) = psum5 w b a := by
  unfold psum5
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, starRingEnd_self_apply]
  ring

private lemma ofReal_norm_pow_two_eq_mul_conj_deg6 (z : ℂ) :
    ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma psum5_one_one_eq_sum_norm_sq (w : Fin 5 → ℂ) :
    psum5 w 1 1 = ((∑ j : Fin 5, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
  unfold psum5
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_one, pow_one, ofReal_norm_pow_two_eq_mul_conj_deg6]

private lemma psum5_four_four_eq_sum_norm_pow_eight (w : Fin 5 → ℂ) :
    psum5 w 4 4 = ((∑ j : Fin 5, ‖w j‖ ^ 8 : ℝ) : ℂ) := by
  unfold psum5
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have h8 : ((‖w j‖ : ℂ) ^ 8) = ((‖w j‖ : ℂ) ^ 2) ^ 4 := by ring
  rw [h8, ofReal_norm_pow_two_eq_mul_conj_deg6]
  ring

/-- Bundle of the 24 multisymmetric power sums `p_{a,b}` (`0 ≤ a, b ≤ 4`, `(a,b) ≠ (0,0)`). -/
private structure PS5 where
  p10 : ℂ
  p01 : ℂ
  p20 : ℂ
  p02 : ℂ
  p11 : ℂ
  p30 : ℂ
  p03 : ℂ
  p21 : ℂ
  p12 : ℂ
  p40 : ℂ
  p04 : ℂ
  p31 : ℂ
  p13 : ℂ
  p22 : ℂ
  p41 : ℂ
  p14 : ℂ
  p32 : ℂ
  p23 : ℂ
  p42 : ℂ
  p24 : ℂ
  p33 : ℂ
  p43 : ℂ
  p34 : ℂ
  p44 : ℂ

private noncomputable def ps5Of (w : Fin 5 → ℂ) : PS5 where
  p10 := psum5 w 1 0
  p01 := psum5 w 0 1
  p20 := psum5 w 2 0
  p02 := psum5 w 0 2
  p11 := psum5 w 1 1
  p30 := psum5 w 3 0
  p03 := psum5 w 0 3
  p21 := psum5 w 2 1
  p12 := psum5 w 1 2
  p40 := psum5 w 4 0
  p04 := psum5 w 0 4
  p31 := psum5 w 3 1
  p13 := psum5 w 1 3
  p22 := psum5 w 2 2
  p41 := psum5 w 4 1
  p14 := psum5 w 1 4
  p32 := psum5 w 3 2
  p23 := psum5 w 2 3
  p42 := psum5 w 4 2
  p24 := psum5 w 2 4
  p33 := psum5 w 3 3
  p43 := psum5 w 4 3
  p34 := psum5 w 3 4
  p44 := psum5 w 4 4

private lemma ps5Of_conj_10 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p10 = (ps5Of w).p01 := psum5_conj w 1 0
private lemma ps5Of_conj_01 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p01 = (ps5Of w).p10 := psum5_conj w 0 1
private lemma ps5Of_conj_20 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p20 = (ps5Of w).p02 := psum5_conj w 2 0
private lemma ps5Of_conj_02 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p02 = (ps5Of w).p20 := psum5_conj w 0 2
private lemma ps5Of_conj_11 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p11 = (ps5Of w).p11 := psum5_conj w 1 1
private lemma ps5Of_conj_30 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p30 = (ps5Of w).p03 := psum5_conj w 3 0
private lemma ps5Of_conj_03 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p03 = (ps5Of w).p30 := psum5_conj w 0 3
private lemma ps5Of_conj_21 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p21 = (ps5Of w).p12 := psum5_conj w 2 1
private lemma ps5Of_conj_12 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p12 = (ps5Of w).p21 := psum5_conj w 1 2
private lemma ps5Of_conj_40 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p40 = (ps5Of w).p04 := psum5_conj w 4 0
private lemma ps5Of_conj_04 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p04 = (ps5Of w).p40 := psum5_conj w 0 4
private lemma ps5Of_conj_31 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p31 = (ps5Of w).p13 := psum5_conj w 3 1
private lemma ps5Of_conj_13 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p13 = (ps5Of w).p31 := psum5_conj w 1 3
private lemma ps5Of_conj_22 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p22 = (ps5Of w).p22 := psum5_conj w 2 2
private lemma ps5Of_conj_41 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p41 = (ps5Of w).p14 := psum5_conj w 4 1
private lemma ps5Of_conj_14 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p14 = (ps5Of w).p41 := psum5_conj w 1 4
private lemma ps5Of_conj_32 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p32 = (ps5Of w).p23 := psum5_conj w 3 2
private lemma ps5Of_conj_23 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p23 = (ps5Of w).p32 := psum5_conj w 2 3
private lemma ps5Of_conj_42 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p42 = (ps5Of w).p24 := psum5_conj w 4 2
private lemma ps5Of_conj_24 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p24 = (ps5Of w).p42 := psum5_conj w 2 4
private lemma ps5Of_conj_33 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p33 = (ps5Of w).p33 := psum5_conj w 3 3
private lemma ps5Of_conj_43 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p43 = (ps5Of w).p34 := psum5_conj w 4 3
private lemma ps5Of_conj_34 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p34 = (ps5Of w).p43 := psum5_conj w 3 4
private lemma ps5Of_conj_44 (w : Fin 5 → ℂ) : starRingEnd ℂ (ps5Of w).p44 = (ps5Of w).p44 := psum5_conj w 4 4

/-- Cleared homogeneous degree-4 sextic numerator `P6 w j = 10 * w j ^ 4 * (6 * Q_j(w))`. -/
noncomputable def P6 (w : Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  50 * w j ^ 4 - 20 * elemSym 5 w 1 * w j ^ 3 + 10 * elemSym 5 w 2 * w j ^ 2 -
    5 * elemSym 5 w 3 * w j + 2 * elemSym 5 w 4

set_option maxHeartbeats 800000 in
/-- Exact cleared identity `10 * w j ^ 4 * (6 * Q_j(w)) = P6 w j` for all `j : Fin 5` with `w j ≠ 0`. -/
theorem ten_mul_pow_four_mul_six_quotient (w : Fin 5 → ℂ) (j : Fin 5) (hwj : w j ≠ 0) :
    10 * w j ^ 4 * ((6 : ℂ) * dualSmaleQuotient 6 w j) = P6 w j := by
  unfold dualSmaleQuotient P6
  fin_cases j
  · have h0 : w 0 ≠ 0 := hwj
    simp [Finset.sum_range_succ, elemSym]; field_simp [h0]; ring
  · have h1 : w 1 ≠ 0 := hwj
    simp [Finset.sum_range_succ, elemSym]; field_simp [h1]; ring
  · have h2 : w 2 ≠ 0 := hwj
    simp [Finset.sum_range_succ, elemSym]; field_simp [h2]; ring
  · have h3 : w 3 ≠ 0 := hwj
    simp [Finset.sum_range_succ, elemSym]; field_simp [h3]; ring
  · have h4 : w 4 ≠ 0 := hwj
    simp [Finset.sum_range_succ, elemSym]; field_simp [h4]; ring

set_option maxHeartbeats 800000 in
private lemma elemSym5_newton (w : Fin 5 → ℂ) :
    let p := ps5Of w
    elemSym 5 w 1 = p.p10 ∧
    elemSym 5 w 2 = (1 / 2 : ℂ) * (p.p10 ^ 2 - p.p20) ∧
    elemSym 5 w 3 = (1 / 6 : ℂ) * (p.p10 ^ 3 - 3 * p.p10 * p.p20 + 2 * p.p30) ∧
    elemSym 5 w 4 = (1 / 24 : ℂ) * (p.p10 ^ 4 - 6 * p.p10 ^ 2 * p.p20 + 3 * p.p20 ^ 2 +
      8 * p.p10 * p.p30 - 6 * p.p40) := by
  intro p
  dsimp only [p, ps5Of, psum5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five, elemSym]
  · simp [Fin.sum_univ_five, elemSym]; ring
  · simp [Fin.sum_univ_five, elemSym]; ring
  · simp [Fin.sum_univ_five, elemSym]; ring

/-! ### Part 2: Squared-Norm Evaluators (`sq40`, `sq31`, `sq22`) and Power-Sum Quadratic Forms -/

noncomputable def sq40 (w : Fin 5 → ℂ) (c00 c10 c20 c30 c40 : ℂ) : ℝ :=
  ∑ j : Fin 5, ‖c00 + c10 * w j + c20 * w j ^ 2 + c30 * w j ^ 3 + c40 * w j ^ 4‖ ^ 2

noncomputable def sq31 (w : Fin 5 → ℂ) (c00 c10 c20 c30 c01 c11 c21 c31 : ℂ) : ℝ :=
  ∑ j : Fin 5, ‖c00 + c10 * w j + c20 * w j ^ 2 + c30 * w j ^ 3 +
    c01 * starRingEnd ℂ (w j) + c11 * w j * starRingEnd ℂ (w j) +
    c21 * w j ^ 2 * starRingEnd ℂ (w j) + c31 * w j ^ 3 * starRingEnd ℂ (w j)‖ ^ 2

noncomputable def sq22 (w : Fin 5 → ℂ) (c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℂ) : ℝ :=
  ∑ j : Fin 5, ‖c00 + c10 * w j + c20 * w j ^ 2 +
    c01 * starRingEnd ℂ (w j) + c11 * w j * starRingEnd ℂ (w j) +
    c21 * w j ^ 2 * starRingEnd ℂ (w j) +
    c02 * starRingEnd ℂ (w j) ^ 2 + c12 * w j * starRingEnd ℂ (w j) ^ 2 +
    c22 * w j ^ 2 * starRingEnd ℂ (w j) ^ 2‖ ^ 2

private lemma sq40_nonneg (w : Fin 5 → ℂ) (c00 c10 c20 c30 c40 : ℂ) :
    0 ≤ sq40 w c00 c10 c20 c30 c40 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma sq31_nonneg (w : Fin 5 → ℂ) (c00 c10 c20 c30 c01 c11 c21 c31 : ℂ) :
    0 ≤ sq31 w c00 c10 c20 c30 c01 c11 c21 c31 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma sq22_nonneg (w : Fin 5 → ℂ) (c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℂ) :
    0 ≤ sq22 w c00 c10 c20 c01 c11 c21 c02 c12 c22 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private noncomputable def qf40 (p : PS5)
    (c00 c10 c20 c30 c40 cb00 cb10 cb20 cb30 cb40 : ℂ) : ℂ :=
  c00 * cb00 * 5 +
  c00 * cb10 * p.p01 +
  c00 * cb20 * p.p02 +
  c00 * cb30 * p.p03 +
  c00 * cb40 * p.p04 +
  c10 * cb00 * p.p10 +
  c10 * cb10 * p.p11 +
  c10 * cb20 * p.p12 +
  c10 * cb30 * p.p13 +
  c10 * cb40 * p.p14 +
  c20 * cb00 * p.p20 +
  c20 * cb10 * p.p21 +
  c20 * cb20 * p.p22 +
  c20 * cb30 * p.p23 +
  c20 * cb40 * p.p24 +
  c30 * cb00 * p.p30 +
  c30 * cb10 * p.p31 +
  c30 * cb20 * p.p32 +
  c30 * cb30 * p.p33 +
  c30 * cb40 * p.p34 +
  c40 * cb00 * p.p40 +
  c40 * cb10 * p.p41 +
  c40 * cb20 * p.p42 +
  c40 * cb30 * p.p43 +
  c40 * cb40 * p.p44

private noncomputable def qf31 (p : PS5)
    (c00 c10 c20 c30 c01 c11 c21 c31 cb00 cb10 cb20 cb30 cb01 cb11 cb21 cb31 : ℂ) : ℂ :=
  c00 * cb00 * 5 +
  c00 * cb10 * p.p01 +
  c00 * cb20 * p.p02 +
  c00 * cb30 * p.p03 +
  c00 * cb01 * p.p10 +
  c00 * cb11 * p.p11 +
  c00 * cb21 * p.p12 +
  c00 * cb31 * p.p13 +
  c10 * cb00 * p.p10 +
  c10 * cb10 * p.p11 +
  c10 * cb20 * p.p12 +
  c10 * cb30 * p.p13 +
  c10 * cb01 * p.p20 +
  c10 * cb11 * p.p21 +
  c10 * cb21 * p.p22 +
  c10 * cb31 * p.p23 +
  c20 * cb00 * p.p20 +
  c20 * cb10 * p.p21 +
  c20 * cb20 * p.p22 +
  c20 * cb30 * p.p23 +
  c20 * cb01 * p.p30 +
  c20 * cb11 * p.p31 +
  c20 * cb21 * p.p32 +
  c20 * cb31 * p.p33 +
  c30 * cb00 * p.p30 +
  c30 * cb10 * p.p31 +
  c30 * cb20 * p.p32 +
  c30 * cb30 * p.p33 +
  c30 * cb01 * p.p40 +
  c30 * cb11 * p.p41 +
  c30 * cb21 * p.p42 +
  c30 * cb31 * p.p43 +
  c01 * cb00 * p.p01 +
  c01 * cb10 * p.p02 +
  c01 * cb20 * p.p03 +
  c01 * cb30 * p.p04 +
  c01 * cb01 * p.p11 +
  c01 * cb11 * p.p12 +
  c01 * cb21 * p.p13 +
  c01 * cb31 * p.p14 +
  c11 * cb00 * p.p11 +
  c11 * cb10 * p.p12 +
  c11 * cb20 * p.p13 +
  c11 * cb30 * p.p14 +
  c11 * cb01 * p.p21 +
  c11 * cb11 * p.p22 +
  c11 * cb21 * p.p23 +
  c11 * cb31 * p.p24 +
  c21 * cb00 * p.p21 +
  c21 * cb10 * p.p22 +
  c21 * cb20 * p.p23 +
  c21 * cb30 * p.p24 +
  c21 * cb01 * p.p31 +
  c21 * cb11 * p.p32 +
  c21 * cb21 * p.p33 +
  c21 * cb31 * p.p34 +
  c31 * cb00 * p.p31 +
  c31 * cb10 * p.p32 +
  c31 * cb20 * p.p33 +
  c31 * cb30 * p.p34 +
  c31 * cb01 * p.p41 +
  c31 * cb11 * p.p42 +
  c31 * cb21 * p.p43 +
  c31 * cb31 * p.p44

private noncomputable def qf22 (p : PS5)
    (c00 c10 c20 c01 c11 c21 c02 c12 c22 cb00 cb10 cb20 cb01 cb11 cb21 cb02 cb12 cb22 : ℂ) : ℂ :=
  c00 * cb00 * 5 +
  c00 * cb10 * p.p01 +
  c00 * cb20 * p.p02 +
  c00 * cb01 * p.p10 +
  c00 * cb11 * p.p11 +
  c00 * cb21 * p.p12 +
  c00 * cb02 * p.p20 +
  c00 * cb12 * p.p21 +
  c00 * cb22 * p.p22 +
  c10 * cb00 * p.p10 +
  c10 * cb10 * p.p11 +
  c10 * cb20 * p.p12 +
  c10 * cb01 * p.p20 +
  c10 * cb11 * p.p21 +
  c10 * cb21 * p.p22 +
  c10 * cb02 * p.p30 +
  c10 * cb12 * p.p31 +
  c10 * cb22 * p.p32 +
  c20 * cb00 * p.p20 +
  c20 * cb10 * p.p21 +
  c20 * cb20 * p.p22 +
  c20 * cb01 * p.p30 +
  c20 * cb11 * p.p31 +
  c20 * cb21 * p.p32 +
  c20 * cb02 * p.p40 +
  c20 * cb12 * p.p41 +
  c20 * cb22 * p.p42 +
  c01 * cb00 * p.p01 +
  c01 * cb10 * p.p02 +
  c01 * cb20 * p.p03 +
  c01 * cb01 * p.p11 +
  c01 * cb11 * p.p12 +
  c01 * cb21 * p.p13 +
  c01 * cb02 * p.p21 +
  c01 * cb12 * p.p22 +
  c01 * cb22 * p.p23 +
  c11 * cb00 * p.p11 +
  c11 * cb10 * p.p12 +
  c11 * cb20 * p.p13 +
  c11 * cb01 * p.p21 +
  c11 * cb11 * p.p22 +
  c11 * cb21 * p.p23 +
  c11 * cb02 * p.p31 +
  c11 * cb12 * p.p32 +
  c11 * cb22 * p.p33 +
  c21 * cb00 * p.p21 +
  c21 * cb10 * p.p22 +
  c21 * cb20 * p.p23 +
  c21 * cb01 * p.p31 +
  c21 * cb11 * p.p32 +
  c21 * cb21 * p.p33 +
  c21 * cb02 * p.p41 +
  c21 * cb12 * p.p42 +
  c21 * cb22 * p.p43 +
  c02 * cb00 * p.p02 +
  c02 * cb10 * p.p03 +
  c02 * cb20 * p.p04 +
  c02 * cb01 * p.p12 +
  c02 * cb11 * p.p13 +
  c02 * cb21 * p.p14 +
  c02 * cb02 * p.p22 +
  c02 * cb12 * p.p23 +
  c02 * cb22 * p.p24 +
  c12 * cb00 * p.p12 +
  c12 * cb10 * p.p13 +
  c12 * cb20 * p.p14 +
  c12 * cb01 * p.p22 +
  c12 * cb11 * p.p23 +
  c12 * cb21 * p.p24 +
  c12 * cb02 * p.p32 +
  c12 * cb12 * p.p33 +
  c12 * cb22 * p.p34 +
  c22 * cb00 * p.p22 +
  c22 * cb10 * p.p23 +
  c22 * cb20 * p.p24 +
  c22 * cb01 * p.p32 +
  c22 * cb11 * p.p33 +
  c22 * cb21 * p.p34 +
  c22 * cb02 * p.p42 +
  c22 * cb12 * p.p43 +
  c22 * cb22 * p.p44

set_option maxHeartbeats 800000 in
private lemma sq40_cast_eq (w : Fin 5 → ℂ) (c00 c10 c20 c30 c40 : ℂ) :
    ((sq40 w c00 c10 c20 c30 c40 : ℝ) : ℂ) =
      qf40 (ps5Of w) c00 c10 c20 c30 c40 (starRingEnd ℂ c00) (starRingEnd ℂ c10) (starRingEnd ℂ c20) (starRingEnd ℂ c30) (starRingEnd ℂ c40) := by
  unfold sq40 qf40 ps5Of
  push_cast
  have hterm : ∀ j : Fin 5,
      ((‖c00 + c10 * w j + c20 * w j ^ 2 + c30 * w j ^ 3 + c40 * w j ^ 4‖ : ℂ) ^ 2) =
      c00 * starRingEnd ℂ c00 +
      c00 * starRingEnd ℂ c10 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 1) +
      c00 * starRingEnd ℂ c20 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 2) +
      c00 * starRingEnd ℂ c30 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 3) +
      c00 * starRingEnd ℂ c40 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 4) +
      c10 * starRingEnd ℂ c00 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 0) +
      c10 * starRingEnd ℂ c10 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c10 * starRingEnd ℂ c20 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c10 * starRingEnd ℂ c30 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c10 * starRingEnd ℂ c40 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 4) +
      c20 * starRingEnd ℂ c00 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 0) +
      c20 * starRingEnd ℂ c10 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c20 * starRingEnd ℂ c20 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c20 * starRingEnd ℂ c30 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c20 * starRingEnd ℂ c40 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 4) +
      c30 * starRingEnd ℂ c00 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 0) +
      c30 * starRingEnd ℂ c10 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c30 * starRingEnd ℂ c20 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c30 * starRingEnd ℂ c30 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c30 * starRingEnd ℂ c40 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 4) +
      c40 * starRingEnd ℂ c00 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 0) +
      c40 * starRingEnd ℂ c10 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 1) +
      c40 * starRingEnd ℂ c20 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 2) +
      c40 * starRingEnd ℂ c30 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 3) +
      c40 * starRingEnd ℂ c40 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 4) := by
    intro j
    rw [ofReal_norm_pow_two_eq_mul_conj_deg6]
    simp only [map_add, map_mul, map_pow]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold psum5
  ring


set_option maxHeartbeats 1200000 in
private lemma sq31_cast_eq (w : Fin 5 → ℂ) (c00 c10 c20 c30 c01 c11 c21 c31 : ℂ) :
    ((sq31 w c00 c10 c20 c30 c01 c11 c21 c31 : ℝ) : ℂ) =
      qf31 (ps5Of w) c00 c10 c20 c30 c01 c11 c21 c31 (starRingEnd ℂ c00) (starRingEnd ℂ c10) (starRingEnd ℂ c20) (starRingEnd ℂ c30) (starRingEnd ℂ c01) (starRingEnd ℂ c11) (starRingEnd ℂ c21) (starRingEnd ℂ c31) := by
  unfold sq31 qf31 ps5Of
  push_cast
  have hterm : ∀ j : Fin 5,
      ((‖c00 + c10 * w j + c20 * w j ^ 2 + c30 * w j ^ 3 + c01 * starRingEnd ℂ (w j) + c11 * w j * starRingEnd ℂ (w j) + c21 * w j ^ 2 * starRingEnd ℂ (w j) + c31 * w j ^ 3 * starRingEnd ℂ (w j)‖ : ℂ) ^ 2) =
      c00 * starRingEnd ℂ c00 +
      c00 * starRingEnd ℂ c10 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 1) +
      c00 * starRingEnd ℂ c20 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 2) +
      c00 * starRingEnd ℂ c30 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 3) +
      c00 * starRingEnd ℂ c01 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 0) +
      c00 * starRingEnd ℂ c11 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c00 * starRingEnd ℂ c21 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c00 * starRingEnd ℂ c31 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c10 * starRingEnd ℂ c00 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 0) +
      c10 * starRingEnd ℂ c10 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c10 * starRingEnd ℂ c20 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c10 * starRingEnd ℂ c30 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c10 * starRingEnd ℂ c01 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 0) +
      c10 * starRingEnd ℂ c11 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c10 * starRingEnd ℂ c21 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c10 * starRingEnd ℂ c31 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c20 * starRingEnd ℂ c00 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 0) +
      c20 * starRingEnd ℂ c10 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c20 * starRingEnd ℂ c20 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c20 * starRingEnd ℂ c30 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c20 * starRingEnd ℂ c01 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 0) +
      c20 * starRingEnd ℂ c11 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c20 * starRingEnd ℂ c21 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c20 * starRingEnd ℂ c31 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c30 * starRingEnd ℂ c00 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 0) +
      c30 * starRingEnd ℂ c10 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c30 * starRingEnd ℂ c20 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c30 * starRingEnd ℂ c30 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c30 * starRingEnd ℂ c01 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 0) +
      c30 * starRingEnd ℂ c11 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 1) +
      c30 * starRingEnd ℂ c21 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 2) +
      c30 * starRingEnd ℂ c31 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 3) +
      c01 * starRingEnd ℂ c00 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 1) +
      c01 * starRingEnd ℂ c10 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 2) +
      c01 * starRingEnd ℂ c20 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 3) +
      c01 * starRingEnd ℂ c30 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 4) +
      c01 * starRingEnd ℂ c01 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c01 * starRingEnd ℂ c11 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c01 * starRingEnd ℂ c21 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c01 * starRingEnd ℂ c31 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 4) +
      c11 * starRingEnd ℂ c00 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c11 * starRingEnd ℂ c10 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c11 * starRingEnd ℂ c20 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c11 * starRingEnd ℂ c30 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 4) +
      c11 * starRingEnd ℂ c01 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c11 * starRingEnd ℂ c11 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c11 * starRingEnd ℂ c21 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c11 * starRingEnd ℂ c31 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 4) +
      c21 * starRingEnd ℂ c00 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c21 * starRingEnd ℂ c10 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c21 * starRingEnd ℂ c20 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c21 * starRingEnd ℂ c30 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 4) +
      c21 * starRingEnd ℂ c01 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c21 * starRingEnd ℂ c11 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c21 * starRingEnd ℂ c21 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c21 * starRingEnd ℂ c31 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 4) +
      c31 * starRingEnd ℂ c00 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c31 * starRingEnd ℂ c10 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c31 * starRingEnd ℂ c20 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c31 * starRingEnd ℂ c30 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 4) +
      c31 * starRingEnd ℂ c01 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 1) +
      c31 * starRingEnd ℂ c11 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 2) +
      c31 * starRingEnd ℂ c21 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 3) +
      c31 * starRingEnd ℂ c31 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 4) := by
    intro j
    rw [ofReal_norm_pow_two_eq_mul_conj_deg6]
    simp only [map_add, map_mul, map_pow, starRingEnd_self_apply]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold psum5
  ring


set_option maxHeartbeats 1600000 in
private lemma sq22_cast_eq (w : Fin 5 → ℂ) (c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℂ) :
    ((sq22 w c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ) : ℂ) =
      qf22 (ps5Of w) c00 c10 c20 c01 c11 c21 c02 c12 c22 (starRingEnd ℂ c00) (starRingEnd ℂ c10) (starRingEnd ℂ c20) (starRingEnd ℂ c01) (starRingEnd ℂ c11) (starRingEnd ℂ c21) (starRingEnd ℂ c02) (starRingEnd ℂ c12) (starRingEnd ℂ c22) := by
  unfold sq22 qf22 ps5Of
  push_cast
  have hterm : ∀ j : Fin 5,
      ((‖c00 + c10 * w j + c20 * w j ^ 2 + c01 * starRingEnd ℂ (w j) + c11 * w j * starRingEnd ℂ (w j) + c21 * w j ^ 2 * starRingEnd ℂ (w j) + c02 * starRingEnd ℂ (w j) ^ 2 + c12 * w j * starRingEnd ℂ (w j) ^ 2 + c22 * w j ^ 2 * starRingEnd ℂ (w j) ^ 2‖ : ℂ) ^ 2) =
      c00 * starRingEnd ℂ c00 +
      c00 * starRingEnd ℂ c10 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 1) +
      c00 * starRingEnd ℂ c20 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 2) +
      c00 * starRingEnd ℂ c01 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 0) +
      c00 * starRingEnd ℂ c11 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c00 * starRingEnd ℂ c21 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c00 * starRingEnd ℂ c02 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 0) +
      c00 * starRingEnd ℂ c12 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c00 * starRingEnd ℂ c22 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c10 * starRingEnd ℂ c00 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 0) +
      c10 * starRingEnd ℂ c10 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c10 * starRingEnd ℂ c20 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c10 * starRingEnd ℂ c01 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 0) +
      c10 * starRingEnd ℂ c11 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c10 * starRingEnd ℂ c21 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c10 * starRingEnd ℂ c02 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 0) +
      c10 * starRingEnd ℂ c12 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c10 * starRingEnd ℂ c22 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c20 * starRingEnd ℂ c00 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 0) +
      c20 * starRingEnd ℂ c10 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c20 * starRingEnd ℂ c20 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c20 * starRingEnd ℂ c01 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 0) +
      c20 * starRingEnd ℂ c11 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c20 * starRingEnd ℂ c21 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c20 * starRingEnd ℂ c02 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 0) +
      c20 * starRingEnd ℂ c12 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 1) +
      c20 * starRingEnd ℂ c22 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 2) +
      c01 * starRingEnd ℂ c00 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 1) +
      c01 * starRingEnd ℂ c10 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 2) +
      c01 * starRingEnd ℂ c20 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 3) +
      c01 * starRingEnd ℂ c01 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c01 * starRingEnd ℂ c11 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c01 * starRingEnd ℂ c21 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c01 * starRingEnd ℂ c02 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c01 * starRingEnd ℂ c12 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c01 * starRingEnd ℂ c22 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c11 * starRingEnd ℂ c00 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 1) +
      c11 * starRingEnd ℂ c10 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c11 * starRingEnd ℂ c20 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c11 * starRingEnd ℂ c01 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c11 * starRingEnd ℂ c11 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c11 * starRingEnd ℂ c21 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c11 * starRingEnd ℂ c02 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c11 * starRingEnd ℂ c12 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c11 * starRingEnd ℂ c22 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c21 * starRingEnd ℂ c00 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 1) +
      c21 * starRingEnd ℂ c10 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c21 * starRingEnd ℂ c20 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c21 * starRingEnd ℂ c01 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 1) +
      c21 * starRingEnd ℂ c11 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c21 * starRingEnd ℂ c21 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c21 * starRingEnd ℂ c02 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 1) +
      c21 * starRingEnd ℂ c12 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 2) +
      c21 * starRingEnd ℂ c22 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 3) +
      c02 * starRingEnd ℂ c00 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 2) +
      c02 * starRingEnd ℂ c10 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 3) +
      c02 * starRingEnd ℂ c20 * (w j ^ 0 * starRingEnd ℂ (w j) ^ 4) +
      c02 * starRingEnd ℂ c01 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c02 * starRingEnd ℂ c11 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c02 * starRingEnd ℂ c21 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 4) +
      c02 * starRingEnd ℂ c02 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c02 * starRingEnd ℂ c12 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c02 * starRingEnd ℂ c22 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 4) +
      c12 * starRingEnd ℂ c00 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 2) +
      c12 * starRingEnd ℂ c10 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 3) +
      c12 * starRingEnd ℂ c20 * (w j ^ 1 * starRingEnd ℂ (w j) ^ 4) +
      c12 * starRingEnd ℂ c01 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c12 * starRingEnd ℂ c11 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c12 * starRingEnd ℂ c21 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 4) +
      c12 * starRingEnd ℂ c02 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c12 * starRingEnd ℂ c12 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c12 * starRingEnd ℂ c22 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 4) +
      c22 * starRingEnd ℂ c00 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 2) +
      c22 * starRingEnd ℂ c10 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 3) +
      c22 * starRingEnd ℂ c20 * (w j ^ 2 * starRingEnd ℂ (w j) ^ 4) +
      c22 * starRingEnd ℂ c01 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 2) +
      c22 * starRingEnd ℂ c11 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 3) +
      c22 * starRingEnd ℂ c21 * (w j ^ 3 * starRingEnd ℂ (w j) ^ 4) +
      c22 * starRingEnd ℂ c02 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 2) +
      c22 * starRingEnd ℂ c12 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 3) +
      c22 * starRingEnd ℂ c22 * (w j ^ 4 * starRingEnd ℂ (w j) ^ 4) := by
    intro j
    rw [ofReal_norm_pow_two_eq_mul_conj_deg6]
    simp only [map_add, map_mul, map_pow, starRingEnd_self_apply]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold psum5
  ring


private noncomputable def H6Alg (p : PS5) : ℂ :=
  let e1 := p.p10
  let e2 := (1 / 2 : ℂ) * (p.p10 ^ 2 - p.p20)
  let e3 := (1 / 6 : ℂ) * (p.p10 ^ 3 - 3 * p.p10 * p.p20 + 2 * p.p30)
  let e4 := (1 / 24 : ℂ) * (p.p10 ^ 4 - 6 * p.p10 ^ 2 * p.p20 + 3 * p.p20 ^ 2 + 8 * p.p10 * p.p30 - 6 * p.p40)
  let e1b := p.p01
  let e2b := (1 / 2 : ℂ) * (p.p01 ^ 2 - p.p02)
  let e3b := (1 / 6 : ℂ) * (p.p01 ^ 3 - 3 * p.p01 * p.p02 + 2 * p.p03)
  let e4b := (1 / 24 : ℂ) * (p.p01 ^ 4 - 6 * p.p01 ^ 2 * p.p02 + 3 * p.p02 ^ 2 + 8 * p.p01 * p.p03 - 6 * p.p04)
  qf40 p (2 * e4) (-5 * e3) (10 * e2) (-20 * e1) 50
         (2 * e4b) (-5 * e3b) (10 * e2b) (-20 * e1b) 50 - 100 * p.p44

set_option maxHeartbeats 800000 in
private lemma H6Alg_eq (p : PS5) :
    H6Alg p =
    (-(5 : ℂ) / (48 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 4 +
    ((5 : ℂ) / (6 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 2 * p.p20 +
    (-(25 : ℂ) / (12 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    (-(25 : ℂ) / (48 : ℂ)) * p.p01 ^ 4 * p.p20 ^ 2 +
    ((35 : ℂ) / (8 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((25 : ℂ) / (36 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(25 : ℂ) / (6 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    (-(25 : ℂ) / (12 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    ((50 : ℂ) / (3 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    ((25 : ℂ) / (18 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    ((25 : ℂ) / (6 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(125 : ℂ) / (3 : ℂ)) * p.p01 ^ 3 * p.p41 +
    ((5 : ℂ) / (6 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 4 +
    (-(25 : ℂ) / (4 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 2 * p.p20 +
    ((85 : ℂ) / (6 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    ((15 : ℂ) / (4 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p20 ^ 2 +
    (-(55 : ℂ) / (2 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    (-(25 : ℂ) / (6 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    (25 : ℂ) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    ((25 : ℂ) / (2 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(100 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(25 : ℂ) / (3 : ℂ)) * p.p01 ^ 2 * p.p12 * p.p30 +
    (-(25 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    (250 : ℂ) * p.p01 ^ 2 * p.p42 +
    (-(25 : ℂ) / (12 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    ((25 : ℂ) / (2 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((25 : ℂ) / (4 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    (-(50 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    (-(25 : ℂ) / (6 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    (-(25 : ℂ) / (2 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    (125 : ℂ) * p.p01 * p.p02 * p.p41 +
    (-(25 : ℂ) / (12 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    ((85 : ℂ) / (6 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    (-(80 : ℂ) / (3 : ℂ)) * p.p01 * p.p03 * p.p10 * p.p30 +
    (-(95 : ℂ) / (12 : ℂ)) * p.p01 * p.p03 * p.p20 ^ 2 +
    ((85 : ℂ) / (2 : ℂ)) * p.p01 * p.p03 * p.p40 +
    ((50 : ℂ) / (3 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    (-(100 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    (-(50 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    (400 : ℂ) * p.p01 * p.p10 * p.p33 +
    ((100 : ℂ) / (3 : ℂ)) * p.p01 * p.p13 * p.p30 +
    (100 : ℂ) * p.p01 * p.p20 * p.p23 +
    (-(1000 : ℂ)) * p.p01 * p.p43 +
    (-(25 : ℂ) / (48 : ℂ)) * p.p02 ^ 2 * p.p10 ^ 4 +
    ((15 : ℂ) / (4 : ℂ)) * p.p02 ^ 2 * p.p10 ^ 2 * p.p20 +
    (-(95 : ℂ) / (12 : ℂ)) * p.p02 ^ 2 * p.p10 * p.p30 +
    (-(35 : ℂ) / (16 : ℂ)) * p.p02 ^ 2 * p.p20 ^ 2 +
    ((115 : ℂ) / (8 : ℂ)) * p.p02 ^ 2 * p.p40 +
    ((25 : ℂ) / (6 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    (-(25 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    (-(25 : ℂ) / (2 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    (100 : ℂ) * p.p02 * p.p10 * p.p32 +
    ((25 : ℂ) / (3 : ℂ)) * p.p02 * p.p12 * p.p30 +
    (25 : ℂ) * p.p02 * p.p20 * p.p22 +
    (-(250 : ℂ)) * p.p02 * p.p42 +
    ((25 : ℂ) / (18 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(25 : ℂ) / (3 : ℂ)) * p.p03 * p.p10 ^ 2 * p.p21 +
    (-(25 : ℂ) / (6 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    ((100 : ℂ) / (3 : ℂ)) * p.p03 * p.p10 * p.p31 +
    ((25 : ℂ) / (9 : ℂ)) * p.p03 * p.p11 * p.p30 +
    ((25 : ℂ) / (3 : ℂ)) * p.p03 * p.p20 * p.p21 +
    (-(250 : ℂ) / (3 : ℂ)) * p.p03 * p.p41 +
    ((35 : ℂ) / (8 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(55 : ℂ) / (2 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    ((85 : ℂ) / (2 : ℂ)) * p.p04 * p.p10 * p.p30 +
    ((115 : ℂ) / (8 : ℂ)) * p.p04 * p.p20 ^ 2 +
    (-(195 : ℂ) / (4 : ℂ)) * p.p04 * p.p40 +
    (-(125 : ℂ) / (3 : ℂ)) * p.p10 ^ 3 * p.p14 +
    (250 : ℂ) * p.p10 ^ 2 * p.p24 +
    (125 : ℂ) * p.p10 * p.p14 * p.p20 +
    (-(1000 : ℂ)) * p.p10 * p.p34 +
    (-(250 : ℂ) / (3 : ℂ)) * p.p14 * p.p30 +
    (-(250 : ℂ)) * p.p20 * p.p24 +
    (2400 : ℂ) * p.p44 := by
  unfold H6Alg qf40
  dsimp only
  ring

private lemma H6_cast_eq (w : Fin 5 → ℂ) :
    ((∑ j : Fin 5, ‖P6 w j‖ ^ 2 - 100 * ∑ j : Fin 5, ‖w j‖ ^ 8 : ℝ) : ℂ) = H6Alg (ps5Of w) := by
  have hP6 : ∑ j : Fin 5, ‖P6 w j‖ ^ 2 =
      sq40 w (2 * elemSym 5 w 4) (-5 * elemSym 5 w 3) (10 * elemSym 5 w 2)
        (-20 * elemSym 5 w 1) 50 := by
    unfold sq40 P6
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  rw [hP6]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [sq40_cast_eq, ← psum5_four_four_eq_sum_norm_pow_eight]
  obtain ⟨he1, he2, he3, he4⟩ := elemSym5_newton w
  have he1b : starRingEnd ℂ (elemSym 5 w 1) = (ps5Of w).p01 := by
    rw [he1, ps5Of_conj_10]
  have he2b : starRingEnd ℂ (elemSym 5 w 2) = (1 / 2 : ℂ) * ((ps5Of w).p01 ^ 2 - (ps5Of w).p02) := by
    rw [he2]; simp only [map_mul, map_div₀, map_one, map_ofNat, map_sub, map_pow, ps5Of_conj_10, ps5Of_conj_20]
  have he3b : starRingEnd ℂ (elemSym 5 w 3) =
      (1 / 6 : ℂ) * ((ps5Of w).p01 ^ 3 - 3 * (ps5Of w).p01 * (ps5Of w).p02 + 2 * (ps5Of w).p03) := by
    rw [he3]; simp only [map_mul, map_div₀, map_one, map_ofNat, map_sub, map_add, map_pow,
      ps5Of_conj_10, ps5Of_conj_20, ps5Of_conj_30]
  have he4b : starRingEnd ℂ (elemSym 5 w 4) =
      (1 / 24 : ℂ) * ((ps5Of w).p01 ^ 4 - 6 * (ps5Of w).p01 ^ 2 * (ps5Of w).p02 +
        3 * (ps5Of w).p02 ^ 2 + 8 * (ps5Of w).p01 * (ps5Of w).p03 - 6 * (ps5Of w).p04) := by
    rw [he4]; simp only [map_mul, map_div₀, map_one, map_ofNat, map_sub, map_add, map_pow,
      ps5Of_conj_10, ps5Of_conj_20, ps5Of_conj_30, ps5Of_conj_40]
  unfold H6Alg
  dsimp only
  simp only [map_mul, map_neg, map_ofNat]
  rw [he1b, he2b, he3b, he4b, he1, he2, he3, he4]
  rfl

/-! ### Part 3: Exact 36-Square Rational Power-Sum SOS Certificate (`12` Chunks + Uniqueness Square) -/

noncomputable def deg6Chunk0 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((3843 : ℝ) / (8 : ℝ)) * sq40 w (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p30 + (-(133172707 : ℂ) / (888885900 : ℂ)) * p.p40) ((-(84078511 : ℂ) / (9259228125 : ℂ)) * p.p10 ^ 3) (((37132 : ℂ) / (480375 : ℂ)) * p.p10 ^ 2) ((-(130459949 : ℂ) / (370369125 : ℂ)) * p.p10) (((296821 : ℂ) / (416340 : ℂ))) +
  ((7428051278471 : ℝ) / (65791778774400 : ℝ)) * sq40 w (((1 : ℂ) / (5 : ℂ)) * p.p40) (((34178761309596 : ℂ) / (4642532049044375 : ℂ)) * p.p10 ^ 3) ((-(8570558400876 : ℂ) / (185701281961775 : ℂ)) * p.p10 ^ 2) (((26140119823884 : ℂ) / (185701281961775 : ℂ)) * p.p10) ((-(10921269104291 : ℂ) / (7428051278471 : ℂ))) +
  ((146822268797023673 : ℝ) / (954504589283523500 : ℝ)) * sq40 w ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p10 ^ 3) ((-(575409481508417803 : ℂ) / (22023340319553550950 : ℂ)) * p.p10 ^ 2) (((21627311544653603 : ℂ) / (146822268797023673 : ℂ)) * p.p10) ((-(954343477613332325 : ℂ) / (880933612782142038 : ℂ)))

private lemma deg6Chunk0_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk0 w := by
  unfold deg6Chunk0
  dsimp only
  have hsq := sq40_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _))
noncomputable def deg6Chunk1 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((96464077245487720049731 : ℝ) / (679199815455031511298000 : ℝ)) * sq40 w ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2) ((-(32746830748832530096056 : ℂ) / (482320386227438600248655 : ℂ)) * p.p10) ((-(63717246496655189953675 : ℂ) / (96464077245487720049731 : ℂ))) +
  ((208719320201019710168103 : ℝ) / (3858563089819508801989240 : ℝ)) * sq40 w ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((-(1 : ℂ)))

private lemma deg6Chunk1_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk1 w := by
  unfold deg6Chunk1
  dsimp only
  have hsq := sq40_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _))
noncomputable def deg6Chunk2 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((429973 : ℝ) / (40 : ℝ)) * sq31 w (((1 : ℂ) / (625 : ℂ)) * p.p01 * p.p10 ^ 3 + (-(100284 : ℂ) / (10749325 : ℂ)) * p.p01 * p.p10 * p.p20 + ((23963 : ℂ) / (2149865 : ℂ)) * p.p01 * p.p30) ((-(137422 : ℂ) / (53746625 : ℂ)) * p.p01 * p.p10 ^ 2) (((159133 : ℂ) / (10749325 : ℂ)) * p.p01 * p.p10 + ((28901921 : ℂ) / (19890550980 : ℂ)) * p.p11) ((-(246189619 : ℂ) / (8287729575 : ℂ)) * p.p01) ((-(4096324133 : ℂ) / (1243159436250 : ℂ)) * p.p10 ^ 3 + ((36470549 : ℂ) / (1934878500 : ℂ)) * p.p10 * p.p20 + (-(9077 : ℂ) / (429973 : ℂ)) * p.p30) (((49 : ℂ) / (429973 : ℂ)) * p.p10 ^ 2 + ((66408 : ℂ) / (2149865 : ℂ)) * p.p20) ((-(74706 : ℂ) / (2149865 : ℂ)) * p.p10) (((203583884 : ℂ) / (4972637745 : ℂ))) +
  ((1247430797 : ℝ) / (3439784 : ℝ)) * sq31 w (((1 : ℂ) / (125 : ℂ)) * p.p01 * p.p10 * p.p20 + (-(1421988736 : ℂ) / (31185769925 : ℂ)) * p.p01 * p.p30) (((3418329171 : ℂ) / (779644248125 : ℂ)) * p.p01 * p.p10 ^ 2) (((6097102608742 : ℂ) / (1803317145913125 : ℂ)) * p.p01 * p.p10 + (-(3512029469386 : ℂ) / (24044228612175 : ℂ)) * p.p11) (((365301500648 : ℂ) / (8014742870725 : ℂ)) * p.p01) ((-(3372475930997 : ℂ) / (601105715304375 : ℂ)) * p.p10 ^ 3 + (-(7738487246 : ℂ) / (467786548875 : ℂ)) * p.p10 * p.p20 + ((28210362358989 : ℂ) / (160294857414500 : ℂ)) * p.p30) (((2523749593 : ℂ) / (155928849625 : ℂ)) * p.p10 ^ 2 + ((760522558 : ℂ) / (31185769925 : ℂ)) * p.p20) ((-(3660624882 : ℂ) / (31185769925 : ℂ)) * p.p10) (((88015276750091 : ℂ) / (288530743346100 : ℂ))) +
  ((13719061871 : ℝ) / (49897231880 : ℝ)) * sq31 w (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p30) (((1007816986 : ℂ) / (68595309355 : ℂ)) * p.p01 * p.p10 ^ 2) (((666192864007129 : ℂ) / (3966523763452875 : ℂ)) * p.p01 * p.p10 + ((93828957579953 : ℂ) / (317321901076230 : ℂ)) * p.p11) ((-(98956086775388 : ℂ) / (52886983512705 : ℂ)) * p.p01) ((-(1987906111480549 : ℂ) / (7933047526905750 : ℂ)) * p.p10 ^ 3 + ((16994923520677 : ℂ) / (12347155683900 : ℂ)) * p.p10 * p.p20 + (-(339379224807889 : ℂ) / (176289945042350 : ℂ)) * p.p30) (((24699404726475569 : ℂ) / (15866095053811500 : ℂ)) * p.p10 ^ 2 + (-(211785380581 : ℂ) / (68595309355 : ℂ)) * p.p20) ((-(1490458304746 : ℂ) / (205785928065 : ℂ)) * p.p10) (((3191046125974033 : ℂ) / (158660950538115 : ℂ)))

private lemma deg6Chunk2_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk2 w := by
  unfold deg6Chunk2
  dsimp only
  have hsq := sq31_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk3 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((165799106397183353968013 : ℝ) / (73396555718931999000 : ℝ)) * sq31 w ((0 : ℂ)) ((-(417269513591307436734 : ℂ) / (828995531985916769840065 : ℂ)) * p.p01 * p.p10 ^ 2) ((-(22413345482211192445018 : ℂ) / (4144977659929583849200325 : ℂ)) * p.p01 * p.p10 + (-(9156823725024123619965 : ℂ) / (1326392851177466831744104 : ℂ)) * p.p11) (((94250309128962543559983 : ℂ) / (1657991063971833539680130 : ℂ)) * p.p01) (((1 : ℂ) / (125 : ℂ)) * p.p10 ^ 3 + (-(178513680501945723428894 : ℂ) / (4144977659929583849200325 : ℂ)) * p.p10 * p.p20 + ((13278210023104038138789 : ℂ) / (236855866281690505668590 : ℂ)) * p.p30) ((-(65081288300383873987855 : ℂ) / (1326392851177466831744104 : ℂ)) * p.p10 ^ 2 + ((63627246643117794204825 : ℂ) / (663196425588733415872052 : ℂ)) * p.p20) (((37995547747644800741328 : ℂ) / (165799106397183353968013 : ℂ)) * p.p10) ((-(433795953975482881718601 : ℂ) / (663196425588733415872052 : ℂ))) +
  ((1386967881635384486235197 : ℝ) / (8289955319859167698400650 : ℝ)) * sq31 w ((0 : ℂ)) ((-(404998248326804772503711 : ℂ) / (693483940817692243117598500 : ℂ)) * p.p01 * p.p10 ^ 2) (((61837954884695196408335382167 : ℂ) / (6416113420445288633324021322000 : ℂ)) * p.p01 * p.p10 + ((28617989286615975153833198921 : ℂ) / (1026578147271246181331843411520 : ℂ)) * p.p11) ((-(3803797195943866124940983849 : ℂ) / (128322268408905772666480426440 : ℂ)) * p.p01) (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p20 + (-(271972667392095114243997705717 : ℂ) / (2566445368178115453329608528800 : ℂ)) * p.p30) (((56176782620581008069466180927 : ℂ) / (1710963578785410302219739019200 : ℂ)) * p.p10 ^ 2 + (-(109503693924036802302925639 : ℂ) / (998616874777476830089341840 : ℂ)) * p.p20) ((-(5260188833312936194408631 : ℂ) / (24965421869436920752233546 : ℂ)) * p.p10) (((38927564209800927555207529549 : ℂ) / (256644536817811545332960852880 : ℂ))) +
  ((290847825803353922891474853921724343 : ℝ) / (1899580203710713933936443048676608000 : ℝ)) * sq31 w ((0 : ℂ)) (((6428826709256709778268011295833128 : ℂ) / (7271195645083848072286871348043108575 : ℂ)) * p.p01 * p.p10 ^ 2) (((11992995574160790896294816938530638 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p01 * p.p10 + (-(223787668551878551930344366114269903 : ℂ) / (2908478258033539228914748539217243430 : ℂ)) * p.p11) (((68011045124684679300457461103789436 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p01) (((1 : ℂ) / (5 : ℂ)) * p.p30) ((-(54890795531602266719473702708512699 : ℂ) / (14542391290167696144573742696086217150 : ℂ)) * p.p10 ^ 2 + ((33181754829110690202265512206535394 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p20) ((-(59049932189043440836095339178115632 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p10) ((-(285760572943452945606007594814361070 : ℂ) / (290847825803353922891474853921724343 : ℂ)))

private lemma deg6Chunk3_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk3 w := by
  unfold deg6Chunk3
  dsimp only
  have hsq := sq31_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk4 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((890306664149377095050675871858779029 : ℝ) / (11633913032134156915658994156868973720 : ℝ)) * sq31 w ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p01 * p.p10 ^ 2) ((-(3228195928710399607670679125615598263527 : ℂ) / (514819828544377305213053322902338973519250 : ℂ)) * p.p01 * p.p10 + (-(5225806102454704142663596707721961107201 : ℂ) / (411855862835501844170442658321871178815400 : ℂ)) * p.p11) (((8502662858353543113088164065109793022 : ℂ) / (5720220317159747835700592476692655261325 : ℂ)) * p.p01) ((0 : ℂ)) (((8663357016083924509827085244770320648583 : ℂ) / (2059279314177509220852213291609355894077000 : ℂ)) * p.p10 ^ 2 + (-(527900467816371609140891019723303521 : ℂ) / (22257666603734427376266896796469475725 : ℂ)) * p.p20) ((-(1132134104195699726401183992993841061 : ℂ) / (66772999811203282128800690389408427175 : ℂ)) * p.p10) ((-(28378429040268114853363050606951043665553 : ℂ) / (41185586283550184417044265832187117881540 : ℂ))) +
  ((7546722439273364894258168920836268976063434813 : ℝ) / (60967847087265008996238967596703234342401292800 : ℝ)) * sq31 w ((0 : ℂ)) ((0 : ℂ)) ((-(10727640702009871465181139516464682465763896104 : ℂ) / (943340304909170611782271115104533622007929351625 : ℂ)) * p.p01 * p.p10 + ((8555019120697186674195555858426464672793725503 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p11) ((-(13430758758080781771253812607108338300916642452 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p01) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2 + (-(14781413539912607113357983676741898624716033998 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p20) ((-(16858900471650388232285305871250472872271604856 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p10) (((9510082154589637436591841208957582710557277842 : ℂ) / (37733612196366824471290844604181344880317174065 : ℂ))) +
  ((27585114191086904450968592424682498185432796981183 : ℝ) / (452803346356401893655490135250176138563806088780000 : ℝ)) * sq31 w ((0 : ℂ)) ((0 : ℂ)) ((-(56736697030329903470464323185511739557433258799372 : ℂ) / (177234358677733361097473206328585050841405720604100775 : ℂ)) * p.p01 * p.p10 + ((5939425759578664554265398724147729413088054892121277 : ℂ) / (106340615206640016658483923797151030504843432362460465 : ℂ)) * p.p11) (((1755290786804365758006389449354265579407335031445694 : ℂ) / (35446871735546672219494641265717010168281144120820155 : ℂ)) * p.p01) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p20) (((5067032551455778060571036068675478684011258883101 : ℂ) / (137925570955434522254842962123412490927163984905915 : ℂ)) * p.p10) ((-(36209893167401180334270227671032991098979127281423207 : ℂ) / (21268123041328003331696784759430206100968686472492093 : ℂ)))

private lemma deg6Chunk4_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk4 w := by
  unfold deg6Chunk4
  dsimp only
  have hsq := sq31_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk5 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((722821177001660639643421463949981965427653248994120877911 : ℝ) / (14757950578377501511864398944568620013462171543262263332700 : ℝ)) * sq31 w ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p10 + (-(18389058346981799545573584363694382236830913160167498329 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p11) ((-(920194139376900424846780154465063388613543505053501517223 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) (((204350516557410940987096059695133038284391040758339291553 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p10) ((-(2157052026840171275168428176666303129144629618521153787645 : ℂ) / (2891284708006642558573685855799927861710612995976483511644 : ℂ))) +
  ((102209634371393529891429437636926498474899136040928777212687111051 : ℝ) / (2062437807734611930993320472569077901651742199929508202174205204800 : ℝ)) * sq31 w ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p11) ((-(8724798884898581876756923029565031895398828253937068113511177333 : ℂ) / (511048171856967649457147188184632492374495680204643886063435555255 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) (((27009399292940765273882122277509376257790401342960596666505710033 : ℂ) / (511048171856967649457147188184632492374495680204643886063435555255 : ℂ)) * p.p10) ((-(120494234779435713288554636884870842837290709129952305765681643751 : ℂ) / (102209634371393529891429437636926498474899136040928777212687111051 : ℂ))) +
  ((323122750192507353267940548736704427826055429682844158611737999753 : ℝ) / (3270708299884592956525742004381647951196772353309720870805987553632 : ℝ)) * sq31 w ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((313675642703488569573495641560350636381932397036758991467734197022861 : ℂ) / (6228191009960579234239554076899977846347218407136821157241249945239075 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((-(1559313844695604416421406456940346205651376078464123222915984186070676 : ℂ) / (1245638201992115846847910815379995569269443681427364231448249989047815 : ℂ)))

private lemma deg6Chunk5_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk5 w := by
  unfold deg6Chunk5
  dsimp only
  have hsq := sq31_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk6 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((5064747448008083839426829202455749746440907134538367428904877026130546857 : ℝ) / (153661928597747410867158278185276253425078572540879651591456118648938458400 : ℝ)) * sq31 w ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ)))

private lemma deg6Chunk6_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk6 w := by
  unfold deg6Chunk6
  dsimp only
  have hsq := sq31_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _)
noncomputable def deg6Chunk7 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((3899 : ℝ) / (5 : ℝ)) * sq22 w (((1 : ℂ) / (625 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 + (-(5871 : ℂ) / (557000 : ℂ)) * p.p01 ^ 2 * p.p20 + ((7732433 : ℂ) / (1127298375 : ℂ)) * p.p02 * p.p20 + (-(169 : ℂ) / (38990 : ℂ)) * p.p11 ^ 2 + ((10441 : ℂ) / (155960 : ℂ)) * p.p22) ((-(37353 : ℂ) / (3899000 : ℂ)) * p.p01 ^ 2 * p.p10 + ((2712 : ℂ) / (97475 : ℂ)) * p.p02 * p.p10) (((17917 : ℂ) / (389900 : ℂ)) * p.p01 ^ 2 + (-(9361 : ℂ) / (77980 : ℂ)) * p.p02) ((-(1918303559 : ℂ) / (180367740000 : ℂ)) * p.p01 * p.p10 ^ 2 + ((39467 : ℂ) / (779800 : ℂ)) * p.p01 * p.p20 + (-(84291623 : ℂ) / (36073548000 : ℂ)) * p.p10 * p.p11) (((1422264463 : ℂ) / (36073548000 : ℂ)) * p.p01 * p.p10 + ((84291623 : ℂ) / (7214709600 : ℂ)) * p.p11) ((-(7513 : ℂ) / (38990 : ℂ)) * p.p01) (((14719 : ℂ) / (389900 : ℂ)) * p.p10 ^ 2 + (-(5503 : ℂ) / (38990 : ℂ)) * p.p20) ((-(27113 : ℂ) / (155960 : ℂ)) * p.p10) (((17035 : ℂ) / (31192 : ℂ))) +
  ((179963017 : ℝ) / (178240 : ℝ)) * sq22 w (((1 : ℂ) / (125 : ℂ)) * p.p01 ^ 2 * p.p20 + (-(48731959156 : ℂ) / (2081272291605 : ℂ)) * p.p02 * p.p20 + (-(31640007062 : ℂ) / (10406361458025 : ℂ)) * p.p11 ^ 2 + (-(56317009 : ℂ) / (899815085 : ℂ)) * p.p22) (((13419593 : ℂ) / (22495377125 : ℂ)) * p.p01 ^ 2 * p.p10 + (-(13603484 : ℂ) / (13497226275 : ℂ)) * p.p02 * p.p10) ((-(8586426 : ℂ) / (4499075425 : ℂ)) * p.p01 ^ 2 + ((1183134 : ℂ) / (39122395 : ℂ)) * p.p02) (((998312215837 : ℂ) / (346878715267500 : ℂ)) * p.p01 * p.p10 ^ 2 + (-(825065280323 : ℂ) / (52031807290125 : ℂ)) * p.p01 * p.p20 + (-(2189410059313 : ℂ) / (208127229160500 : ℂ)) * p.p10 * p.p11) ((-(1294657157909 : ℂ) / (69375743053500 : ℂ)) * p.p01 * p.p10 + ((2189410059313 : ℂ) / (41625445832100 : ℂ)) * p.p11) ((-(2914804 : ℂ) / (39122395 : ℂ)) * p.p01) (((14638042 : ℂ) / (4499075425 : ℂ)) * p.p10 ^ 2 + ((15079564 : ℂ) / (899815085 : ℂ)) * p.p20) ((-(303989416613 : ℂ) / (10406361458025 : ℂ)) * p.p10) (((122034037 : ℂ) / (179963017 : ℂ))) +
  ((50235294376750296389 : ℝ) / (3369787967337655500 : ℝ)) * sq22 w (((1 : ℂ) / (25 : ℂ)) * p.p02 * p.p20 + ((16756444241326297789 : ℂ) / (200941177507001185556 : ℂ)) * p.p11 ^ 2 + (-(5385907582720752627 : ℂ) / (6929006120931075364 : ℂ)) * p.p22) (((9382440101198080779 : ℂ) / (5023529437675029638900 : ℂ)) * p.p01 ^ 2 * p.p10 + (-(19043913757912875849 : ℂ) / (502352943767502963890 : ℂ)) * p.p02 * p.p10) (((29828536641041575149 : ℂ) / (502352943767502963890 : ℂ)) * p.p01 ^ 2 + (-(10608329339036676747 : ℂ) / (100470588753500592778 : ℂ)) * p.p02) ((-(747112355793588493361 : ℂ) / (100470588753500592778000 : ℂ)) * p.p01 * p.p10 ^ 2 + (-(24777982205765003231 : ℂ) / (1004705887535005927780 : ℂ)) * p.p01 * p.p20 + ((356751397368937936283 : ℂ) / (20094117750700118555600 : ℂ)) * p.p10 * p.p11) (((3416211653796320029177 : ℂ) / (20094117750700118555600 : ℂ)) * p.p01 * p.p10 + (-(356751397368937936283 : ℂ) / (4018823550140023711120 : ℂ)) * p.p11) ((-(25533127836553144356 : ℂ) / (50235294376750296389 : ℂ)) * p.p01) (((16846485257919044394 : ℂ) / (251176471883751481945 : ℂ)) * p.p10 ^ 2 + (-(38977873034608988793 : ℂ) / (401882355014002371112 : ℂ)) * p.p20) ((-(100392078042671663321 : ℂ) / (200941177507001185556 : ℂ)) * p.p10) (((684364381816289582475 : ℂ) / (401882355014002371112 : ℂ)))

private lemma deg6Chunk7_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk7 w := by
  unfold deg6Chunk7
  dsimp only
  have hsq := sq22_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk8 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((14088840195826187932661755428493 : ℝ) / (86002325638876290055027821120 : ℝ)) * sq22 w (((1 : ℂ) / (25 : ℂ)) * p.p11 ^ 2 + (-(1567314723577894254950205852981 : ℂ) / (14088840195826187932661755428493 : ℂ)) * p.p22) (((1580324976329447680490300568129 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p01 ^ 2 * p.p10 + ((4654486369195067902470011125566 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p02 * p.p10) ((-(8242939184884537909288286557746 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p01 ^ 2 + ((266056547054532659072407290078 : ℂ) / (70444200979130939663308777142465 : ℂ)) * p.p02) ((-(55260565133256121758177177978803 : ℂ) / (35222100489565469831654388571232500 : ℂ)) * p.p01 * p.p10 ^ 2 + ((31038086643617025439160470176559 : ℂ) / (1761105024478273491582719428561625 : ℂ)) * p.p01 * p.p20 + ((142568181444320965587467801495649 : ℂ) / (7044420097913093966330877714246500 : ℂ)) * p.p10 * p.p11) ((-(541784395108465042039677194363309 : ℂ) / (7044420097913093966330877714246500 : ℂ)) * p.p01 * p.p10 + (-(142568181444320965587467801495649 : ℂ) / (1408884019582618793266175542849300 : ℂ)) * p.p11) (((1895575612740249144984862709088 : ℂ) / (14088840195826187932661755428493 : ℂ)) * p.p01) ((-(6535764814508437739474822427468 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p10 ^ 2 + ((990603858214362057327172106091 : ℂ) / (28177680391652375865323510856986 : ℂ)) * p.p20) (((29628253510038861990028388543569 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p10) (((2937723791354299725342329255499 : ℂ) / (28177680391652375865323510856986 : ℂ))) +
  ((13571095027430228545831190014252923 : ℝ) / (1127107215666095034612940434279440 : ℝ)) * sq22 w (((1 : ℂ) / (5 : ℂ)) * p.p22) ((-(13394259065566636037511654415499197 : ℂ) / (565462292809592856076299583927205125 : ℂ)) * p.p01 ^ 2 * p.p10 + ((27216958809856818240506630218033018 : ℂ) / (339277375685755713645779750356323075 : ℂ)) * p.p02 * p.p10) ((-(9365146726729363859046123764618318 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p01 ^ 2 + ((16435025675596627916853664121153624 : ℂ) / (67855475137151142729155950071264615 : ℂ)) * p.p02) (((464188551396181692988916417333870507 : ℂ) / (16963868784287785682288987517816153750 : ℂ)) * p.p01 * p.p10 ^ 2 + ((23804215471732421142807113974110443 : ℂ) / (1696386878428778568228898751781615375 : ℂ)) * p.p01 * p.p20 + (-(62229636078299197703155567677505196 : ℂ) / (565462292809592856076299583927205125 : ℂ)) * p.p10 * p.p11) ((-(630686419196107079638046849771942093689 : ℂ) / (2615828566537176552208961875247250908250 : ℂ)) * p.p01 * p.p10 + ((62229636078299197703155567677505196 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p11) (((67642724359074893774366959486103918 : ℂ) / (67855475137151142729155950071264615 : ℂ)) * p.p01) ((-(14096047321895596254272545670383077 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p10 ^ 2 + ((33139427552246597023689538457043786613 : ℂ) / (209266285322974124176716950019780072660 : ℂ)) * p.p20) (((700596713471347981641912278449116791 : ℂ) / (678554751371511427291559500712646150 : ℂ)) * p.p10) ((-(85977761604208409763428396352482567 : ℂ) / (18094793369906971394441586685670564 : ℂ))) +
  ((829180625104309594221701417899608719594381 : ℝ) / (66965211303351719736549424006329623251200 : ℝ)) * sq22 w ((0 : ℂ)) ((-(850378058772884441496548577596109112583824 : ℂ) / (103647578138038699277712677237451089949297625 : ℂ)) * p.p01 ^ 2 * p.p10 + ((418609917534123963934715046254302691350224 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p02 * p.p10) ((-(214806811578184241812604493071716371399576 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 ^ 2 + ((165663959989035611708145474322372670548968 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p02) (((1 : ℂ) / (125 : ℂ)) * p.p01 * p.p10 ^ 2 + (-(98429564487045878586190366612220437748432 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 * p.p20 + (-(581777731666937263129630735958914592726793 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p10 * p.p11) ((-(745800276986723978637828679207334684476927 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 * p.p10 + ((581777731666937263129630735958914592726793 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p11) (((837108698199814471190629833968922517734672 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p01) ((-(19839310811299771851932448331467115386396 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)) * p.p10 ^ 2 + ((27013198178053454971947950343336155384563 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)) * p.p20) (((687305002060492042210851670386787186206502 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p10) ((-(667536711670710121294299869774616071488903 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)))

private lemma deg6Chunk8_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk8 w := by
  unfold deg6Chunk8
  dsimp only
  have hsq := sq22_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk9 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((11910781120303747433932604891000638519154732923 : ℝ) / (19178947858662680914347953796017949684218032530 : ℝ)) * sq22 w ((0 : ℂ)) ((-(14992041787568337601109857458664886602639908517 : ℂ) / (14888476400379684292415756113750798148943416153750 : ℂ)) * p.p01 ^ 2 * p.p10 + ((15355843911415676065103603213372617864391673919 : ℂ) / (1701540160043392490561800698714376931307818989000 : ℂ)) * p.p02 * p.p10) ((-(6811854793758968021228957867764911836347100931 : ℂ) / (170154016004339249056180069871437693130781898900 : ℂ)) * p.p01 ^ 2 + ((4005190087935252429902080322428741675254954471 : ℂ) / (23821562240607494867865209782001277038309465846 : ℂ)) * p.p02) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p20 + (-(355016150547296047528344720054830519773337509509 : ℂ) / (5955390560151873716966302445500319259577366461500 : ℂ)) * p.p10 * p.p11) ((-(62870603565471982248613996045570176753316744229 : ℂ) / (680616064017356996224720279485750772523127595600 : ℂ)) * p.p01 * p.p10 + ((355016150547296047528344720054830519773337509509 : ℂ) / (1191078112030374743393260489100063851915473292300 : ℂ)) * p.p11) (((14380584999250789430372443632703679801189218293 : ℂ) / (59553905601518737169663024455003192595773664615 : ℂ)) * p.p01) ((-(24254264810165067724669131644424932849365908339 : ℂ) / (595539056015187371696630244550031925957736646150 : ℂ)) * p.p10 ^ 2 + (-(3532965802343392181780647209331996771750220643 : ℂ) / (238215622406074948678652097820012770383094658460 : ℂ)) * p.p20) (((296122652550670751308759253263336462533797800337 : ℂ) / (476431244812149897357304195640025540766189316920 : ℂ)) * p.p10) ((-(353131721749229651603812378257534978086505647361 : ℂ) / (190572497924859958942921678256010216306475726768 : ℂ))) +
  ((119992849541845113243073766614234393106034739391 : ℝ) / (476431244812149897357304195640025540766189316920 : ℝ)) * sq22 w ((0 : ℂ)) ((-(216551736327582284501962714419891530266109466901 : ℂ) / (74995530963653195776921104133896495691271712119375 : ℂ)) * p.p01 ^ 2 * p.p10 + ((170626485062690518925077594876703968580727678159 : ℂ) / (59996424770922556621536883307117196553017369695500 : ℂ)) * p.p02 * p.p10) (((119975283353225328572229267764306367327321837792528 : ℂ) / (3854770291531774262933744752482279878531366002935875 : ℂ)) * p.p01 ^ 2 + (-(15049937081679986868339510635646004078454506509 : ℂ) / (119992849541845113243073766614234393106034739391 : ℂ)) * p.p02) (((744309075670514111144669650445174438272021293673 : ℂ) / (29998212385461278310768441653558598276508684847750 : ℂ)) * p.p10 * p.p11) (((345759973955823602509870529040396838708919894015969 : ℂ) / (6167632466450838820693991603971647805650185604697400 : ℂ)) * p.p01 * p.p10 + (-(744309075670514111144669650445174438272021293673 : ℂ) / (5999642477092255662153688330711719655301736969550 : ℂ)) * p.p11) ((-(110474561936855904182710978232516753346684054936 : ℂ) / (599964247709225566215368833071171965530173696955 : ℂ)) * p.p01) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2 + (-(14121918664689613211192480587621230491158506692557 : ℂ) / (616763246645083882069399160397164780565018560469740 : ℂ)) * p.p20) ((-(850754993420337661942205090915026972480173961993 : ℂ) / (2399856990836902264861475332284687862120694787820 : ℂ)) * p.p10) (((672304509118591788276871941400214911305521612567441 : ℂ) / (1233526493290167764138798320794329561130037120939480 : ℂ))) +
  ((12472901176659216783633558743420991142058086362096269881 : ℝ) / (136951045391047585845745944767869645194901241315184827520 : ℝ)) * sq22 w ((0 : ℂ)) (((8988455876512579001312288786342925015695311021957911744 : ℂ) / (1559112647082402097954194842927623892757260795262033735125 : ℂ)) * p.p01 ^ 2 * p.p10 + ((1294445153847529583680694217603227310901801739768142477 : ℂ) / (311822529416480419590838968585524778551452159052406747025 : ℂ)) * p.p02 * p.p10) ((-(18879887089771209565930734652009519655847119689325110704 : ℂ) / (1559112647082402097954194842927623892757260795262033735125 : ℂ)) * p.p01 ^ 2 + (-(832926198732958198693045841971399693693178206563366252 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p02) (((1686421282937260814791559610083650734796978261340662224 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p10 * p.p11) ((-(9065354971412394016847878879917587707814507785148611991 : ℂ) / (623645058832960839181677937171049557102904318104813494050 : ℂ)) * p.p01 * p.p10 + (-(1686421282937260814791559610083650734796978261340662224 : ℂ) / (12472901176659216783633558743420991142058086362096269881 : ℂ)) * p.p11) (((4559685955709590475437878603751235090668022230381588044 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p01) (((1 : ℂ) / (5 : ℂ)) * p.p20) ((-(3081667916178399479364905006462299796988741812292437097 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p10) ((-(150922391441571192443963831323239812835646235049087806607 : ℂ) / (124729011766592167836335587434209911420580863620962698810 : ℂ)))

private lemma deg6Chunk9_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk9 w := by
  unfold deg6Chunk9
  dsimp only
  have hsq := sq22_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk10 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((4034572810853304298996780495924287301930942285426510173217 : ℝ) / (12472901176659216783633558743420991142058086362096269881000 : ℝ)) * sq22 w ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p01 ^ 2 * p.p10 + (-(27238455819592911581468998930344383443646408099380063435771 : ℂ) / (1815557764883986934548551223165929285868924028441929577947650 : ℂ)) * p.p02 * p.p10) ((-(6325573882842649523232318007516053980201027835307259141481 : ℂ) / (624629646017650123398899149067796287106176004430489828022150 : ℂ)) * p.p01 ^ 2 + (-(229571223054219837432137223052090629122012025888050404079 : ℂ) / (12103718432559912896990341487772861905792826856279530519651 : ℂ)) * p.p02) (((5887026046477458665003267304481986779505651446557436204373 : ℂ) / (403457281085330429899678049592428730193094228542651017321700 : ℂ)) * p.p10 * p.p11) (((196481712354209313460591179475027657508346229817617776439 : ℂ) / (40345728108533042989967804959242873019309422854265101732170 : ℂ)) * p.p01 * p.p10 + (-(5887026046477458665003267304481986779505651446557436204373 : ℂ) / (80691456217066085979935609918485746038618845708530203464340 : ℂ)) * p.p11) ((-(80292360560572769657664676852983645703657436454178002536 : ℂ) / (4034572810853304298996780495924287301930942285426510173217 : ℂ)) * p.p01) ((0 : ℂ)) ((-(694616576766943935515581509497167493782313545571022892459 : ℂ) / (8069145621706608597993560991848574603861884570853020346434 : ℂ)) * p.p10) (((1224819574779405397991246417307211745829748446801149400627841 : ℂ) / (9331966911503692843579553287072876529366269506191518030650921 : ℂ))) +
  ((5508202704168319799372702624996096723449156539123580636220848747 : ℝ) / (53752129410261270779018226933539768809149712355663143856549304960 : ℝ)) * sq22 w ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p02 * p.p10) (((665010261957206260253971784996368407873277259595114988645274826 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p01 ^ 2 + (-(1919098503810432035216253878736675334945882167755859212549205204 : ℂ) / (27541013520841598996863513124980483617245782695617903181104243735 : ℂ)) * p.p02) (((31138908279626039964247712161564682832625615926967428535518731622 : ℂ) / (688525338021039974921587828124512090431144567390447579527606093375 : ℂ)) * p.p10 * p.p11) ((-(51408493691685428799752125112624709885691469647233099862721279019 : ℂ) / (1377050676042079949843175656249024180862289134780895159055212186750 : ℂ)) * p.p01 * p.p10 + (-(31138908279626039964247712161564682832625615926967428535518731622 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p11) (((1196250327800679680040402531474418913180851482255520859747091852 : ℂ) / (27541013520841598996863513124980483617245782695617903181104243735 : ℂ)) * p.p01) ((0 : ℂ)) ((-(26121979696023897736526168246679926333458745519162576282167480947 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p10) (((49148805182575487228296230978682475457034929553374679706416138703 : ℂ) / (55082027041683197993727026249960967234491565391235806362208487470 : ℂ))) +
  ((8633355614842648850875896918326514588251885386695833852262725639200483 : ℝ) / (22649729519540131015020553193983949726822931688876163576140130047664000 : ℝ)) * sq22 w ((0 : ℂ)) ((0 : ℂ)) (((124104875890572167016435908268097670067712917944833327493799311050188 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p01 ^ 2 + (-(314783520640451774707584149515064292464045997088873873771925417409964 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p02) (((4657573541503555453937267552039933054427843005531342614612674716613061 : ℂ) / (647501671113198663815692268874488594118891404002187538919704422940036225 : ℂ)) * p.p10 * p.p11) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p10 + (-(4657573541503555453937267552039933054427843005531342614612674716613061 : ℂ) / (129500334222639732763138453774897718823778280800437507783940884588007245 : ℂ)) * p.p11) ((-(427568296477887160054028762931909106362627821120956943717668209926708 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p01) ((0 : ℂ)) ((-(3529253289701551905869448095613850519497603954066487731293082522162592 : ℂ) / (43166778074213244254379484591632572941259426933479169261313628196002415 : ℂ)) * p.p10) ((-(4494965136813706446609281967180238826313735290201025220866657756609231 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)))

private lemma deg6Chunk10_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk10 w := by
  unfold deg6Chunk10
  dsimp only
  have hsq := sq22_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk11 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((1679284595774669059198744412241604714157688306090798945004948933716148439 : ℝ) / (3453342245937059540350358767330605835300754154678333540905090255680193200 : ℝ)) * sq22 w ((0 : ℂ)) ((0 : ℂ)) ((-(173470145145814165517863466698492660637681220721645294709561429315976553251 : ℂ) / (21578807055704497410703865697304620576926294733266766443313593798252507441150 : ℂ)) * p.p01 ^ 2 + ((479118428064847336320238522135410333004359976916835015376055217572701228 : ℂ) / (8396422978873345295993722061208023570788441530453994725024744668580742195 : ℂ)) * p.p02) ((-(1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (64736421167113492232111597091913861730778884199800299329940781394757522323450 : ℂ)) * p.p10 * p.p11) (((1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (12947284233422698446422319418382772346155776839960059865988156278951504464690 : ℂ)) * p.p11) (((259002091288769381214481679534903876645003337209539354482314075004672107 : ℂ) / (8396422978873345295993722061208023570788441530453994725024744668580742195 : ℂ)) * p.p01) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((-(1069076084030124723723137344852233666199143312069981789130184138998893638585 : ℂ) / (863152282228179896428154627892184823077051789330670657732543751930100297646 : ℂ))) +
  ((62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℝ) / (887320546130568933528142957473165998123209239431929436149054976984143105980088000 : ℝ)) * sq22 w ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p01 ^ 2 + ((643669026287407389478191420238162555744863255474006557749906053496314759233756 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p02) (((254520730384606530092756123213018467354255945034655814328858977942329552718918 : ℂ) / (310534234348399703704639764265714914627858257449110682058402927886717754944207635 : ℂ)) * p.p10 * p.p11) ((-(254520730384606530092756123213018467354255945034655814328858977942329552718918 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p11) ((-(6064390272385378735598155791911484978425407911702829537142676623868187652586286 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((-(35003240639190084010328130994776370812168928208678021514716732725484186522078877 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ))) +
  ((74734105693334681273391823815369017941130426927032890159941535310370001144289551 : ℝ) / (1242136937393598814818559057062859658511433029796442728233611711546871019776830540 : ℝ)) * sq22 w ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p02) ((-(1535908882934282326847744456107135122249815519186966382382659896667407066010944279 : ℂ) / (96033325815935065436308493602749188054352598601237263855524872873825451470412073035 : ℂ)) * p.p10 * p.p11) (((1535908882934282326847744456107135122249815519186966382382659896667407066010944279 : ℂ) / (19206665163187013087261698720549837610870519720247452771104974574765090294082414607 : ℂ)) * p.p11) ((-(24461734316437326494587364611426019992987317053128730775527749101505769897585569 : ℂ) / (747341056933346812733918238153690179411304269270328901599415353103700011442895510 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((-(125006477070232036052196283019312015889273536800937049544355321519234232390993533 : ℂ) / (149468211386669362546783647630738035882260853854065780319883070620740002288579102 : ℂ)))

private lemma deg6Chunk11_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk11 w := by
  unfold deg6Chunk11
  dsimp only
  have hsq := sq22_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _ _))
noncomputable def deg6Chunk12 (w : Fin 5 → ℂ) : ℝ :=
  let p := ps5Of w
  ((638098606208574807274897471249669066998423461802932631595989262570747226874067439 : ℝ) / (5978728455466774501871345905229521435290434154162631212795322824829600091543164080 : ℝ)) * sq22 w ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((40221733005193494462604711773109132763647410411477492028385412455904124832843558626 : ℂ) / (4099783544890093136741216252779123755464870742083842158004231012017050932665883295575 : ℂ)) * p.p10 * p.p11) ((-(40221733005193494462604711773109132763647410411477492028385412455904124832843558626 : ℂ) / (819956708978018627348243250555824751092974148416768431600846202403410186533176659115 : ℂ)) * p.p11) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ))) +
  ((17505609214334686227948303275649255711702817983656178195809569267170019085435351407556131 : ℝ) / (151724789429292566804518931082849811942243936423038830583420581292727020916099009002639600 : ℝ)) * sq22 w ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ) / (25 : ℂ)) * p.p10 * p.p11) (((1 : ℂ) / (5 : ℂ)) * p.p11) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))

private lemma deg6Chunk12_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6Chunk12 w := by
  unfold deg6Chunk12
  dsimp only
  have hsq := sq22_nonneg w
  have hm : ∀ (c x : ℝ), 0 ≤ c → 0 ≤ x → 0 ≤ c * x := fun _ _ hc hx => mul_nonneg hc hx
  repeat (first | apply add_nonneg | exact hm _ _ (by norm_num) (hsq _ _ _ _ _ _ _ _ _))


/-- The 35-square nonnegative residual part of the global degree-6 SOS certificate. -/
noncomputable def deg6GlobalSosRest (w : Fin 5 → ℂ) : ℝ :=
  deg6Chunk0 w + deg6Chunk1 w + deg6Chunk2 w + deg6Chunk3 w + deg6Chunk4 w + deg6Chunk5 w + deg6Chunk6 w + deg6Chunk7 w + deg6Chunk8 w + deg6Chunk9 w + deg6Chunk10 w + deg6Chunk11 w + deg6Chunk12 w

lemma deg6GlobalSosRest_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6GlobalSosRest w := by
  unfold deg6GlobalSosRest
  have h0 := deg6Chunk0_nonneg w
  have h1 := deg6Chunk1_nonneg w
  have h2 := deg6Chunk2_nonneg w
  have h3 := deg6Chunk3_nonneg w
  have h4 := deg6Chunk4_nonneg w
  have h5 := deg6Chunk5_nonneg w
  have h6 := deg6Chunk6_nonneg w
  have h7 := deg6Chunk7_nonneg w
  have h8 := deg6Chunk8_nonneg w
  have h9 := deg6Chunk9_nonneg w
  have h10 := deg6Chunk10_nonneg w
  have h11 := deg6Chunk11_nonneg w
  have h12 := deg6Chunk12_nonneg w
  linarith

/-- The final uniqueness square `(1 / 1250) * ∑ j, ‖(5 * w j - p_{1,0}) * conj(w j) * p_{1,1}‖^2`. -/
noncomputable def deg6GlobalUniqSq (w : Fin 5 → ℂ) : ℝ :=
  ((1 : ℝ) / (1250 : ℝ)) *
    ∑ j : Fin 5, ‖(5 * w j - psum5 w 1 0) * starRingEnd ℂ (w j) * psum5 w 1 1‖ ^ 2

lemma deg6GlobalUniqSq_nonneg (w : Fin 5 → ℂ) : 0 ≤ deg6GlobalUniqSq w := by
  unfold deg6GlobalUniqSq
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private noncomputable def deg6Chunk0Alg (p : PS5) : ℂ :=
  ((3843 : ℂ) / (8 : ℂ)) * qf40 p (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p30 + (-(133172707 : ℂ) / (888885900 : ℂ)) * p.p40) ((-(84078511 : ℂ) / (9259228125 : ℂ)) * p.p10 ^ 3) (((37132 : ℂ) / (480375 : ℂ)) * p.p10 ^ 2) ((-(130459949 : ℂ) / (370369125 : ℂ)) * p.p10) (((296821 : ℂ) / (416340 : ℂ))) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p03 + (-(133172707 : ℂ) / (888885900 : ℂ)) * p.p04) ((-(84078511 : ℂ) / (9259228125 : ℂ)) * p.p01 ^ 3) (((37132 : ℂ) / (480375 : ℂ)) * p.p01 ^ 2) ((-(130459949 : ℂ) / (370369125 : ℂ)) * p.p01) (((296821 : ℂ) / (416340 : ℂ))) +
  ((7428051278471 : ℂ) / (65791778774400 : ℂ)) * qf40 p (((1 : ℂ) / (5 : ℂ)) * p.p40) (((34178761309596 : ℂ) / (4642532049044375 : ℂ)) * p.p10 ^ 3) ((-(8570558400876 : ℂ) / (185701281961775 : ℂ)) * p.p10 ^ 2) (((26140119823884 : ℂ) / (185701281961775 : ℂ)) * p.p10) ((-(10921269104291 : ℂ) / (7428051278471 : ℂ))) (((1 : ℂ) / (5 : ℂ)) * p.p04) (((34178761309596 : ℂ) / (4642532049044375 : ℂ)) * p.p01 ^ 3) ((-(8570558400876 : ℂ) / (185701281961775 : ℂ)) * p.p01 ^ 2) (((26140119823884 : ℂ) / (185701281961775 : ℂ)) * p.p01) ((-(10921269104291 : ℂ) / (7428051278471 : ℂ))) +
  ((146822268797023673 : ℂ) / (954504589283523500 : ℂ)) * qf40 p ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p10 ^ 3) ((-(575409481508417803 : ℂ) / (22023340319553550950 : ℂ)) * p.p10 ^ 2) (((21627311544653603 : ℂ) / (146822268797023673 : ℂ)) * p.p10) ((-(954343477613332325 : ℂ) / (880933612782142038 : ℂ))) ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p01 ^ 3) ((-(575409481508417803 : ℂ) / (22023340319553550950 : ℂ)) * p.p01 ^ 2) (((21627311544653603 : ℂ) / (146822268797023673 : ℂ)) * p.p01) ((-(954343477613332325 : ℂ) / (880933612782142038 : ℂ)))
private noncomputable def deg6Chunk1Alg (p : PS5) : ℂ :=
  ((96464077245487720049731 : ℂ) / (679199815455031511298000 : ℂ)) * qf40 p ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2) ((-(32746830748832530096056 : ℂ) / (482320386227438600248655 : ℂ)) * p.p10) ((-(63717246496655189953675 : ℂ) / (96464077245487720049731 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p01 ^ 2) ((-(32746830748832530096056 : ℂ) / (482320386227438600248655 : ℂ)) * p.p01) ((-(63717246496655189953675 : ℂ) / (96464077245487720049731 : ℂ))) +
  ((208719320201019710168103 : ℂ) / (3858563089819508801989240 : ℂ)) * qf40 p ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((-(1 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((-(1 : ℂ)))
private noncomputable def deg6Chunk2Alg (p : PS5) : ℂ :=
  ((429973 : ℂ) / (40 : ℂ)) * qf31 p (((1 : ℂ) / (625 : ℂ)) * p.p01 * p.p10 ^ 3 + (-(100284 : ℂ) / (10749325 : ℂ)) * p.p01 * p.p10 * p.p20 + ((23963 : ℂ) / (2149865 : ℂ)) * p.p01 * p.p30) ((-(137422 : ℂ) / (53746625 : ℂ)) * p.p01 * p.p10 ^ 2) (((159133 : ℂ) / (10749325 : ℂ)) * p.p01 * p.p10 + ((28901921 : ℂ) / (19890550980 : ℂ)) * p.p11) ((-(246189619 : ℂ) / (8287729575 : ℂ)) * p.p01) ((-(4096324133 : ℂ) / (1243159436250 : ℂ)) * p.p10 ^ 3 + ((36470549 : ℂ) / (1934878500 : ℂ)) * p.p10 * p.p20 + (-(9077 : ℂ) / (429973 : ℂ)) * p.p30) (((49 : ℂ) / (429973 : ℂ)) * p.p10 ^ 2 + ((66408 : ℂ) / (2149865 : ℂ)) * p.p20) ((-(74706 : ℂ) / (2149865 : ℂ)) * p.p10) (((203583884 : ℂ) / (4972637745 : ℂ))) (((1 : ℂ) / (625 : ℂ)) * p.p10 * p.p01 ^ 3 + (-(100284 : ℂ) / (10749325 : ℂ)) * p.p10 * p.p01 * p.p02 + ((23963 : ℂ) / (2149865 : ℂ)) * p.p10 * p.p03) ((-(137422 : ℂ) / (53746625 : ℂ)) * p.p10 * p.p01 ^ 2) (((159133 : ℂ) / (10749325 : ℂ)) * p.p10 * p.p01 + ((28901921 : ℂ) / (19890550980 : ℂ)) * p.p11) ((-(246189619 : ℂ) / (8287729575 : ℂ)) * p.p10) ((-(4096324133 : ℂ) / (1243159436250 : ℂ)) * p.p01 ^ 3 + ((36470549 : ℂ) / (1934878500 : ℂ)) * p.p01 * p.p02 + (-(9077 : ℂ) / (429973 : ℂ)) * p.p03) (((49 : ℂ) / (429973 : ℂ)) * p.p01 ^ 2 + ((66408 : ℂ) / (2149865 : ℂ)) * p.p02) ((-(74706 : ℂ) / (2149865 : ℂ)) * p.p01) (((203583884 : ℂ) / (4972637745 : ℂ))) +
  ((1247430797 : ℂ) / (3439784 : ℂ)) * qf31 p (((1 : ℂ) / (125 : ℂ)) * p.p01 * p.p10 * p.p20 + (-(1421988736 : ℂ) / (31185769925 : ℂ)) * p.p01 * p.p30) (((3418329171 : ℂ) / (779644248125 : ℂ)) * p.p01 * p.p10 ^ 2) (((6097102608742 : ℂ) / (1803317145913125 : ℂ)) * p.p01 * p.p10 + (-(3512029469386 : ℂ) / (24044228612175 : ℂ)) * p.p11) (((365301500648 : ℂ) / (8014742870725 : ℂ)) * p.p01) ((-(3372475930997 : ℂ) / (601105715304375 : ℂ)) * p.p10 ^ 3 + (-(7738487246 : ℂ) / (467786548875 : ℂ)) * p.p10 * p.p20 + ((28210362358989 : ℂ) / (160294857414500 : ℂ)) * p.p30) (((2523749593 : ℂ) / (155928849625 : ℂ)) * p.p10 ^ 2 + ((760522558 : ℂ) / (31185769925 : ℂ)) * p.p20) ((-(3660624882 : ℂ) / (31185769925 : ℂ)) * p.p10) (((88015276750091 : ℂ) / (288530743346100 : ℂ))) (((1 : ℂ) / (125 : ℂ)) * p.p10 * p.p01 * p.p02 + (-(1421988736 : ℂ) / (31185769925 : ℂ)) * p.p10 * p.p03) (((3418329171 : ℂ) / (779644248125 : ℂ)) * p.p10 * p.p01 ^ 2) (((6097102608742 : ℂ) / (1803317145913125 : ℂ)) * p.p10 * p.p01 + (-(3512029469386 : ℂ) / (24044228612175 : ℂ)) * p.p11) (((365301500648 : ℂ) / (8014742870725 : ℂ)) * p.p10) ((-(3372475930997 : ℂ) / (601105715304375 : ℂ)) * p.p01 ^ 3 + (-(7738487246 : ℂ) / (467786548875 : ℂ)) * p.p01 * p.p02 + ((28210362358989 : ℂ) / (160294857414500 : ℂ)) * p.p03) (((2523749593 : ℂ) / (155928849625 : ℂ)) * p.p01 ^ 2 + ((760522558 : ℂ) / (31185769925 : ℂ)) * p.p02) ((-(3660624882 : ℂ) / (31185769925 : ℂ)) * p.p01) (((88015276750091 : ℂ) / (288530743346100 : ℂ))) +
  ((13719061871 : ℂ) / (49897231880 : ℂ)) * qf31 p (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p30) (((1007816986 : ℂ) / (68595309355 : ℂ)) * p.p01 * p.p10 ^ 2) (((666192864007129 : ℂ) / (3966523763452875 : ℂ)) * p.p01 * p.p10 + ((93828957579953 : ℂ) / (317321901076230 : ℂ)) * p.p11) ((-(98956086775388 : ℂ) / (52886983512705 : ℂ)) * p.p01) ((-(1987906111480549 : ℂ) / (7933047526905750 : ℂ)) * p.p10 ^ 3 + ((16994923520677 : ℂ) / (12347155683900 : ℂ)) * p.p10 * p.p20 + (-(339379224807889 : ℂ) / (176289945042350 : ℂ)) * p.p30) (((24699404726475569 : ℂ) / (15866095053811500 : ℂ)) * p.p10 ^ 2 + (-(211785380581 : ℂ) / (68595309355 : ℂ)) * p.p20) ((-(1490458304746 : ℂ) / (205785928065 : ℂ)) * p.p10) (((3191046125974033 : ℂ) / (158660950538115 : ℂ))) (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p03) (((1007816986 : ℂ) / (68595309355 : ℂ)) * p.p10 * p.p01 ^ 2) (((666192864007129 : ℂ) / (3966523763452875 : ℂ)) * p.p10 * p.p01 + ((93828957579953 : ℂ) / (317321901076230 : ℂ)) * p.p11) ((-(98956086775388 : ℂ) / (52886983512705 : ℂ)) * p.p10) ((-(1987906111480549 : ℂ) / (7933047526905750 : ℂ)) * p.p01 ^ 3 + ((16994923520677 : ℂ) / (12347155683900 : ℂ)) * p.p01 * p.p02 + (-(339379224807889 : ℂ) / (176289945042350 : ℂ)) * p.p03) (((24699404726475569 : ℂ) / (15866095053811500 : ℂ)) * p.p01 ^ 2 + (-(211785380581 : ℂ) / (68595309355 : ℂ)) * p.p02) ((-(1490458304746 : ℂ) / (205785928065 : ℂ)) * p.p01) (((3191046125974033 : ℂ) / (158660950538115 : ℂ)))
private noncomputable def deg6Chunk3Alg (p : PS5) : ℂ :=
  ((165799106397183353968013 : ℂ) / (73396555718931999000 : ℂ)) * qf31 p ((0 : ℂ)) ((-(417269513591307436734 : ℂ) / (828995531985916769840065 : ℂ)) * p.p01 * p.p10 ^ 2) ((-(22413345482211192445018 : ℂ) / (4144977659929583849200325 : ℂ)) * p.p01 * p.p10 + (-(9156823725024123619965 : ℂ) / (1326392851177466831744104 : ℂ)) * p.p11) (((94250309128962543559983 : ℂ) / (1657991063971833539680130 : ℂ)) * p.p01) (((1 : ℂ) / (125 : ℂ)) * p.p10 ^ 3 + (-(178513680501945723428894 : ℂ) / (4144977659929583849200325 : ℂ)) * p.p10 * p.p20 + ((13278210023104038138789 : ℂ) / (236855866281690505668590 : ℂ)) * p.p30) ((-(65081288300383873987855 : ℂ) / (1326392851177466831744104 : ℂ)) * p.p10 ^ 2 + ((63627246643117794204825 : ℂ) / (663196425588733415872052 : ℂ)) * p.p20) (((37995547747644800741328 : ℂ) / (165799106397183353968013 : ℂ)) * p.p10) ((-(433795953975482881718601 : ℂ) / (663196425588733415872052 : ℂ))) ((0 : ℂ)) ((-(417269513591307436734 : ℂ) / (828995531985916769840065 : ℂ)) * p.p10 * p.p01 ^ 2) ((-(22413345482211192445018 : ℂ) / (4144977659929583849200325 : ℂ)) * p.p10 * p.p01 + (-(9156823725024123619965 : ℂ) / (1326392851177466831744104 : ℂ)) * p.p11) (((94250309128962543559983 : ℂ) / (1657991063971833539680130 : ℂ)) * p.p10) (((1 : ℂ) / (125 : ℂ)) * p.p01 ^ 3 + (-(178513680501945723428894 : ℂ) / (4144977659929583849200325 : ℂ)) * p.p01 * p.p02 + ((13278210023104038138789 : ℂ) / (236855866281690505668590 : ℂ)) * p.p03) ((-(65081288300383873987855 : ℂ) / (1326392851177466831744104 : ℂ)) * p.p01 ^ 2 + ((63627246643117794204825 : ℂ) / (663196425588733415872052 : ℂ)) * p.p02) (((37995547747644800741328 : ℂ) / (165799106397183353968013 : ℂ)) * p.p01) ((-(433795953975482881718601 : ℂ) / (663196425588733415872052 : ℂ))) +
  ((1386967881635384486235197 : ℂ) / (8289955319859167698400650 : ℂ)) * qf31 p ((0 : ℂ)) ((-(404998248326804772503711 : ℂ) / (693483940817692243117598500 : ℂ)) * p.p01 * p.p10 ^ 2) (((61837954884695196408335382167 : ℂ) / (6416113420445288633324021322000 : ℂ)) * p.p01 * p.p10 + ((28617989286615975153833198921 : ℂ) / (1026578147271246181331843411520 : ℂ)) * p.p11) ((-(3803797195943866124940983849 : ℂ) / (128322268408905772666480426440 : ℂ)) * p.p01) (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p20 + (-(271972667392095114243997705717 : ℂ) / (2566445368178115453329608528800 : ℂ)) * p.p30) (((56176782620581008069466180927 : ℂ) / (1710963578785410302219739019200 : ℂ)) * p.p10 ^ 2 + (-(109503693924036802302925639 : ℂ) / (998616874777476830089341840 : ℂ)) * p.p20) ((-(5260188833312936194408631 : ℂ) / (24965421869436920752233546 : ℂ)) * p.p10) (((38927564209800927555207529549 : ℂ) / (256644536817811545332960852880 : ℂ))) ((0 : ℂ)) ((-(404998248326804772503711 : ℂ) / (693483940817692243117598500 : ℂ)) * p.p10 * p.p01 ^ 2) (((61837954884695196408335382167 : ℂ) / (6416113420445288633324021322000 : ℂ)) * p.p10 * p.p01 + ((28617989286615975153833198921 : ℂ) / (1026578147271246181331843411520 : ℂ)) * p.p11) ((-(3803797195943866124940983849 : ℂ) / (128322268408905772666480426440 : ℂ)) * p.p10) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p02 + (-(271972667392095114243997705717 : ℂ) / (2566445368178115453329608528800 : ℂ)) * p.p03) (((56176782620581008069466180927 : ℂ) / (1710963578785410302219739019200 : ℂ)) * p.p01 ^ 2 + (-(109503693924036802302925639 : ℂ) / (998616874777476830089341840 : ℂ)) * p.p02) ((-(5260188833312936194408631 : ℂ) / (24965421869436920752233546 : ℂ)) * p.p01) (((38927564209800927555207529549 : ℂ) / (256644536817811545332960852880 : ℂ))) +
  ((290847825803353922891474853921724343 : ℂ) / (1899580203710713933936443048676608000 : ℂ)) * qf31 p ((0 : ℂ)) (((6428826709256709778268011295833128 : ℂ) / (7271195645083848072286871348043108575 : ℂ)) * p.p01 * p.p10 ^ 2) (((11992995574160790896294816938530638 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p01 * p.p10 + (-(223787668551878551930344366114269903 : ℂ) / (2908478258033539228914748539217243430 : ℂ)) * p.p11) (((68011045124684679300457461103789436 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p01) (((1 : ℂ) / (5 : ℂ)) * p.p30) ((-(54890795531602266719473702708512699 : ℂ) / (14542391290167696144573742696086217150 : ℂ)) * p.p10 ^ 2 + ((33181754829110690202265512206535394 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p20) ((-(59049932189043440836095339178115632 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p10) ((-(285760572943452945606007594814361070 : ℂ) / (290847825803353922891474853921724343 : ℂ))) ((0 : ℂ)) (((6428826709256709778268011295833128 : ℂ) / (7271195645083848072286871348043108575 : ℂ)) * p.p10 * p.p01 ^ 2) (((11992995574160790896294816938530638 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p10 * p.p01 + (-(223787668551878551930344366114269903 : ℂ) / (2908478258033539228914748539217243430 : ℂ)) * p.p11) (((68011045124684679300457461103789436 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p10) (((1 : ℂ) / (5 : ℂ)) * p.p03) ((-(54890795531602266719473702708512699 : ℂ) / (14542391290167696144573742696086217150 : ℂ)) * p.p01 ^ 2 + ((33181754829110690202265512206535394 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p02) ((-(59049932189043440836095339178115632 : ℂ) / (1454239129016769614457374269608621715 : ℂ)) * p.p01) ((-(285760572943452945606007594814361070 : ℂ) / (290847825803353922891474853921724343 : ℂ)))
private noncomputable def deg6Chunk4Alg (p : PS5) : ℂ :=
  ((890306664149377095050675871858779029 : ℂ) / (11633913032134156915658994156868973720 : ℂ)) * qf31 p ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p01 * p.p10 ^ 2) ((-(3228195928710399607670679125615598263527 : ℂ) / (514819828544377305213053322902338973519250 : ℂ)) * p.p01 * p.p10 + (-(5225806102454704142663596707721961107201 : ℂ) / (411855862835501844170442658321871178815400 : ℂ)) * p.p11) (((8502662858353543113088164065109793022 : ℂ) / (5720220317159747835700592476692655261325 : ℂ)) * p.p01) ((0 : ℂ)) (((8663357016083924509827085244770320648583 : ℂ) / (2059279314177509220852213291609355894077000 : ℂ)) * p.p10 ^ 2 + (-(527900467816371609140891019723303521 : ℂ) / (22257666603734427376266896796469475725 : ℂ)) * p.p20) ((-(1132134104195699726401183992993841061 : ℂ) / (66772999811203282128800690389408427175 : ℂ)) * p.p10) ((-(28378429040268114853363050606951043665553 : ℂ) / (41185586283550184417044265832187117881540 : ℂ))) ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p10 * p.p01 ^ 2) ((-(3228195928710399607670679125615598263527 : ℂ) / (514819828544377305213053322902338973519250 : ℂ)) * p.p10 * p.p01 + (-(5225806102454704142663596707721961107201 : ℂ) / (411855862835501844170442658321871178815400 : ℂ)) * p.p11) (((8502662858353543113088164065109793022 : ℂ) / (5720220317159747835700592476692655261325 : ℂ)) * p.p10) ((0 : ℂ)) (((8663357016083924509827085244770320648583 : ℂ) / (2059279314177509220852213291609355894077000 : ℂ)) * p.p01 ^ 2 + (-(527900467816371609140891019723303521 : ℂ) / (22257666603734427376266896796469475725 : ℂ)) * p.p02) ((-(1132134104195699726401183992993841061 : ℂ) / (66772999811203282128800690389408427175 : ℂ)) * p.p01) ((-(28378429040268114853363050606951043665553 : ℂ) / (41185586283550184417044265832187117881540 : ℂ))) +
  ((7546722439273364894258168920836268976063434813 : ℂ) / (60967847087265008996238967596703234342401292800 : ℂ)) * qf31 p ((0 : ℂ)) ((0 : ℂ)) ((-(10727640702009871465181139516464682465763896104 : ℂ) / (943340304909170611782271115104533622007929351625 : ℂ)) * p.p01 * p.p10 + ((8555019120697186674195555858426464672793725503 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p11) ((-(13430758758080781771253812607108338300916642452 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p01) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2 + (-(14781413539912607113357983676741898624716033998 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p20) ((-(16858900471650388232285305871250472872271604856 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p10) (((9510082154589637436591841208957582710557277842 : ℂ) / (37733612196366824471290844604181344880317174065 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((-(10727640702009871465181139516464682465763896104 : ℂ) / (943340304909170611782271115104533622007929351625 : ℂ)) * p.p10 * p.p01 + ((8555019120697186674195555858426464672793725503 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p11) ((-(13430758758080781771253812607108338300916642452 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p10) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p01 ^ 2 + (-(14781413539912607113357983676741898624716033998 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p02) ((-(16858900471650388232285305871250472872271604856 : ℂ) / (188668060981834122356454223020906724401585870325 : ℂ)) * p.p01) (((9510082154589637436591841208957582710557277842 : ℂ) / (37733612196366824471290844604181344880317174065 : ℂ))) +
  ((27585114191086904450968592424682498185432796981183 : ℂ) / (452803346356401893655490135250176138563806088780000 : ℂ)) * qf31 p ((0 : ℂ)) ((0 : ℂ)) ((-(56736697030329903470464323185511739557433258799372 : ℂ) / (177234358677733361097473206328585050841405720604100775 : ℂ)) * p.p01 * p.p10 + ((5939425759578664554265398724147729413088054892121277 : ℂ) / (106340615206640016658483923797151030504843432362460465 : ℂ)) * p.p11) (((1755290786804365758006389449354265579407335031445694 : ℂ) / (35446871735546672219494641265717010168281144120820155 : ℂ)) * p.p01) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p20) (((5067032551455778060571036068675478684011258883101 : ℂ) / (137925570955434522254842962123412490927163984905915 : ℂ)) * p.p10) ((-(36209893167401180334270227671032991098979127281423207 : ℂ) / (21268123041328003331696784759430206100968686472492093 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((-(56736697030329903470464323185511739557433258799372 : ℂ) / (177234358677733361097473206328585050841405720604100775 : ℂ)) * p.p10 * p.p01 + ((5939425759578664554265398724147729413088054892121277 : ℂ) / (106340615206640016658483923797151030504843432362460465 : ℂ)) * p.p11) (((1755290786804365758006389449354265579407335031445694 : ℂ) / (35446871735546672219494641265717010168281144120820155 : ℂ)) * p.p10) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p02) (((5067032551455778060571036068675478684011258883101 : ℂ) / (137925570955434522254842962123412490927163984905915 : ℂ)) * p.p01) ((-(36209893167401180334270227671032991098979127281423207 : ℂ) / (21268123041328003331696784759430206100968686472492093 : ℂ)))
private noncomputable def deg6Chunk5Alg (p : PS5) : ℂ :=
  ((722821177001660639643421463949981965427653248994120877911 : ℂ) / (14757950578377501511864398944568620013462171543262263332700 : ℂ)) * qf31 p ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p10 + (-(18389058346981799545573584363694382236830913160167498329 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p11) ((-(920194139376900424846780154465063388613543505053501517223 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) (((204350516557410940987096059695133038284391040758339291553 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p10) ((-(2157052026840171275168428176666303129144629618521153787645 : ℂ) / (2891284708006642558573685855799927861710612995976483511644 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p01 + (-(18389058346981799545573584363694382236830913160167498329 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p11) ((-(920194139376900424846780154465063388613543505053501517223 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) (((204350516557410940987096059695133038284391040758339291553 : ℂ) / (14456423540033212792868429278999639308553064979882417558220 : ℂ)) * p.p01) ((-(2157052026840171275168428176666303129144629618521153787645 : ℂ) / (2891284708006642558573685855799927861710612995976483511644 : ℂ))) +
  ((102209634371393529891429437636926498474899136040928777212687111051 : ℂ) / (2062437807734611930993320472569077901651742199929508202174205204800 : ℂ)) * qf31 p ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p11) ((-(8724798884898581876756923029565031895398828253937068113511177333 : ℂ) / (511048171856967649457147188184632492374495680204643886063435555255 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) (((27009399292940765273882122277509376257790401342960596666505710033 : ℂ) / (511048171856967649457147188184632492374495680204643886063435555255 : ℂ)) * p.p10) ((-(120494234779435713288554636884870842837290709129952305765681643751 : ℂ) / (102209634371393529891429437636926498474899136040928777212687111051 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p11) ((-(8724798884898581876756923029565031895398828253937068113511177333 : ℂ) / (511048171856967649457147188184632492374495680204643886063435555255 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) (((27009399292940765273882122277509376257790401342960596666505710033 : ℂ) / (511048171856967649457147188184632492374495680204643886063435555255 : ℂ)) * p.p01) ((-(120494234779435713288554636884870842837290709129952305765681643751 : ℂ) / (102209634371393529891429437636926498474899136040928777212687111051 : ℂ))) +
  ((323122750192507353267940548736704427826055429682844158611737999753 : ℂ) / (3270708299884592956525742004381647951196772353309720870805987553632 : ℂ)) * qf31 p ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((313675642703488569573495641560350636381932397036758991467734197022861 : ℂ) / (6228191009960579234239554076899977846347218407136821157241249945239075 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((-(1559313844695604416421406456940346205651376078464123222915984186070676 : ℂ) / (1245638201992115846847910815379995569269443681427364231448249989047815 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((313675642703488569573495641560350636381932397036758991467734197022861 : ℂ) / (6228191009960579234239554076899977846347218407136821157241249945239075 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((-(1559313844695604416421406456940346205651376078464123222915984186070676 : ℂ) / (1245638201992115846847910815379995569269443681427364231448249989047815 : ℂ)))
private noncomputable def deg6Chunk6Alg (p : PS5) : ℂ :=
  ((5064747448008083839426829202455749746440907134538367428904877026130546857 : ℂ) / (153661928597747410867158278185276253425078572540879651591456118648938458400 : ℂ)) * qf31 p ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ)))
private noncomputable def deg6Chunk7Alg (p : PS5) : ℂ :=
  ((3899 : ℂ) / (5 : ℂ)) * qf22 p (((1 : ℂ) / (625 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 + (-(5871 : ℂ) / (557000 : ℂ)) * p.p01 ^ 2 * p.p20 + ((7732433 : ℂ) / (1127298375 : ℂ)) * p.p02 * p.p20 + (-(169 : ℂ) / (38990 : ℂ)) * p.p11 ^ 2 + ((10441 : ℂ) / (155960 : ℂ)) * p.p22) ((-(37353 : ℂ) / (3899000 : ℂ)) * p.p01 ^ 2 * p.p10 + ((2712 : ℂ) / (97475 : ℂ)) * p.p02 * p.p10) (((17917 : ℂ) / (389900 : ℂ)) * p.p01 ^ 2 + (-(9361 : ℂ) / (77980 : ℂ)) * p.p02) ((-(1918303559 : ℂ) / (180367740000 : ℂ)) * p.p01 * p.p10 ^ 2 + ((39467 : ℂ) / (779800 : ℂ)) * p.p01 * p.p20 + (-(84291623 : ℂ) / (36073548000 : ℂ)) * p.p10 * p.p11) (((1422264463 : ℂ) / (36073548000 : ℂ)) * p.p01 * p.p10 + ((84291623 : ℂ) / (7214709600 : ℂ)) * p.p11) ((-(7513 : ℂ) / (38990 : ℂ)) * p.p01) (((14719 : ℂ) / (389900 : ℂ)) * p.p10 ^ 2 + (-(5503 : ℂ) / (38990 : ℂ)) * p.p20) ((-(27113 : ℂ) / (155960 : ℂ)) * p.p10) (((17035 : ℂ) / (31192 : ℂ))) (((1 : ℂ) / (625 : ℂ)) * p.p10 ^ 2 * p.p01 ^ 2 + (-(5871 : ℂ) / (557000 : ℂ)) * p.p10 ^ 2 * p.p02 + ((7732433 : ℂ) / (1127298375 : ℂ)) * p.p20 * p.p02 + (-(169 : ℂ) / (38990 : ℂ)) * p.p11 ^ 2 + ((10441 : ℂ) / (155960 : ℂ)) * p.p22) ((-(37353 : ℂ) / (3899000 : ℂ)) * p.p10 ^ 2 * p.p01 + ((2712 : ℂ) / (97475 : ℂ)) * p.p20 * p.p01) (((17917 : ℂ) / (389900 : ℂ)) * p.p10 ^ 2 + (-(9361 : ℂ) / (77980 : ℂ)) * p.p20) ((-(1918303559 : ℂ) / (180367740000 : ℂ)) * p.p10 * p.p01 ^ 2 + ((39467 : ℂ) / (779800 : ℂ)) * p.p10 * p.p02 + (-(84291623 : ℂ) / (36073548000 : ℂ)) * p.p01 * p.p11) (((1422264463 : ℂ) / (36073548000 : ℂ)) * p.p10 * p.p01 + ((84291623 : ℂ) / (7214709600 : ℂ)) * p.p11) ((-(7513 : ℂ) / (38990 : ℂ)) * p.p10) (((14719 : ℂ) / (389900 : ℂ)) * p.p01 ^ 2 + (-(5503 : ℂ) / (38990 : ℂ)) * p.p02) ((-(27113 : ℂ) / (155960 : ℂ)) * p.p01) (((17035 : ℂ) / (31192 : ℂ))) +
  ((179963017 : ℂ) / (178240 : ℂ)) * qf22 p (((1 : ℂ) / (125 : ℂ)) * p.p01 ^ 2 * p.p20 + (-(48731959156 : ℂ) / (2081272291605 : ℂ)) * p.p02 * p.p20 + (-(31640007062 : ℂ) / (10406361458025 : ℂ)) * p.p11 ^ 2 + (-(56317009 : ℂ) / (899815085 : ℂ)) * p.p22) (((13419593 : ℂ) / (22495377125 : ℂ)) * p.p01 ^ 2 * p.p10 + (-(13603484 : ℂ) / (13497226275 : ℂ)) * p.p02 * p.p10) ((-(8586426 : ℂ) / (4499075425 : ℂ)) * p.p01 ^ 2 + ((1183134 : ℂ) / (39122395 : ℂ)) * p.p02) (((998312215837 : ℂ) / (346878715267500 : ℂ)) * p.p01 * p.p10 ^ 2 + (-(825065280323 : ℂ) / (52031807290125 : ℂ)) * p.p01 * p.p20 + (-(2189410059313 : ℂ) / (208127229160500 : ℂ)) * p.p10 * p.p11) ((-(1294657157909 : ℂ) / (69375743053500 : ℂ)) * p.p01 * p.p10 + ((2189410059313 : ℂ) / (41625445832100 : ℂ)) * p.p11) ((-(2914804 : ℂ) / (39122395 : ℂ)) * p.p01) (((14638042 : ℂ) / (4499075425 : ℂ)) * p.p10 ^ 2 + ((15079564 : ℂ) / (899815085 : ℂ)) * p.p20) ((-(303989416613 : ℂ) / (10406361458025 : ℂ)) * p.p10) (((122034037 : ℂ) / (179963017 : ℂ))) (((1 : ℂ) / (125 : ℂ)) * p.p10 ^ 2 * p.p02 + (-(48731959156 : ℂ) / (2081272291605 : ℂ)) * p.p20 * p.p02 + (-(31640007062 : ℂ) / (10406361458025 : ℂ)) * p.p11 ^ 2 + (-(56317009 : ℂ) / (899815085 : ℂ)) * p.p22) (((13419593 : ℂ) / (22495377125 : ℂ)) * p.p10 ^ 2 * p.p01 + (-(13603484 : ℂ) / (13497226275 : ℂ)) * p.p20 * p.p01) ((-(8586426 : ℂ) / (4499075425 : ℂ)) * p.p10 ^ 2 + ((1183134 : ℂ) / (39122395 : ℂ)) * p.p20) (((998312215837 : ℂ) / (346878715267500 : ℂ)) * p.p10 * p.p01 ^ 2 + (-(825065280323 : ℂ) / (52031807290125 : ℂ)) * p.p10 * p.p02 + (-(2189410059313 : ℂ) / (208127229160500 : ℂ)) * p.p01 * p.p11) ((-(1294657157909 : ℂ) / (69375743053500 : ℂ)) * p.p10 * p.p01 + ((2189410059313 : ℂ) / (41625445832100 : ℂ)) * p.p11) ((-(2914804 : ℂ) / (39122395 : ℂ)) * p.p10) (((14638042 : ℂ) / (4499075425 : ℂ)) * p.p01 ^ 2 + ((15079564 : ℂ) / (899815085 : ℂ)) * p.p02) ((-(303989416613 : ℂ) / (10406361458025 : ℂ)) * p.p01) (((122034037 : ℂ) / (179963017 : ℂ))) +
  ((50235294376750296389 : ℂ) / (3369787967337655500 : ℂ)) * qf22 p (((1 : ℂ) / (25 : ℂ)) * p.p02 * p.p20 + ((16756444241326297789 : ℂ) / (200941177507001185556 : ℂ)) * p.p11 ^ 2 + (-(5385907582720752627 : ℂ) / (6929006120931075364 : ℂ)) * p.p22) (((9382440101198080779 : ℂ) / (5023529437675029638900 : ℂ)) * p.p01 ^ 2 * p.p10 + (-(19043913757912875849 : ℂ) / (502352943767502963890 : ℂ)) * p.p02 * p.p10) (((29828536641041575149 : ℂ) / (502352943767502963890 : ℂ)) * p.p01 ^ 2 + (-(10608329339036676747 : ℂ) / (100470588753500592778 : ℂ)) * p.p02) ((-(747112355793588493361 : ℂ) / (100470588753500592778000 : ℂ)) * p.p01 * p.p10 ^ 2 + (-(24777982205765003231 : ℂ) / (1004705887535005927780 : ℂ)) * p.p01 * p.p20 + ((356751397368937936283 : ℂ) / (20094117750700118555600 : ℂ)) * p.p10 * p.p11) (((3416211653796320029177 : ℂ) / (20094117750700118555600 : ℂ)) * p.p01 * p.p10 + (-(356751397368937936283 : ℂ) / (4018823550140023711120 : ℂ)) * p.p11) ((-(25533127836553144356 : ℂ) / (50235294376750296389 : ℂ)) * p.p01) (((16846485257919044394 : ℂ) / (251176471883751481945 : ℂ)) * p.p10 ^ 2 + (-(38977873034608988793 : ℂ) / (401882355014002371112 : ℂ)) * p.p20) ((-(100392078042671663321 : ℂ) / (200941177507001185556 : ℂ)) * p.p10) (((684364381816289582475 : ℂ) / (401882355014002371112 : ℂ))) (((1 : ℂ) / (25 : ℂ)) * p.p20 * p.p02 + ((16756444241326297789 : ℂ) / (200941177507001185556 : ℂ)) * p.p11 ^ 2 + (-(5385907582720752627 : ℂ) / (6929006120931075364 : ℂ)) * p.p22) (((9382440101198080779 : ℂ) / (5023529437675029638900 : ℂ)) * p.p10 ^ 2 * p.p01 + (-(19043913757912875849 : ℂ) / (502352943767502963890 : ℂ)) * p.p20 * p.p01) (((29828536641041575149 : ℂ) / (502352943767502963890 : ℂ)) * p.p10 ^ 2 + (-(10608329339036676747 : ℂ) / (100470588753500592778 : ℂ)) * p.p20) ((-(747112355793588493361 : ℂ) / (100470588753500592778000 : ℂ)) * p.p10 * p.p01 ^ 2 + (-(24777982205765003231 : ℂ) / (1004705887535005927780 : ℂ)) * p.p10 * p.p02 + ((356751397368937936283 : ℂ) / (20094117750700118555600 : ℂ)) * p.p01 * p.p11) (((3416211653796320029177 : ℂ) / (20094117750700118555600 : ℂ)) * p.p10 * p.p01 + (-(356751397368937936283 : ℂ) / (4018823550140023711120 : ℂ)) * p.p11) ((-(25533127836553144356 : ℂ) / (50235294376750296389 : ℂ)) * p.p10) (((16846485257919044394 : ℂ) / (251176471883751481945 : ℂ)) * p.p01 ^ 2 + (-(38977873034608988793 : ℂ) / (401882355014002371112 : ℂ)) * p.p02) ((-(100392078042671663321 : ℂ) / (200941177507001185556 : ℂ)) * p.p01) (((684364381816289582475 : ℂ) / (401882355014002371112 : ℂ)))
private noncomputable def deg6Chunk8Alg (p : PS5) : ℂ :=
  ((14088840195826187932661755428493 : ℂ) / (86002325638876290055027821120 : ℂ)) * qf22 p (((1 : ℂ) / (25 : ℂ)) * p.p11 ^ 2 + (-(1567314723577894254950205852981 : ℂ) / (14088840195826187932661755428493 : ℂ)) * p.p22) (((1580324976329447680490300568129 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p01 ^ 2 * p.p10 + ((4654486369195067902470011125566 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p02 * p.p10) ((-(8242939184884537909288286557746 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p01 ^ 2 + ((266056547054532659072407290078 : ℂ) / (70444200979130939663308777142465 : ℂ)) * p.p02) ((-(55260565133256121758177177978803 : ℂ) / (35222100489565469831654388571232500 : ℂ)) * p.p01 * p.p10 ^ 2 + ((31038086643617025439160470176559 : ℂ) / (1761105024478273491582719428561625 : ℂ)) * p.p01 * p.p20 + ((142568181444320965587467801495649 : ℂ) / (7044420097913093966330877714246500 : ℂ)) * p.p10 * p.p11) ((-(541784395108465042039677194363309 : ℂ) / (7044420097913093966330877714246500 : ℂ)) * p.p01 * p.p10 + (-(142568181444320965587467801495649 : ℂ) / (1408884019582618793266175542849300 : ℂ)) * p.p11) (((1895575612740249144984862709088 : ℂ) / (14088840195826187932661755428493 : ℂ)) * p.p01) ((-(6535764814508437739474822427468 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p10 ^ 2 + ((990603858214362057327172106091 : ℂ) / (28177680391652375865323510856986 : ℂ)) * p.p20) (((29628253510038861990028388543569 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p10) (((2937723791354299725342329255499 : ℂ) / (28177680391652375865323510856986 : ℂ))) (((1 : ℂ) / (25 : ℂ)) * p.p11 ^ 2 + (-(1567314723577894254950205852981 : ℂ) / (14088840195826187932661755428493 : ℂ)) * p.p22) (((1580324976329447680490300568129 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p10 ^ 2 * p.p01 + ((4654486369195067902470011125566 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p20 * p.p01) ((-(8242939184884537909288286557746 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p10 ^ 2 + ((266056547054532659072407290078 : ℂ) / (70444200979130939663308777142465 : ℂ)) * p.p20) ((-(55260565133256121758177177978803 : ℂ) / (35222100489565469831654388571232500 : ℂ)) * p.p10 * p.p01 ^ 2 + ((31038086643617025439160470176559 : ℂ) / (1761105024478273491582719428561625 : ℂ)) * p.p10 * p.p02 + ((142568181444320965587467801495649 : ℂ) / (7044420097913093966330877714246500 : ℂ)) * p.p01 * p.p11) ((-(541784395108465042039677194363309 : ℂ) / (7044420097913093966330877714246500 : ℂ)) * p.p10 * p.p01 + (-(142568181444320965587467801495649 : ℂ) / (1408884019582618793266175542849300 : ℂ)) * p.p11) (((1895575612740249144984862709088 : ℂ) / (14088840195826187932661755428493 : ℂ)) * p.p10) ((-(6535764814508437739474822427468 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p01 ^ 2 + ((990603858214362057327172106091 : ℂ) / (28177680391652375865323510856986 : ℂ)) * p.p02) (((29628253510038861990028388543569 : ℂ) / (352221004895654698316543885712325 : ℂ)) * p.p01) (((2937723791354299725342329255499 : ℂ) / (28177680391652375865323510856986 : ℂ))) +
  ((13571095027430228545831190014252923 : ℂ) / (1127107215666095034612940434279440 : ℂ)) * qf22 p (((1 : ℂ) / (5 : ℂ)) * p.p22) ((-(13394259065566636037511654415499197 : ℂ) / (565462292809592856076299583927205125 : ℂ)) * p.p01 ^ 2 * p.p10 + ((27216958809856818240506630218033018 : ℂ) / (339277375685755713645779750356323075 : ℂ)) * p.p02 * p.p10) ((-(9365146726729363859046123764618318 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p01 ^ 2 + ((16435025675596627916853664121153624 : ℂ) / (67855475137151142729155950071264615 : ℂ)) * p.p02) (((464188551396181692988916417333870507 : ℂ) / (16963868784287785682288987517816153750 : ℂ)) * p.p01 * p.p10 ^ 2 + ((23804215471732421142807113974110443 : ℂ) / (1696386878428778568228898751781615375 : ℂ)) * p.p01 * p.p20 + (-(62229636078299197703155567677505196 : ℂ) / (565462292809592856076299583927205125 : ℂ)) * p.p10 * p.p11) ((-(630686419196107079638046849771942093689 : ℂ) / (2615828566537176552208961875247250908250 : ℂ)) * p.p01 * p.p10 + ((62229636078299197703155567677505196 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p11) (((67642724359074893774366959486103918 : ℂ) / (67855475137151142729155950071264615 : ℂ)) * p.p01) ((-(14096047321895596254272545670383077 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p10 ^ 2 + ((33139427552246597023689538457043786613 : ℂ) / (209266285322974124176716950019780072660 : ℂ)) * p.p20) (((700596713471347981641912278449116791 : ℂ) / (678554751371511427291559500712646150 : ℂ)) * p.p10) ((-(85977761604208409763428396352482567 : ℂ) / (18094793369906971394441586685670564 : ℂ))) (((1 : ℂ) / (5 : ℂ)) * p.p22) ((-(13394259065566636037511654415499197 : ℂ) / (565462292809592856076299583927205125 : ℂ)) * p.p10 ^ 2 * p.p01 + ((27216958809856818240506630218033018 : ℂ) / (339277375685755713645779750356323075 : ℂ)) * p.p20 * p.p01) ((-(9365146726729363859046123764618318 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p10 ^ 2 + ((16435025675596627916853664121153624 : ℂ) / (67855475137151142729155950071264615 : ℂ)) * p.p20) (((464188551396181692988916417333870507 : ℂ) / (16963868784287785682288987517816153750 : ℂ)) * p.p10 * p.p01 ^ 2 + ((23804215471732421142807113974110443 : ℂ) / (1696386878428778568228898751781615375 : ℂ)) * p.p10 * p.p02 + (-(62229636078299197703155567677505196 : ℂ) / (565462292809592856076299583927205125 : ℂ)) * p.p01 * p.p11) ((-(630686419196107079638046849771942093689 : ℂ) / (2615828566537176552208961875247250908250 : ℂ)) * p.p10 * p.p01 + ((62229636078299197703155567677505196 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p11) (((67642724359074893774366959486103918 : ℂ) / (67855475137151142729155950071264615 : ℂ)) * p.p10) ((-(14096047321895596254272545670383077 : ℂ) / (113092458561918571215259916785441025 : ℂ)) * p.p01 ^ 2 + ((33139427552246597023689538457043786613 : ℂ) / (209266285322974124176716950019780072660 : ℂ)) * p.p02) (((700596713471347981641912278449116791 : ℂ) / (678554751371511427291559500712646150 : ℂ)) * p.p01) ((-(85977761604208409763428396352482567 : ℂ) / (18094793369906971394441586685670564 : ℂ))) +
  ((829180625104309594221701417899608719594381 : ℂ) / (66965211303351719736549424006329623251200 : ℂ)) * qf22 p ((0 : ℂ)) ((-(850378058772884441496548577596109112583824 : ℂ) / (103647578138038699277712677237451089949297625 : ℂ)) * p.p01 ^ 2 * p.p10 + ((418609917534123963934715046254302691350224 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p02 * p.p10) ((-(214806811578184241812604493071716371399576 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 ^ 2 + ((165663959989035611708145474322372670548968 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p02) (((1 : ℂ) / (125 : ℂ)) * p.p01 * p.p10 ^ 2 + (-(98429564487045878586190366612220437748432 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 * p.p20 + (-(581777731666937263129630735958914592726793 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p10 * p.p11) ((-(745800276986723978637828679207334684476927 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 * p.p10 + ((581777731666937263129630735958914592726793 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p11) (((837108698199814471190629833968922517734672 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p01) ((-(19839310811299771851932448331467115386396 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)) * p.p10 ^ 2 + ((27013198178053454971947950343336155384563 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)) * p.p20) (((687305002060492042210851670386787186206502 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p10) ((-(667536711670710121294299869774616071488903 : ℂ) / (829180625104309594221701417899608719594381 : ℂ))) ((0 : ℂ)) ((-(850378058772884441496548577596109112583824 : ℂ) / (103647578138038699277712677237451089949297625 : ℂ)) * p.p10 ^ 2 * p.p01 + ((418609917534123963934715046254302691350224 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p20 * p.p01) ((-(214806811578184241812604493071716371399576 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p10 ^ 2 + ((165663959989035611708145474322372670548968 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p20) (((1 : ℂ) / (125 : ℂ)) * p.p10 * p.p01 ^ 2 + (-(98429564487045878586190366612220437748432 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p10 * p.p02 + (-(581777731666937263129630735958914592726793 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p01 * p.p11) ((-(745800276986723978637828679207334684476927 : ℂ) / (20729515627607739855542535447490217989859525 : ℂ)) * p.p10 * p.p01 + ((581777731666937263129630735958914592726793 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p11) (((837108698199814471190629833968922517734672 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p10) ((-(19839310811299771851932448331467115386396 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)) * p.p01 ^ 2 + ((27013198178053454971947950343336155384563 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)) * p.p02) (((687305002060492042210851670386787186206502 : ℂ) / (4145903125521547971108507089498043597971905 : ℂ)) * p.p01) ((-(667536711670710121294299869774616071488903 : ℂ) / (829180625104309594221701417899608719594381 : ℂ)))
private noncomputable def deg6Chunk9Alg (p : PS5) : ℂ :=
  ((11910781120303747433932604891000638519154732923 : ℂ) / (19178947858662680914347953796017949684218032530 : ℂ)) * qf22 p ((0 : ℂ)) ((-(14992041787568337601109857458664886602639908517 : ℂ) / (14888476400379684292415756113750798148943416153750 : ℂ)) * p.p01 ^ 2 * p.p10 + ((15355843911415676065103603213372617864391673919 : ℂ) / (1701540160043392490561800698714376931307818989000 : ℂ)) * p.p02 * p.p10) ((-(6811854793758968021228957867764911836347100931 : ℂ) / (170154016004339249056180069871437693130781898900 : ℂ)) * p.p01 ^ 2 + ((4005190087935252429902080322428741675254954471 : ℂ) / (23821562240607494867865209782001277038309465846 : ℂ)) * p.p02) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p20 + (-(355016150547296047528344720054830519773337509509 : ℂ) / (5955390560151873716966302445500319259577366461500 : ℂ)) * p.p10 * p.p11) ((-(62870603565471982248613996045570176753316744229 : ℂ) / (680616064017356996224720279485750772523127595600 : ℂ)) * p.p01 * p.p10 + ((355016150547296047528344720054830519773337509509 : ℂ) / (1191078112030374743393260489100063851915473292300 : ℂ)) * p.p11) (((14380584999250789430372443632703679801189218293 : ℂ) / (59553905601518737169663024455003192595773664615 : ℂ)) * p.p01) ((-(24254264810165067724669131644424932849365908339 : ℂ) / (595539056015187371696630244550031925957736646150 : ℂ)) * p.p10 ^ 2 + (-(3532965802343392181780647209331996771750220643 : ℂ) / (238215622406074948678652097820012770383094658460 : ℂ)) * p.p20) (((296122652550670751308759253263336462533797800337 : ℂ) / (476431244812149897357304195640025540766189316920 : ℂ)) * p.p10) ((-(353131721749229651603812378257534978086505647361 : ℂ) / (190572497924859958942921678256010216306475726768 : ℂ))) ((0 : ℂ)) ((-(14992041787568337601109857458664886602639908517 : ℂ) / (14888476400379684292415756113750798148943416153750 : ℂ)) * p.p10 ^ 2 * p.p01 + ((15355843911415676065103603213372617864391673919 : ℂ) / (1701540160043392490561800698714376931307818989000 : ℂ)) * p.p20 * p.p01) ((-(6811854793758968021228957867764911836347100931 : ℂ) / (170154016004339249056180069871437693130781898900 : ℂ)) * p.p10 ^ 2 + ((4005190087935252429902080322428741675254954471 : ℂ) / (23821562240607494867865209782001277038309465846 : ℂ)) * p.p20) (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p02 + (-(355016150547296047528344720054830519773337509509 : ℂ) / (5955390560151873716966302445500319259577366461500 : ℂ)) * p.p01 * p.p11) ((-(62870603565471982248613996045570176753316744229 : ℂ) / (680616064017356996224720279485750772523127595600 : ℂ)) * p.p10 * p.p01 + ((355016150547296047528344720054830519773337509509 : ℂ) / (1191078112030374743393260489100063851915473292300 : ℂ)) * p.p11) (((14380584999250789430372443632703679801189218293 : ℂ) / (59553905601518737169663024455003192595773664615 : ℂ)) * p.p10) ((-(24254264810165067724669131644424932849365908339 : ℂ) / (595539056015187371696630244550031925957736646150 : ℂ)) * p.p01 ^ 2 + (-(3532965802343392181780647209331996771750220643 : ℂ) / (238215622406074948678652097820012770383094658460 : ℂ)) * p.p02) (((296122652550670751308759253263336462533797800337 : ℂ) / (476431244812149897357304195640025540766189316920 : ℂ)) * p.p01) ((-(353131721749229651603812378257534978086505647361 : ℂ) / (190572497924859958942921678256010216306475726768 : ℂ))) +
  ((119992849541845113243073766614234393106034739391 : ℂ) / (476431244812149897357304195640025540766189316920 : ℂ)) * qf22 p ((0 : ℂ)) ((-(216551736327582284501962714419891530266109466901 : ℂ) / (74995530963653195776921104133896495691271712119375 : ℂ)) * p.p01 ^ 2 * p.p10 + ((170626485062690518925077594876703968580727678159 : ℂ) / (59996424770922556621536883307117196553017369695500 : ℂ)) * p.p02 * p.p10) (((119975283353225328572229267764306367327321837792528 : ℂ) / (3854770291531774262933744752482279878531366002935875 : ℂ)) * p.p01 ^ 2 + (-(15049937081679986868339510635646004078454506509 : ℂ) / (119992849541845113243073766614234393106034739391 : ℂ)) * p.p02) (((744309075670514111144669650445174438272021293673 : ℂ) / (29998212385461278310768441653558598276508684847750 : ℂ)) * p.p10 * p.p11) (((345759973955823602509870529040396838708919894015969 : ℂ) / (6167632466450838820693991603971647805650185604697400 : ℂ)) * p.p01 * p.p10 + (-(744309075670514111144669650445174438272021293673 : ℂ) / (5999642477092255662153688330711719655301736969550 : ℂ)) * p.p11) ((-(110474561936855904182710978232516753346684054936 : ℂ) / (599964247709225566215368833071171965530173696955 : ℂ)) * p.p01) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2 + (-(14121918664689613211192480587621230491158506692557 : ℂ) / (616763246645083882069399160397164780565018560469740 : ℂ)) * p.p20) ((-(850754993420337661942205090915026972480173961993 : ℂ) / (2399856990836902264861475332284687862120694787820 : ℂ)) * p.p10) (((672304509118591788276871941400214911305521612567441 : ℂ) / (1233526493290167764138798320794329561130037120939480 : ℂ))) ((0 : ℂ)) ((-(216551736327582284501962714419891530266109466901 : ℂ) / (74995530963653195776921104133896495691271712119375 : ℂ)) * p.p10 ^ 2 * p.p01 + ((170626485062690518925077594876703968580727678159 : ℂ) / (59996424770922556621536883307117196553017369695500 : ℂ)) * p.p20 * p.p01) (((119975283353225328572229267764306367327321837792528 : ℂ) / (3854770291531774262933744752482279878531366002935875 : ℂ)) * p.p10 ^ 2 + (-(15049937081679986868339510635646004078454506509 : ℂ) / (119992849541845113243073766614234393106034739391 : ℂ)) * p.p20) (((744309075670514111144669650445174438272021293673 : ℂ) / (29998212385461278310768441653558598276508684847750 : ℂ)) * p.p01 * p.p11) (((345759973955823602509870529040396838708919894015969 : ℂ) / (6167632466450838820693991603971647805650185604697400 : ℂ)) * p.p10 * p.p01 + (-(744309075670514111144669650445174438272021293673 : ℂ) / (5999642477092255662153688330711719655301736969550 : ℂ)) * p.p11) ((-(110474561936855904182710978232516753346684054936 : ℂ) / (599964247709225566215368833071171965530173696955 : ℂ)) * p.p10) (((1 : ℂ) / (25 : ℂ)) * p.p01 ^ 2 + (-(14121918664689613211192480587621230491158506692557 : ℂ) / (616763246645083882069399160397164780565018560469740 : ℂ)) * p.p02) ((-(850754993420337661942205090915026972480173961993 : ℂ) / (2399856990836902264861475332284687862120694787820 : ℂ)) * p.p01) (((672304509118591788276871941400214911305521612567441 : ℂ) / (1233526493290167764138798320794329561130037120939480 : ℂ))) +
  ((12472901176659216783633558743420991142058086362096269881 : ℂ) / (136951045391047585845745944767869645194901241315184827520 : ℂ)) * qf22 p ((0 : ℂ)) (((8988455876512579001312288786342925015695311021957911744 : ℂ) / (1559112647082402097954194842927623892757260795262033735125 : ℂ)) * p.p01 ^ 2 * p.p10 + ((1294445153847529583680694217603227310901801739768142477 : ℂ) / (311822529416480419590838968585524778551452159052406747025 : ℂ)) * p.p02 * p.p10) ((-(18879887089771209565930734652009519655847119689325110704 : ℂ) / (1559112647082402097954194842927623892757260795262033735125 : ℂ)) * p.p01 ^ 2 + (-(832926198732958198693045841971399693693178206563366252 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p02) (((1686421282937260814791559610083650734796978261340662224 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p10 * p.p11) ((-(9065354971412394016847878879917587707814507785148611991 : ℂ) / (623645058832960839181677937171049557102904318104813494050 : ℂ)) * p.p01 * p.p10 + (-(1686421282937260814791559610083650734796978261340662224 : ℂ) / (12472901176659216783633558743420991142058086362096269881 : ℂ)) * p.p11) (((4559685955709590475437878603751235090668022230381588044 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p01) (((1 : ℂ) / (5 : ℂ)) * p.p20) ((-(3081667916178399479364905006462299796988741812292437097 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p10) ((-(150922391441571192443963831323239812835646235049087806607 : ℂ) / (124729011766592167836335587434209911420580863620962698810 : ℂ))) ((0 : ℂ)) (((8988455876512579001312288786342925015695311021957911744 : ℂ) / (1559112647082402097954194842927623892757260795262033735125 : ℂ)) * p.p10 ^ 2 * p.p01 + ((1294445153847529583680694217603227310901801739768142477 : ℂ) / (311822529416480419590838968585524778551452159052406747025 : ℂ)) * p.p20 * p.p01) ((-(18879887089771209565930734652009519655847119689325110704 : ℂ) / (1559112647082402097954194842927623892757260795262033735125 : ℂ)) * p.p10 ^ 2 + (-(832926198732958198693045841971399693693178206563366252 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p20) (((1686421282937260814791559610083650734796978261340662224 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p01 * p.p11) ((-(9065354971412394016847878879917587707814507785148611991 : ℂ) / (623645058832960839181677937171049557102904318104813494050 : ℂ)) * p.p10 * p.p01 + (-(1686421282937260814791559610083650734796978261340662224 : ℂ) / (12472901176659216783633558743420991142058086362096269881 : ℂ)) * p.p11) (((4559685955709590475437878603751235090668022230381588044 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p10) (((1 : ℂ) / (5 : ℂ)) * p.p02) ((-(3081667916178399479364905006462299796988741812292437097 : ℂ) / (62364505883296083918167793717104955710290431810481349405 : ℂ)) * p.p01) ((-(150922391441571192443963831323239812835646235049087806607 : ℂ) / (124729011766592167836335587434209911420580863620962698810 : ℂ)))
private noncomputable def deg6Chunk10Alg (p : PS5) : ℂ :=
  ((4034572810853304298996780495924287301930942285426510173217 : ℂ) / (12472901176659216783633558743420991142058086362096269881000 : ℂ)) * qf22 p ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p01 ^ 2 * p.p10 + (-(27238455819592911581468998930344383443646408099380063435771 : ℂ) / (1815557764883986934548551223165929285868924028441929577947650 : ℂ)) * p.p02 * p.p10) ((-(6325573882842649523232318007516053980201027835307259141481 : ℂ) / (624629646017650123398899149067796287106176004430489828022150 : ℂ)) * p.p01 ^ 2 + (-(229571223054219837432137223052090629122012025888050404079 : ℂ) / (12103718432559912896990341487772861905792826856279530519651 : ℂ)) * p.p02) (((5887026046477458665003267304481986779505651446557436204373 : ℂ) / (403457281085330429899678049592428730193094228542651017321700 : ℂ)) * p.p10 * p.p11) (((196481712354209313460591179475027657508346229817617776439 : ℂ) / (40345728108533042989967804959242873019309422854265101732170 : ℂ)) * p.p01 * p.p10 + (-(5887026046477458665003267304481986779505651446557436204373 : ℂ) / (80691456217066085979935609918485746038618845708530203464340 : ℂ)) * p.p11) ((-(80292360560572769657664676852983645703657436454178002536 : ℂ) / (4034572810853304298996780495924287301930942285426510173217 : ℂ)) * p.p01) ((0 : ℂ)) ((-(694616576766943935515581509497167493782313545571022892459 : ℂ) / (8069145621706608597993560991848574603861884570853020346434 : ℂ)) * p.p10) (((1224819574779405397991246417307211745829748446801149400627841 : ℂ) / (9331966911503692843579553287072876529366269506191518030650921 : ℂ))) ((0 : ℂ)) (((1 : ℂ) / (125 : ℂ)) * p.p10 ^ 2 * p.p01 + (-(27238455819592911581468998930344383443646408099380063435771 : ℂ) / (1815557764883986934548551223165929285868924028441929577947650 : ℂ)) * p.p20 * p.p01) ((-(6325573882842649523232318007516053980201027835307259141481 : ℂ) / (624629646017650123398899149067796287106176004430489828022150 : ℂ)) * p.p10 ^ 2 + (-(229571223054219837432137223052090629122012025888050404079 : ℂ) / (12103718432559912896990341487772861905792826856279530519651 : ℂ)) * p.p20) (((5887026046477458665003267304481986779505651446557436204373 : ℂ) / (403457281085330429899678049592428730193094228542651017321700 : ℂ)) * p.p01 * p.p11) (((196481712354209313460591179475027657508346229817617776439 : ℂ) / (40345728108533042989967804959242873019309422854265101732170 : ℂ)) * p.p10 * p.p01 + (-(5887026046477458665003267304481986779505651446557436204373 : ℂ) / (80691456217066085979935609918485746038618845708530203464340 : ℂ)) * p.p11) ((-(80292360560572769657664676852983645703657436454178002536 : ℂ) / (4034572810853304298996780495924287301930942285426510173217 : ℂ)) * p.p10) ((0 : ℂ)) ((-(694616576766943935515581509497167493782313545571022892459 : ℂ) / (8069145621706608597993560991848574603861884570853020346434 : ℂ)) * p.p01) (((1224819574779405397991246417307211745829748446801149400627841 : ℂ) / (9331966911503692843579553287072876529366269506191518030650921 : ℂ))) +
  ((5508202704168319799372702624996096723449156539123580636220848747 : ℂ) / (53752129410261270779018226933539768809149712355663143856549304960 : ℂ)) * qf22 p ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p02 * p.p10) (((665010261957206260253971784996368407873277259595114988645274826 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p01 ^ 2 + (-(1919098503810432035216253878736675334945882167755859212549205204 : ℂ) / (27541013520841598996863513124980483617245782695617903181104243735 : ℂ)) * p.p02) (((31138908279626039964247712161564682832625615926967428535518731622 : ℂ) / (688525338021039974921587828124512090431144567390447579527606093375 : ℂ)) * p.p10 * p.p11) ((-(51408493691685428799752125112624709885691469647233099862721279019 : ℂ) / (1377050676042079949843175656249024180862289134780895159055212186750 : ℂ)) * p.p01 * p.p10 + (-(31138908279626039964247712161564682832625615926967428535518731622 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p11) (((1196250327800679680040402531474418913180851482255520859747091852 : ℂ) / (27541013520841598996863513124980483617245782695617903181104243735 : ℂ)) * p.p01) ((0 : ℂ)) ((-(26121979696023897736526168246679926333458745519162576282167480947 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p10) (((49148805182575487228296230978682475457034929553374679706416138703 : ℂ) / (55082027041683197993727026249960967234491565391235806362208487470 : ℂ))) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p20 * p.p01) (((665010261957206260253971784996368407873277259595114988645274826 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p10 ^ 2 + (-(1919098503810432035216253878736675334945882167755859212549205204 : ℂ) / (27541013520841598996863513124980483617245782695617903181104243735 : ℂ)) * p.p20) (((31138908279626039964247712161564682832625615926967428535518731622 : ℂ) / (688525338021039974921587828124512090431144567390447579527606093375 : ℂ)) * p.p01 * p.p11) ((-(51408493691685428799752125112624709885691469647233099862721279019 : ℂ) / (1377050676042079949843175656249024180862289134780895159055212186750 : ℂ)) * p.p10 * p.p01 + (-(31138908279626039964247712161564682832625615926967428535518731622 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p11) (((1196250327800679680040402531474418913180851482255520859747091852 : ℂ) / (27541013520841598996863513124980483617245782695617903181104243735 : ℂ)) * p.p10) ((0 : ℂ)) ((-(26121979696023897736526168246679926333458745519162576282167480947 : ℂ) / (137705067604207994984317565624902418086228913478089515905521218675 : ℂ)) * p.p01) (((49148805182575487228296230978682475457034929553374679706416138703 : ℂ) / (55082027041683197993727026249960967234491565391235806362208487470 : ℂ))) +
  ((8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ) / (22649729519540131015020553193983949726822931688876163576140130047664000 : ℂ)) * qf22 p ((0 : ℂ)) ((0 : ℂ)) (((124104875890572167016435908268097670067712917944833327493799311050188 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p01 ^ 2 + (-(314783520640451774707584149515064292464045997088873873771925417409964 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p02) (((4657573541503555453937267552039933054427843005531342614612674716613061 : ℂ) / (647501671113198663815692268874488594118891404002187538919704422940036225 : ℂ)) * p.p10 * p.p11) (((1 : ℂ) / (25 : ℂ)) * p.p01 * p.p10 + (-(4657573541503555453937267552039933054427843005531342614612674716613061 : ℂ) / (129500334222639732763138453774897718823778280800437507783940884588007245 : ℂ)) * p.p11) ((-(427568296477887160054028762931909106362627821120956943717668209926708 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p01) ((0 : ℂ)) ((-(3529253289701551905869448095613850519497603954066487731293082522162592 : ℂ) / (43166778074213244254379484591632572941259426933479169261313628196002415 : ℂ)) * p.p10) ((-(4494965136813706446609281967180238826313735290201025220866657756609231 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) (((124104875890572167016435908268097670067712917944833327493799311050188 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p10 ^ 2 + (-(314783520640451774707584149515064292464045997088873873771925417409964 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p20) (((4657573541503555453937267552039933054427843005531342614612674716613061 : ℂ) / (647501671113198663815692268874488594118891404002187538919704422940036225 : ℂ)) * p.p01 * p.p11) (((1 : ℂ) / (25 : ℂ)) * p.p10 * p.p01 + (-(4657573541503555453937267552039933054427843005531342614612674716613061 : ℂ) / (129500334222639732763138453774897718823778280800437507783940884588007245 : ℂ)) * p.p11) ((-(427568296477887160054028762931909106362627821120956943717668209926708 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)) * p.p10) ((0 : ℂ)) ((-(3529253289701551905869448095613850519497603954066487731293082522162592 : ℂ) / (43166778074213244254379484591632572941259426933479169261313628196002415 : ℂ)) * p.p01) ((-(4494965136813706446609281967180238826313735290201025220866657756609231 : ℂ) / (8633355614842648850875896918326514588251885386695833852262725639200483 : ℂ)))
private noncomputable def deg6Chunk11Alg (p : PS5) : ℂ :=
  ((1679284595774669059198744412241604714157688306090798945004948933716148439 : ℂ) / (3453342245937059540350358767330605835300754154678333540905090255680193200 : ℂ)) * qf22 p ((0 : ℂ)) ((0 : ℂ)) ((-(173470145145814165517863466698492660637681220721645294709561429315976553251 : ℂ) / (21578807055704497410703865697304620576926294733266766443313593798252507441150 : ℂ)) * p.p01 ^ 2 + ((479118428064847336320238522135410333004359976916835015376055217572701228 : ℂ) / (8396422978873345295993722061208023570788441530453994725024744668580742195 : ℂ)) * p.p02) ((-(1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (64736421167113492232111597091913861730778884199800299329940781394757522323450 : ℂ)) * p.p10 * p.p11) (((1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (12947284233422698446422319418382772346155776839960059865988156278951504464690 : ℂ)) * p.p11) (((259002091288769381214481679534903876645003337209539354482314075004672107 : ℂ) / (8396422978873345295993722061208023570788441530453994725024744668580742195 : ℂ)) * p.p01) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((-(1069076084030124723723137344852233666199143312069981789130184138998893638585 : ℂ) / (863152282228179896428154627892184823077051789330670657732543751930100297646 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((-(173470145145814165517863466698492660637681220721645294709561429315976553251 : ℂ) / (21578807055704497410703865697304620576926294733266766443313593798252507441150 : ℂ)) * p.p10 ^ 2 + ((479118428064847336320238522135410333004359976916835015376055217572701228 : ℂ) / (8396422978873345295993722061208023570788441530453994725024744668580742195 : ℂ)) * p.p20) ((-(1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (64736421167113492232111597091913861730778884199800299329940781394757522323450 : ℂ)) * p.p01 * p.p11) (((1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (12947284233422698446422319418382772346155776839960059865988156278951504464690 : ℂ)) * p.p11) (((259002091288769381214481679534903876645003337209539354482314075004672107 : ℂ) / (8396422978873345295993722061208023570788441530453994725024744668580742195 : ℂ)) * p.p10) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((-(1069076084030124723723137344852233666199143312069981789130184138998893638585 : ℂ) / (863152282228179896428154627892184823077051789330670657732543751930100297646 : ℂ))) +
  ((62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ) / (887320546130568933528142957473165998123209239431929436149054976984143105980088000 : ℂ)) * qf22 p ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p01 ^ 2 + ((643669026287407389478191420238162555744863255474006557749906053496314759233756 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p02) (((254520730384606530092756123213018467354255945034655814328858977942329552718918 : ℂ) / (310534234348399703704639764265714914627858257449110682058402927886717754944207635 : ℂ)) * p.p10 * p.p11) ((-(254520730384606530092756123213018467354255945034655814328858977942329552718918 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p11) ((-(6064390272385378735598155791911484978425407911702829537142676623868187652586286 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((-(35003240639190084010328130994776370812168928208678021514716732725484186522078877 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (25 : ℂ)) * p.p10 ^ 2 + ((643669026287407389478191420238162555744863255474006557749906053496314759233756 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p20) (((254520730384606530092756123213018467354255945034655814328858977942329552718918 : ℂ) / (310534234348399703704639764265714914627858257449110682058402927886717754944207635 : ℂ)) * p.p01 * p.p11) ((-(254520730384606530092756123213018467354255945034655814328858977942329552718918 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p11) ((-(6064390272385378735598155791911484978425407911702829537142676623868187652586286 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) ((-(35003240639190084010328130994776370812168928208678021514716732725484186522078877 : ℂ) / (62106846869679940740927952853142982925571651489822136411680585577343550988841527 : ℂ))) +
  ((74734105693334681273391823815369017941130426927032890159941535310370001144289551 : ℂ) / (1242136937393598814818559057062859658511433029796442728233611711546871019776830540 : ℂ)) * qf22 p ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p02) ((-(1535908882934282326847744456107135122249815519186966382382659896667407066010944279 : ℂ) / (96033325815935065436308493602749188054352598601237263855524872873825451470412073035 : ℂ)) * p.p10 * p.p11) (((1535908882934282326847744456107135122249815519186966382382659896667407066010944279 : ℂ) / (19206665163187013087261698720549837610870519720247452771104974574765090294082414607 : ℂ)) * p.p11) ((-(24461734316437326494587364611426019992987317053128730775527749101505769897585569 : ℂ) / (747341056933346812733918238153690179411304269270328901599415353103700011442895510 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((-(125006477070232036052196283019312015889273536800937049544355321519234232390993533 : ℂ) / (149468211386669362546783647630738035882260853854065780319883070620740002288579102 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) (((1 : ℂ) / (5 : ℂ)) * p.p20) ((-(1535908882934282326847744456107135122249815519186966382382659896667407066010944279 : ℂ) / (96033325815935065436308493602749188054352598601237263855524872873825451470412073035 : ℂ)) * p.p01 * p.p11) (((1535908882934282326847744456107135122249815519186966382382659896667407066010944279 : ℂ) / (19206665163187013087261698720549837610870519720247452771104974574765090294082414607 : ℂ)) * p.p11) ((-(24461734316437326494587364611426019992987317053128730775527749101505769897585569 : ℂ) / (747341056933346812733918238153690179411304269270328901599415353103700011442895510 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) ((-(125006477070232036052196283019312015889273536800937049544355321519234232390993533 : ℂ) / (149468211386669362546783647630738035882260853854065780319883070620740002288579102 : ℂ)))
private noncomputable def deg6Chunk12Alg (p : PS5) : ℂ :=
  ((638098606208574807274897471249669066998423461802932631595989262570747226874067439 : ℂ) / (5978728455466774501871345905229521435290434154162631212795322824829600091543164080 : ℂ)) * qf22 p ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((40221733005193494462604711773109132763647410411477492028385412455904124832843558626 : ℂ) / (4099783544890093136741216252779123755464870742083842158004231012017050932665883295575 : ℂ)) * p.p10 * p.p11) ((-(40221733005193494462604711773109132763647410411477492028385412455904124832843558626 : ℂ) / (819956708978018627348243250555824751092974148416768431600846202403410186533176659115 : ℂ)) * p.p11) (((1 : ℂ) / (5 : ℂ)) * p.p01) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ))) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) (((40221733005193494462604711773109132763647410411477492028385412455904124832843558626 : ℂ) / (4099783544890093136741216252779123755464870742083842158004231012017050932665883295575 : ℂ)) * p.p01 * p.p11) ((-(40221733005193494462604711773109132763647410411477492028385412455904124832843558626 : ℂ) / (819956708978018627348243250555824751092974148416768431600846202403410186533176659115 : ℂ)) * p.p11) (((1 : ℂ) / (5 : ℂ)) * p.p10) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ))) +
  ((17505609214334686227948303275649255711702817983656178195809569267170019085435351407556131 : ℂ) / (151724789429292566804518931082849811942243936423038830583420581292727020916099009002639600 : ℂ)) * qf22 p ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ) / (25 : ℂ)) * p.p10 * p.p11) (((1 : ℂ) / (5 : ℂ)) * p.p11) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((-(1 : ℂ) / (25 : ℂ)) * p.p01 * p.p11) (((1 : ℂ) / (5 : ℂ)) * p.p11) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ)) ((0 : ℂ))


private noncomputable def deg6UniqAlg (p : PS5) : ℂ :=
  ((1 : ℂ) / (1250 : ℂ)) * qf22 p
    0 0 0 (-p.p10 * p.p11) (5 * p.p11) 0 0 0 0
    0 0 0 (-p.p01 * p.p11) (5 * p.p11) 0 0 0 0

private lemma deg6UniqAlg_eq (p : PS5) :
    deg6UniqAlg p =
    ((1 : ℂ) / (1250 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    (-(1 : ℂ) / (250 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    (-(1 : ℂ) / (250 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    ((1 : ℂ) / (50 : ℂ)) * p.p11 ^ 2 * p.p22 := by
  unfold deg6UniqAlg qf22
  ring

set_option maxHeartbeats 1200000 in
private lemma deg6Chunk0Alg_eq (p : PS5) :
    deg6Chunk0Alg p =
    (-(84078511 : ℂ) / (481875000 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    ((41999433 : ℂ) / (64250000 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((12383 : ℂ) / (312500 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(10539 : ℂ) / (31250 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    ((1921 : ℂ) / (1250 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    (-(119982577 : ℂ) / (38550000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    ((9283 : ℂ) / (6250 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    (-(1286988109 : ℂ) / (231300000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    (-(10539 : ℂ) / (31250 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((1218557804802944801426386769 : ℂ) / (424499884659394694561250000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(30848911983626276199134129 : ℂ) / (2358332692552192747562500 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    ((59960907816557480522364209 : ℂ) / (2263999384850105037660000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(84078511 : ℂ) / (481875000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    ((9283 : ℂ) / (6250 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    (-(186846073 : ℂ) / (19275000 : ℂ)) * p.p01 * p.p03 * p.p10 * p.p30 +
    ((24659 : ℂ) / (1000 : ℂ)) * p.p01 * p.p03 * p.p40 +
    ((1921 : ℂ) / (1250 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    (-(30848911983626276199134129 : ℂ) / (2358332692552192747562500 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((28115184687149750728723079 : ℂ) / (471666538510438549512500 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(13661175737261819372066273 : ℂ) / (113199969242505251883000 : ℂ)) * p.p01 * p.p43 +
    ((41999433 : ℂ) / (64250000 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(1286988109 : ℂ) / (231300000 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    ((24659 : ℂ) / (1000 : ℂ)) * p.p04 * p.p10 * p.p30 +
    (-(195 : ℂ) / (4 : ℂ)) * p.p04 * p.p40 +
    (-(119982577 : ℂ) / (38550000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    ((59960907816557480522364209 : ℂ) / (2263999384850105037660000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(13661175737261819372066273 : ℂ) / (113199969242505251883000 : ℂ)) * p.p10 * p.p34 +
    ((1328970945489938631113335 : ℂ) / (5433598523640252090384 : ℂ)) * p.p44 := by
  unfold deg6Chunk0Alg qf40
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk1Alg_eq (p : PS5) :
    deg6Chunk1Alg p =
    ((96464077245487720049731 : ℂ) / (424499884659394694561250000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(454817093733785140223 : ℂ) / (1179166346276096373781250 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(2548689859866207598147 : ℂ) / (679199815455031511298000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(454817093733785140223 : ℂ) / (1179166346276096373781250 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((2658679992003292533117 : ℂ) / (943333077020877099025000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(33576464682726078889 : ℂ) / (7546664616167016792200 : ℂ)) * p.p01 * p.p43 +
    (-(2548689859866207598147 : ℂ) / (679199815455031511298000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(33576464682726078889 : ℂ) / (7546664616167016792200 : ℂ)) * p.p10 * p.p34 +
    ((3153066224155277018149 : ℂ) / (27167992618201260451920 : ℂ)) * p.p44 := by
  unfold deg6Chunk1Alg qf40
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk2Alg_eq (p : PS5) :
    deg6Chunk2Alg p =
    (-(287782156 : ℂ) / (4517578125 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 4 +
    ((174706839319538090003 : ℂ) / (396652376345287500000 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 2 * p.p20 +
    (-(261874299640336366762787 : ℂ) / (229364236621662496875000 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    ((33283517432513024798489 : ℂ) / (30581898216221666250000 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((32486039168638044143129 : ℂ) / (143352647888539060546875 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(2043735021668226076112597 : ℂ) / (1834913892973299975000000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    (-(489155731384375070957 : ℂ) / (3569871387107587500000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    ((134462543185453115021573 : ℂ) / (36698277859465999500000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    ((62483481744903768687511 : ℂ) / (122327592864886665000000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    (-(7385680097651023139 : ℂ) / (7933047526905750000 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(49251479775751988714783 : ℂ) / (12232759286488666500000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    ((174706839319538090003 : ℂ) / (396652376345287500000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 4 +
    (-(12334779929907568387 : ℂ) / (3966523763452875000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 2 * p.p20 +
    ((5462075110779278701 : ℂ) / (713974277421517500 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    (-(333200008274300304377 : ℂ) / (47598285161434500000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    (-(2043735021668226076112597 : ℂ) / (1834913892973299975000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((5636231744672244268166963 : ℂ) / (1223275928648866650000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(2149765617807616811 : ℂ) / (7933047526905750000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    ((1620262560348750287653 : ℂ) / (571179421937214000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(185403196740352545966233 : ℂ) / (12232759286488666500000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(2140235431374486950057 : ℂ) / (2935862228757279960000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    (-(17280801844134071123671 : ℂ) / (8155172857659111000000 : ℂ)) * p.p01 ^ 2 * p.p12 * p.p30 +
    (-(3619109970048707329 : ℂ) / (3173219010762300000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((17123998076651493594157 : ℂ) / (733965557189319990000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(489155731384375070957 : ℂ) / (3569871387107587500000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    ((1620262560348750287653 : ℂ) / (571179421937214000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    (-(1912493898788660033 : ℂ) / (694527507219375000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    (-(356764108230496206073 : ℂ) / (47598285161434500000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    ((205125585263069600681 : ℂ) / (190393140645738000000 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    ((61043063883580823 : ℂ) / (12347155683900000 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    ((2036750184841349497 : ℂ) / (328264035596100000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(261874299640336366762787 : ℂ) / (229364236621662496875000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    ((5462075110779278701 : ℂ) / (713974277421517500 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    (-(79531205342388746104261 : ℂ) / (5096983036036944375000 : ℂ)) * p.p01 * p.p03 * p.p10 * p.p30 +
    ((241035258708083095743 : ℂ) / (22653257937941975000 : ℂ)) * p.p01 * p.p03 * p.p40 +
    ((134462543185453115021573 : ℂ) / (36698277859465999500000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    (-(2149765617807616811 : ℂ) / (7933047526905750000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(185403196740352545966233 : ℂ) / (12232759286488666500000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((2414273388917406963481 : ℂ) / (18349138929732999750000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    (-(356764108230496206073 : ℂ) / (47598285161434500000 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    ((15096351093688248618941 : ℂ) / (254849151801847218750 : ℂ)) * p.p01 * p.p10 * p.p33 +
    ((1005888140378234171953 : ℂ) / (489310371459546660000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((759781124198665861 : ℂ) / (176289945042350000 : ℂ)) * p.p01 * p.p13 * p.p30 +
    (-(661388897522269 : ℂ) / (102892964032500 : ℂ)) * p.p01 * p.p20 * p.p23 +
    (-(21213214355765917153423 : ℂ) / (244655185729773330000 : ℂ)) * p.p01 * p.p43 +
    (-(7385680097651023139 : ℂ) / (7933047526905750000 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    (-(3619109970048707329 : ℂ) / (3173219010762300000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    ((61043063883580823 : ℂ) / (12347155683900000 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    (-(661388897522269 : ℂ) / (102892964032500 : ℂ)) * p.p02 * p.p10 * p.p32 +
    (-(336461592902852153 : ℂ) / (317321901076230000 : ℂ)) * p.p02 * p.p11 * p.p31 +
    (-(336619816756478347 : ℂ) / (88144972521175000 : ℂ)) * p.p02 * p.p12 * p.p30 +
    ((898124379325229 : ℂ) / (68595309355000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(247934174968666351 : ℂ) / (317321901076230000 : ℂ)) * p.p02 * p.p42 +
    ((62483481744903768687511 : ℂ) / (122327592864886665000000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(17280801844134071123671 : ℂ) / (8155172857659111000000 : ℂ)) * p.p03 * p.p10 ^ 2 * p.p21 +
    ((205125585263069600681 : ℂ) / (190393140645738000000 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    ((759781124198665861 : ℂ) / (176289945042350000 : ℂ)) * p.p03 * p.p10 * p.p31 +
    (-(42004973457257799580141 : ℂ) / (16310345715318222000000 : ℂ)) * p.p03 * p.p11 * p.p30 +
    (-(336619816756478347 : ℂ) / (88144972521175000 : ℂ)) * p.p03 * p.p20 * p.p21 +
    (-(1524070283954282451031 : ℂ) / (3262069143063644400000 : ℂ)) * p.p03 * p.p41 +
    ((33283517432513024798489 : ℂ) / (30581898216221666250000 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(333200008274300304377 : ℂ) / (47598285161434500000 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    ((241035258708083095743 : ℂ) / (22653257937941975000 : ℂ)) * p.p04 * p.p10 * p.p30 +
    (-(49251479775751988714783 : ℂ) / (12232759286488666500000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    (-(2140235431374486950057 : ℂ) / (2935862228757279960000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((17123998076651493594157 : ℂ) / (733965557189319990000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    ((1005888140378234171953 : ℂ) / (489310371459546660000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((2036750184841349497 : ℂ) / (328264035596100000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(21213214355765917153423 : ℂ) / (244655185729773330000 : ℂ)) * p.p10 * p.p34 +
    ((45704709797314743335459 : ℂ) / (5871724457514559920000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    (-(336461592902852153 : ℂ) / (317321901076230000 : ℂ)) * p.p11 * p.p13 * p.p20 +
    (-(1273781441770447944493 : ℂ) / (45872847324332499375 : ℂ)) * p.p11 * p.p33 +
    (-(1524070283954282451031 : ℂ) / (3262069143063644400000 : ℂ)) * p.p14 * p.p30 +
    (-(247934174968666351 : ℂ) / (317321901076230000 : ℂ)) * p.p20 * p.p24 +
    ((106330944545980618922399 : ℂ) / (652413828612728880000 : ℂ)) * p.p44 := by
  unfold deg6Chunk2Alg qf31
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk3Alg_eq (p : PS5) :
    deg6Chunk3Alg p =
    (-(30066977488925453 : ℂ) / (3305436469544062500 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 2 * p.p20 +
    (-(11206672741105596222509 : ℂ) / (114682118310831248437500 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    ((31416769709654181186661 : ℂ) / (30581898216221666250000 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((48413264631593438009223436167620011372663925539172122626199 : ℂ) / (333550447692282721805920466185041925375259944374244640625000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(20007522257133956915835730657647975168119814295512365273657 : ℂ) / (24258214377620561585885124813457594572746177772672337500000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    (-(347302880353980006671 : ℂ) / (446233923388448437500 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    ((998231129655658000977013360918120968142430551185578227508441 : ℂ) / (213472286523060941955789098358426832240166364399516570000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    ((108668587340597483262089 : ℂ) / (122327592864886665000000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    ((1100341489721016761 : ℂ) / (634643802152460000 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(257896306527912749910904827989639680084509796899064946892101 : ℂ) / (14231485768204062797052606557228455482677757626634438000000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    (-(30066977488925453 : ℂ) / (3305436469544062500 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 4 +
    ((1259538085932109 : ℂ) / (12861620504062500 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 2 * p.p20 +
    ((82540052628921401 : ℂ) / (178493569355379375 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    (-(131623459651336297019 : ℂ) / (23799142580717250000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    (-(20007522257133956915835730657647975168119814295512365273657 : ℂ) / (24258214377620561585885124813457594572746177772672337500000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((5319295876392410771383124574427094402973798068751189770972323 : ℂ) / (1067361432615304709778945491792134161200831821997582850000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    ((8035990332928369920310660607449886158085001840852947 : ℂ) / (1025470944531204986096887632023955575924323218521000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    ((774925698662976008507734965663517454447396685607714153693 : ℂ) / (166126293014055207747695796387880803299740361400402000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(100161122535933785576388757568048867484398877912172205093219 : ℂ) / (3557871442051015699263151639307113870669439406658609500000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    ((21784898140343878358470229946345772659184106469659269801091 : ℂ) / (28462971536408125594105213114456910965355515253268876000000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    (-(50678971969691853876329 : ℂ) / (8155172857659111000000 : ℂ)) * p.p01 ^ 2 * p.p12 * p.p30 +
    (-(392592887039591182825803909122122570109337359603587145081 : ℂ) / (36916954003123379499487954752862400733275635866756000000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((9066278356106993766753438082481913173956336773423159947321 : ℂ) / (88946786051275392481578790982677846766735985166465237500 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(347302880353980006671 : ℂ) / (446233923388448437500 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    ((774925698662976008507734965663517454447396685607714153693 : ℂ) / (166126293014055207747695796387880803299740361400402000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((363774569182429576 : ℂ) / (86815938402421875 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    (-(20305827435936337462824040927287087037290292568537879113 : ℂ) / (865241109448204207019248939520212517186147715627093750 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    (-(910621021487830235081 : ℂ) / (190393140645738000000 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    (-(115254485629312163 : ℂ) / (12347155683900000 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    ((14503990058116597433066656876150727503486714926405201797 : ℂ) / (190949762085120928445627352169977934827287771724600000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(11206672741105596222509 : ℂ) / (114682118310831248437500 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    ((82540052628921401 : ℂ) / (178493569355379375 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    (-(3489858187219864804207 : ℂ) / (2548491518018472187500 : ℂ)) * p.p01 * p.p03 * p.p10 * p.p30 +
    ((20390189520342460029 : ℂ) / (2831657242242746875 : ℂ)) * p.p01 * p.p03 * p.p40 +
    ((998231129655658000977013360918120968142430551185578227508441 : ℂ) / (213472286523060941955789098358426832240166364399516570000000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    ((8035990332928369920310660607449886158085001840852947 : ℂ) / (1025470944531204986096887632023955575924323218521000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(100161122535933785576388757568048867484398877912172205093219 : ℂ) / (3557871442051015699263151639307113870669439406658609500000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((1199347337043629260381639402168072144697981757935512349447 : ℂ) / (7115742884102031398526303278614227741338878813317219000000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    (-(20305827435936337462824040927287087037290292568537879113 : ℂ) / (865241109448204207019248939520212517186147715627093750 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    ((126232401560635808415239004864977737047720854243403748061129 : ℂ) / (889467860512753924815787909826778467667359851664652375000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(4232909990883195676315746184609798490577444619986984948937 : ℂ) / (948765717880270853136840437148563698845183841775629200000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((15349651131639002417 : ℂ) / (528869835127050000 : ℂ)) * p.p01 * p.p13 * p.p30 +
    ((14864217183972464786335057552327462978620503034515537 : ℂ) / (299261948793153206059403005454461743946786931475000 : ℂ)) * p.p01 * p.p20 * p.p23 +
    (-(8019193427292272142211072251601349134496455052969250184651 : ℂ) / (18975314357605417062736808742971273976903676835512584000 : ℂ)) * p.p01 * p.p43 +
    ((1100341489721016761 : ℂ) / (634643802152460000 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    (-(392592887039591182825803909122122570109337359603587145081 : ℂ) / (36916954003123379499487954752862400733275635866756000000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    (-(115254485629312163 : ℂ) / (12347155683900000 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    ((14864217183972464786335057552327462978620503034515537 : ℂ) / (299261948793153206059403005454461743946786931475000 : ℂ)) * p.p02 * p.p10 * p.p32 +
    (-(11052548250578049090018838531887543720091497382182733327 : ℂ) / (7383390800624675899897590950572480146655127173351200000 : ℂ)) * p.p02 * p.p11 * p.p31 +
    ((3213483763298810041 : ℂ) / (264434917563525000 : ℂ)) * p.p02 * p.p12 * p.p30 +
    ((99568869635398733819144228111319121436301055572847141 : ℂ) / (4788191180690451296950448087271387903148590903600000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(104670831827294512826738587762128942593453888329354678253 : ℂ) / (738339080062467589989759095057248014665512717335120000 : ℂ)) * p.p02 * p.p42 +
    ((108668587340597483262089 : ℂ) / (122327592864886665000000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(50678971969691853876329 : ℂ) / (8155172857659111000000 : ℂ)) * p.p03 * p.p10 ^ 2 * p.p21 +
    (-(910621021487830235081 : ℂ) / (190393140645738000000 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    ((15349651131639002417 : ℂ) / (528869835127050000 : ℂ)) * p.p03 * p.p10 * p.p31 +
    ((87311489333141749580141 : ℂ) / (16310345715318222000000 : ℂ)) * p.p03 * p.p11 * p.p30 +
    ((3213483763298810041 : ℂ) / (264434917563525000 : ℂ)) * p.p03 * p.p20 * p.p21 +
    (-(270315024971349417548969 : ℂ) / (3262069143063644400000 : ℂ)) * p.p03 * p.p41 +
    ((31416769709654181186661 : ℂ) / (30581898216221666250000 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(131623459651336297019 : ℂ) / (23799142580717250000 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    ((20390189520342460029 : ℂ) / (2831657242242746875 : ℂ)) * p.p04 * p.p10 * p.p30 +
    (-(257896306527912749910904827989639680084509796899064946892101 : ℂ) / (14231485768204062797052606557228455482677757626634438000000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    ((21784898140343878358470229946345772659184106469659269801091 : ℂ) / (28462971536408125594105213114456910965355515253268876000000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((9066278356106993766753438082481913173956336773423159947321 : ℂ) / (88946786051275392481578790982677846766735985166465237500 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(4232909990883195676315746184609798490577444619986984948937 : ℂ) / (948765717880270853136840437148563698845183841775629200000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((14503990058116597433066656876150727503486714926405201797 : ℂ) / (190949762085120928445627352169977934827287771724600000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(8019193427292272142211072251601349134496455052969250184651 : ℂ) / (18975314357605417062736808742971273976903676835512584000 : ℂ)) * p.p10 * p.p34 +
    ((34375634668600066220089963914118447599786532618221237359 : ℂ) / (316255239293423617712280145716187899615061280591876400000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    (-(11052548250578049090018838531887543720091497382182733327 : ℂ) / (7383390800624675899897590950572480146655127173351200000 : ℂ)) * p.p11 * p.p13 * p.p20 +
    ((645970735235008130962896936622564043623066531343679029651 : ℂ) / (31625523929342361771228014571618789961506128059187640000 : ℂ)) * p.p11 * p.p33 +
    (-(270315024971349417548969 : ℂ) / (3262069143063644400000 : ℂ)) * p.p14 * p.p30 +
    (-(104670831827294512826738587762128942593453888329354678253 : ℂ) / (738339080062467589989759095057248014665512717335120000 : ℂ)) * p.p20 * p.p24 +
    ((61140503457404341064610753278695456234256040768191846396821 : ℂ) / (63251047858684723542456029143237579923012256118375280000 : ℂ)) * p.p44 := by
  unfold deg6Chunk3Alg qf31
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk4Alg_eq (p : PS5) :
    deg6Chunk4Alg p =
    ((890306664149377095050675871858779029 : ℂ) / (181779891127096201807171783701077714375000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(1716940080306130877113386366744271679 : ℂ) / (1359052567844762876056527953779693748200000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    (-(893386573243805090634968149028728597561973051 : ℂ) / (15560268517653435834977808327607536615953670000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    (-(121712223978507267275144834164008610361554331 : ℂ) / (345783744836743018555062407280167480354526000000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    (-(1716940080306130877113386366744271679 : ℂ) / (1359052567844762876056527953779693748200000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((8484557348321513104288334251800094534737712374846190196299030628850269650863048921610710137047 : ℂ) / (42923178390344458346380482001203835581368701911246364999960303983369164154327283401258979161000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(5225806102454704142663596707721961107201 : ℂ) / (672731021083157623647981337120948405359000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    (-(527900467816371609140891019723303521 : ℂ) / (36355978225419240361434356740215542875000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(760695242522028215844132087918759003070481376681166396798815725760217809985241816193306036821 : ℂ) / (1192310510842901620732791166700106543926908386423510138887786221760254559842424538923860532250000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    ((1371963046762403286232050575457461029261869437 : ℂ) / (6224107407061374333991123331043014646381468000000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    (-(1064393735435587631157527593926603069904609 : ℂ) / (2690924084332630494591925348483793621436000000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((8251282265820377470265313120079887019670898634872167870573924920683311313448694204416461235433 : ℂ) / (4292317839034445834638048200120383558136870191124636499996030398336916415432728340125897916100000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(527900467816371609140891019723303521 : ℂ) / (36355978225419240361434356740215542875000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((39611900151355345223203177849974215267219 : ℂ) / (336365510541578811823990668560474202679500000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    ((19300062799507624552954534410066469090957 : ℂ) / (14949578246292391636621807491576631230200000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(893386573243805090634968149028728597561973051 : ℂ) / (15560268517653435834977808327607536615953670000000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    (-(5225806102454704142663596707721961107201 : ℂ) / (672731021083157623647981337120948405359000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(760695242522028215844132087918759003070481376681166396798815725760217809985241816193306036821 : ℂ) / (1192310510842901620732791166700106543926908386423510138887786221760254559842424538923860532250000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    (-(5050273614027340483940988885449467104570191927136329826482704884868435892308761200662671475849 : ℂ) / (42923178390344458346380482001203835581368701911246364999960303983369164154327283401258979161000000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    ((39611900151355345223203177849974215267219 : ℂ) / (336365510541578811823990668560474202679500000 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    ((8102077086281424620430519589479589003821276135988460352914140509077791473384139433241362597873 : ℂ) / (4292317839034445834638048200120383558136870191124636499996030398336916415432728340125897916100000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(3391451050474234627972311967500417669754351258198243680492247071982210486806175116250282492637 : ℂ) / (5723090452045927779517397600160511410849160254832848666661373864449221887243637786834530554800000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((4889744429270461336162444941530108883 : ℂ) / (3635597822541924036143435674021554287500 : ℂ)) * p.p01 * p.p20 * p.p23 +
    (-(7519791669551593327507798022381247920883292771629094280119900385904510845392902888860213979197 : ℂ) / (572309045204592777951739760016051141084916025483284866666137386444922188724363778683453055480000 : ℂ)) * p.p01 * p.p43 +
    (-(1064393735435587631157527593926603069904609 : ℂ) / (2690924084332630494591925348483793621436000000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    ((4889744429270461336162444941530108883 : ℂ) / (3635597822541924036143435674021554287500 : ℂ)) * p.p02 * p.p10 * p.p32 +
    ((47325742077845670980957359575854540008219 : ℂ) / (179394938955508699639461689898919574762400000 : ℂ)) * p.p02 * p.p11 * p.p31 +
    ((1130699961274001404123609979663622262549 : ℂ) / (349017390964024707469769824706069211600000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(393548922549976486673312972668306266583231 : ℂ) / (17939493895550869963946168989891957476240000 : ℂ)) * p.p02 * p.p42 +
    (-(121712223978507267275144834164008610361554331 : ℂ) / (345783744836743018555062407280167480354526000000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    ((1371963046762403286232050575457461029261869437 : ℂ) / (6224107407061374333991123331043014646381468000000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((8251282265820377470265313120079887019670898634872167870573924920683311313448694204416461235433 : ℂ) / (4292317839034445834638048200120383558136870191124636499996030398336916415432728340125897916100000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(3391451050474234627972311967500417669754351258198243680492247071982210486806175116250282492637 : ℂ) / (5723090452045927779517397600160511410849160254832848666661373864449221887243637786834530554800000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((19300062799507624552954534410066469090957 : ℂ) / (14949578246292391636621807491576631230200000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(7519791669551593327507798022381247920883292771629094280119900385904510845392902888860213979197 : ℂ) / (572309045204592777951739760016051141084916025483284866666137386444922188724363778683453055480000 : ℂ)) * p.p10 * p.p34 +
    ((3922096682941382489968082799528757779193529037388315630378520167097888759820151850738485499953 : ℂ) / (8584635678068891669276096400240767116273740382249272999992060796673832830865456680251795832200000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((47325742077845670980957359575854540008219 : ℂ) / (179394938955508699639461689898919574762400000 : ℂ)) * p.p11 * p.p13 * p.p20 +
    (-(12737536315467028551149241424083545175362230462220488989445921395645552540835817189569208402993 : ℂ) / (1716927135613778333855219280048153423254748076449854599998412159334766566173091336050359166440000 : ℂ)) * p.p11 * p.p33 +
    (-(393548922549976486673312972668306266583231 : ℂ) / (17939493895550869963946168989891957476240000 : ℂ)) * p.p20 * p.p24 +
    ((37906936090902972686387640879906160226553147786147359116336153151102252732309469719281373868623 : ℂ) / (171692713561377833385521928004815342325474807644985459999841215933476656617309133605035916644000 : ℂ)) * p.p44 := by
  unfold deg6Chunk4Alg qf31
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk5Alg_eq (p : PS5) :
    deg6Chunk5Alg p =
    ((722821177001660639643421463949981965427653248994120877911 : ℂ) / (9223719111485938444915249340355387508413857214538914582937500 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(7953818031327660931774267719665892781435027381057358063 : ℂ) / (81988614324319452843691105247603444519234286351457018515000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    ((19276002882207075372553785015020007416406307503419119 : ℂ) / (21268123041328003331696784759430206100968686472492093000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(7953818031327660931774267719665892781435027381057358063 : ℂ) / (81988614324319452843691105247603444519234286351457018515000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    (-(2043228705220199949508176040410486915203434795574166481 : ℂ) / (409943071621597264218455526238017222596171431757285092575000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    ((782135283503341702497654108346008275258507417970452481569849191216800931015653401899363382104061116893320388062743427709781 : ℂ) / (476862957809044283214530744106825584089840925783291238573727566700294662078286444271750198250182175909881944203345355682310000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    ((23462266237616968890612534118376277631932832009863206627 : ℂ) / (65590891459455562274952884198082755615387429081165614812000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    (-(662174495610308817335583767443003907958709964597819424483076689516717952643218090324581278385797495081237225130646998405233 : ℂ) / (21193909235957523698423588626970025959548485590368499492165669631124207203479397523188897700008096707105864186815349141436000 : ℂ)) * p.p01 * p.p43 +
    ((19276002882207075372553785015020007416406307503419119 : ℂ) / (21268123041328003331696784759430206100968686472492093000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    ((23462266237616968890612534118376277631932832009863206627 : ℂ) / (65590891459455562274952884198082755615387429081165614812000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    (-(662174495610308817335583767443003907958709964597819424483076689516717952643218090324581278385797495081237225130646998405233 : ℂ) / (21193909235957523698423588626970025959548485590368499492165669631124207203479397523188897700008096707105864186815349141436000 : ℂ)) * p.p10 * p.p34 +
    ((48759936143813396642720058400839075813451378131623107241 : ℂ) / (24596584297295835853107331574281033355770285905437105554500 : ℂ)) * p.p11 ^ 2 * p.p22 +
    (-(2290072067085469199370941291566744275525826996639427390159 : ℂ) / (98386337189183343412429326297124133423081143621748422218000 : ℂ)) * p.p11 * p.p33 +
    ((1196684847537713378803639334843103626948035250042015997805452487021172862005704049676584239596433632238021077399821295555331 : ℂ) / (4768629578090442832145307441068255840898409257832912385737275667002946620782864442717501982501821759098819442033453556823100 : ℂ)) * p.p44 := by
  unfold deg6Chunk5Alg qf31
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk6Alg_eq (p : PS5) :
    deg6Chunk6Alg p =
    ((5064747448008083839426829202455749746440907134538367428904877026130546857 : ℂ) / (3841548214943685271678956954631906335626964313521991289786402966223461460000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(5064747448008083839426829202455749746440907134538367428904877026130546857 : ℂ) / (768309642988737054335791390926381267125392862704398257957280593244692292000 : ℂ)) * p.p01 * p.p43 +
    (-(5064747448008083839426829202455749746440907134538367428904877026130546857 : ℂ) / (768309642988737054335791390926381267125392862704398257957280593244692292000 : ℂ)) * p.p10 * p.p34 +
    ((5064747448008083839426829202455749746440907134538367428904877026130546857 : ℂ) / (153661928597747410867158278185276253425078572540879651591456118648938458400 : ℂ)) * p.p44 := by
  unfold deg6Chunk6Alg qf31
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk7Alg_eq (p : PS5) :
    deg6Chunk7Alg p =
    (-(2924782379 : ℂ) / (72281250000 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 4 +
    ((4784256781633175691381519206563 : ℂ) / (11619423589342343554775700000000 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 2 * p.p20 +
    (-(780167941418043448604305915723 : ℂ) / (1161942358934234355477570000000 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    (-(25 : ℂ) / (48 : ℂ)) * p.p01 ^ 4 * p.p20 ^ 2 +
    ((220699089011809726791927 : ℂ) / (156985294927344676215625 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((140789910233108299162348896356225951 : ℂ) / (537514535242976812843923882000000000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(194826555249817571711177789762395747 : ℂ) / (107502907048595362568784776400000000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    (-(8073188357234376586528965458255707 : ℂ) / (6718931690537210160549048525000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    ((259055719930629791802941301521 : ℂ) / (46477694357369374219102800000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    (-(3698533015319857535888888917 : ℂ) / (77462823928948957031838000000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    ((207493312766474997312976547069 : ℂ) / (58097117946711717773878500000 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(151527880676863761280303712941 : ℂ) / (11619423589342343554775700000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    ((4784256781633175691381519206563 : ℂ) / (11619423589342343554775700000000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 4 +
    (-(5763983800976445256377856752479 : ℂ) / (1742913538401351533216355000000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 2 * p.p20 +
    ((15354183981488279223898135671 : ℂ) / (3227617663706206542993250000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    ((644748338182887209478945532159 : ℂ) / (174291353840135153321635500000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p20 ^ 2 +
    (-(3502718112111390278227119 : ℂ) / (401882355014002371112000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    (-(194826555249817571711177789762395747 : ℂ) / (107502907048595362568784776400000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((2700543358855178098499303886527887 : ℂ) / (53751453524297681284392388200000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p11 ^ 2 +
    ((4897118276005386007273191220673579 : ℂ) / (477790697993757166972376784000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    ((1345353890824045625331729916801 : ℂ) / (14391286084149312258204120000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    ((61219783388703489984191897721449677 : ℂ) / (10750290704859536256878477640000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(67007778946722383763814398755374403 : ℂ) / (2150058140971907251375695528000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    ((176614303798679455283123616003289 : ℂ) / (5375145352429768128439238820000000 : ℂ)) * p.p01 ^ 2 * p.p11 ^ 2 * p.p20 +
    ((25943975246495012784109583029 : ℂ) / (15492564785789791406367600000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    (-(1916662640015307194777476124405963 : ℂ) / (134378633810744203210980970500000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((37121883053514062593877764309 : ℂ) / (516418826192993046878920000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(8073188357234376586528965458255707 : ℂ) / (6718931690537210160549048525000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    ((61219783388703489984191897721449677 : ℂ) / (10750290704859536256878477640000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((1608145877385551869427447844585701 : ℂ) / (335946584526860508027452426250000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    (-(10660463867614865299084469775377 : ℂ) / (557732332288432490629233600000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    (-(2020502275318276863168805541 : ℂ) / (15492564785789791406367600000 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    (-(131503104486851150077931682833 : ℂ) / (15492564785789791406367600000 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    ((85634894522590825161189349267 : ℂ) / (2323884717868468710955140000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(780167941418043448604305915723 : ℂ) / (1161942358934234355477570000000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    ((15354183981488279223898135671 : ℂ) / (3227617663706206542993250000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    (-(190733060985843375695016478471 : ℂ) / (23238847178684687109551400000 : ℂ)) * p.p01 * p.p03 * p.p20 ^ 2 +
    ((259055719930629791802941301521 : ℂ) / (46477694357369374219102800000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    ((1345353890824045625331729916801 : ℂ) / (14391286084149312258204120000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(67007778946722383763814398755374403 : ℂ) / (2150058140971907251375695528000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((11093345343205153215243859934825639 : ℂ) / (21500581409719072513756955280000000 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    ((7915709586647471761839492771589 : ℂ) / (3185271319958381113149178560000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    (-(10660463867614865299084469775377 : ℂ) / (557732332288432490629233600000 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    ((17892667642656033831328978519441961 : ℂ) / (215005814097190725137569552800000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(1286108302922997406327480721780759 : ℂ) / (4300116281943814502751391056000000 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    (-(32059335962825200328663855020981 : ℂ) / (716686046990635750458565176000000 : ℂ)) * p.p01 * p.p11 * p.p12 * p.p20 +
    (-(2187380782581575322276412113735721 : ℂ) / (143337209398127150091713035200000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((261169552232620162749858872827 : ℂ) / (4647769435736937421910280000 : ℂ)) * p.p01 * p.p20 * p.p23 +
    (-(16062385472189970783746973 : ℂ) / (17807545730792863685480000 : ℂ)) * p.p01 * p.p21 * p.p22 +
    (-(469788134501296213469587085017 : ℂ) / (1859107774294774968764112000 : ℂ)) * p.p01 * p.p43 +
    (-(25 : ℂ) / (48 : ℂ)) * p.p02 ^ 2 * p.p10 ^ 4 +
    ((644748338182887209478945532159 : ℂ) / (174291353840135153321635500000 : ℂ)) * p.p02 ^ 2 * p.p10 ^ 2 * p.p20 +
    (-(190733060985843375695016478471 : ℂ) / (23238847178684687109551400000 : ℂ)) * p.p02 ^ 2 * p.p10 * p.p30 +
    (-(35 : ℂ) / (16 : ℂ)) * p.p02 ^ 2 * p.p20 ^ 2 +
    ((5576668070372934289474653 : ℂ) / (401882355014002371112000 : ℂ)) * p.p02 ^ 2 * p.p40 +
    ((207493312766474997312976547069 : ℂ) / (58097117946711717773878500000 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    ((176614303798679455283123616003289 : ℂ) / (5375145352429768128439238820000000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p11 ^ 2 +
    (-(1916662640015307194777476124405963 : ℂ) / (134378633810744203210980970500000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    (-(32059335962825200328663855020981 : ℂ) / (716686046990635750458565176000000 : ℂ)) * p.p02 * p.p10 * p.p11 * p.p21 +
    (-(131503104486851150077931682833 : ℂ) / (15492564785789791406367600000 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    ((261169552232620162749858872827 : ℂ) / (4647769435736937421910280000 : ℂ)) * p.p02 * p.p10 * p.p32 +
    (-(2371436396533020149062116347 : ℂ) / (4647769435736937421910280000 : ℂ)) * p.p02 * p.p11 ^ 2 * p.p20 +
    ((4766204548264704774331349627 : ℂ) / (12394051828631833125094080000 : ℂ)) * p.p02 * p.p11 * p.p31 +
    (-(13234118683075154542556518567 : ℂ) / (1239405182863183312509408000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(27068951077264282492997957 : ℂ) / (321505884011201896889600 : ℂ)) * p.p02 * p.p42 +
    (-(3698533015319857535888888917 : ℂ) / (77462823928948957031838000000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(2020502275318276863168805541 : ℂ) / (15492564785789791406367600000 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    ((220699089011809726791927 : ℂ) / (156985294927344676215625 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(3502718112111390278227119 : ℂ) / (401882355014002371112000 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    ((5576668070372934289474653 : ℂ) / (401882355014002371112000 : ℂ)) * p.p04 * p.p20 ^ 2 +
    (-(151527880676863761280303712941 : ℂ) / (11619423589342343554775700000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    ((25943975246495012784109583029 : ℂ) / (15492564785789791406367600000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((37121883053514062593877764309 : ℂ) / (516418826192993046878920000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(1286108302922997406327480721780759 : ℂ) / (4300116281943814502751391056000000 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    (-(2187380782581575322276412113735721 : ℂ) / (143337209398127150091713035200000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    (-(16062385472189970783746973 : ℂ) / (17807545730792863685480000 : ℂ)) * p.p10 * p.p12 * p.p22 +
    ((85634894522590825161189349267 : ℂ) / (2323884717868468710955140000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(469788134501296213469587085017 : ℂ) / (1859107774294774968764112000 : ℂ)) * p.p10 * p.p34 +
    ((1679779486059086260850247210719 : ℂ) / (107502907048595362568784776400000 : ℂ)) * p.p11 ^ 4 +
    (-(445267619606321267178772782367363 : ℂ) / (31852713199583811131491785600000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((4766204548264704774331349627 : ℂ) / (12394051828631833125094080000 : ℂ)) * p.p11 * p.p13 * p.p20 +
    ((32004612591062626079092308053 : ℂ) / (413135060954394437503136000 : ℂ)) * p.p11 * p.p33 +
    (-(27068951077264282492997957 : ℂ) / (321505884011201896889600 : ℂ)) * p.p20 * p.p24 +
    ((979739598299460612369 : ℂ) / (69290061209310753640 : ℂ)) * p.p22 ^ 2 +
    ((47588501071122643538414831 : ℂ) / (64301176802240379377920 : ℂ)) * p.p44 := by
  unfold deg6Chunk7Alg qf22
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk8Alg_eq (p : PS5) :
    deg6Chunk8Alg p =
    (-(113524163086975402050111774059 : ℂ) / (11619423589342343554775700000000 : ℂ)) * p.p01 ^ 4 * p.p10 ^ 2 * p.p20 +
    ((1971152764811917487832946186709565980551290158801574143575103000678543 : ℂ) / (963460091516264512740800192895302846989340215739346531375943534170000000 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    ((41339199905565652071867740636241020065804117812688170564249020601 : ℂ) / (208270663968064097004064027863230187416632126186629168044951045000 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((9403464688218442857020574256630641479313084847387277040146699037476960809709 : ℂ) / (445696638335423963593894169233367097017268783801021705414511478907042000000000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(7001070730745730675091337846244096706902224924882613361415509514881327219513 : ℂ) / (89139327667084792718778833846673419403453756760204341082902295781408400000000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    ((186743047768906342036694670551363049300594420942477857087675511353536902707 : ℂ) / (5571207979192799544923677115417088712715859797512771317681393486338025000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    ((233260856957925682444371395211990298546009628329738364768497443948430859 : ℂ) / (192692018303252902548160038579060569397868043147869306275188706834000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    ((2295611291249503280982076413090357790745480034025841811698906156726297 : ℂ) / (64230672767750967516053346193020189799289347715956435425062902278000000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    (-(1657687113909631473208730772249547815409261600001851233966259144094089 : ℂ) / (8028834095968870939506668274127523724911168464494554428132862784750000 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(32161324278957212074423266109919912041600356733056335108834490512786041 : ℂ) / (9634600915162645127408001928953028469893402157393465313759435341700000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    (-(113524163086975402050111774059 : ℂ) / (11619423589342343554775700000000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 4 +
    ((99627485261157616235110899442567053186310264695191809943193740951669419 : ℂ) / (1445190137274396769111200289342954270484010323609019797063915301255000000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 2 * p.p20 +
    (-(9024868898117594275217430687032648920589436251850915234568680171258913 : ℂ) / (48173004575813225637040009644765142349467010786967326568797176708500000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    ((7301072364197247627561575048974693596569380636305985627476801469929799 : ℂ) / (144519013727439676911120028934295427048401032360901979706391530125500000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p20 ^ 2 +
    (-(878255274404064231632552914806595345372032173025976735660674199923721 : ℂ) / (1284613455355019350321066923860403795985786954319128708501258045560000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    (-(7001070730745730675091337846244096706902224924882613361415509514881327219513 : ℂ) / (89139327667084792718778833846673419403453756760204341082902295781408400000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    (-(2700543358855178098499303886527887 : ℂ) / (53751453524297681284392388200000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p11 ^ 2 +
    ((2708149534704626248878929035639332412076671774255474017507733841833194883363 : ℂ) / (1188524368894463902917051117955645592046050090136057881105363943752112000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    ((1963933494300275325554744003217176266530636022122955828515979319776799419 : ℂ) / (11932975591309878543343886726462305141024599298554798003065903049720000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    (-(6177757967742031880145855834806148600989523076021029669363562338527067228377 : ℂ) / (8913932766708479271877883384667341940345375676020434108290229578140840000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(22032654406621963256204350686520351204579997912938797332646124997845253577137 : ℂ) / (1782786553341695854375576676933468388069075135204086821658045915628168000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(139845025971324648156031008858815651210387838800829295655420418662662509029 : ℂ) / (4456966383354239635938941692333670970172687838010217054145114789070420000000 : ℂ)) * p.p01 ^ 2 * p.p11 ^ 2 * p.p20 +
    (-(21626377311547990171633035843001487898819754005229646024851174121666369 : ℂ) / (12846134553550193503210669238604037959857869543191287085012580455600000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    ((57213900777854479750300194561343526699870903719697702067757642400428008839 : ℂ) / (55712079791927995449236771154170887127158597975127713176813934863380250000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((6719830003424277682481199184883553194736216879751574281934116090119167 : ℂ) / (256922691071003870064213384772080759197157390863825741700251609112000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    ((186743047768906342036694670551363049300594420942477857087675511353536902707 : ℂ) / (5571207979192799544923677115417088712715859797512771317681393486338025000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    (-(6177757967742031880145855834806148600989523076021029669363562338527067228377 : ℂ) / (8913932766708479271877883384667341940345375676020434108290229578140840000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((7150377872892179786601763097483356245770156991329386217001359853666368729 : ℂ) / (278560398959639977246183855770854435635792989875638565884069674316901250000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    ((352807208762180117231901715836765249478877444838367889629901707078401571 : ℂ) / (4401942107016532973766855992428317007577963296800214374464310902785600000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    (-(4140407996898836039958588342867874888584753427458119819423419156153679 : ℂ) / (12846134553550193503210669238604037959857869543191287085012580455600000 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    ((4861716050595948095777101679682547975865277601770175388491921789841981 : ℂ) / (12846134553550193503210669238604037959857869543191287085012580455600000 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    ((5686548529978549079947937918440795209627674513375991006897505839640267 : ℂ) / (963460091516264512740800192895302846989340215739346531375943534170000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    ((1971152764811917487832946186709565980551290158801574143575103000678543 : ℂ) / (963460091516264512740800192895302846989340215739346531375943534170000000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    (-(9024868898117594275217430687032648920589436251850915234568680171258913 : ℂ) / (48173004575813225637040009644765142349467010786967326568797176708500000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    ((1841430275149118253090828924592946350582343432235842662682534859805607 : ℂ) / (6423067276775096751605334619302018979928934771595643542506290227800000 : ℂ)) * p.p01 * p.p03 * p.p20 ^ 2 +
    ((233260856957925682444371395211990298546009628329738364768497443948430859 : ℂ) / (192692018303252902548160038579060569397868043147869306275188706834000000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    ((1963933494300275325554744003217176266530636022122955828515979319776799419 : ℂ) / (11932975591309878543343886726462305141024599298554798003065903049720000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(22032654406621963256204350686520351204579997912938797332646124997845253577137 : ℂ) / (1782786553341695854375576676933468388069075135204086821658045915628168000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    (-(9270999761666535673146060828649991083503816467060020561855786863225861093499 : ℂ) / (17827865533416958543755766769334683880690751352040868216580459156281680000000 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    (-(7102969428520625079989592365956808700006417980537004686103674147702411057 : ℂ) / (2641165264209919784260113595456990204546777978080128624678586541671360000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    ((352807208762180117231901715836765249478877444838367889629901707078401571 : ℂ) / (4401942107016532973766855992428317007577963296800214374464310902785600000 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    ((9885288384829888193517049391729048620152324146905475852926315378428055795919 : ℂ) / (178278655334169585437557667693346838806907513520408682165804591562816800000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    ((1139028822059238627053525264659504257172706079382285047435767883888312274219 : ℂ) / (3565573106683391708751153353866936776138150270408173643316091831256336000000 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    ((21079785056523154888038308161068623693723006827435904257752869104120261241 : ℂ) / (594262184447231951458525558977822796023025045068028940552681971876056000000 : ℂ)) * p.p01 * p.p11 * p.p12 * p.p20 +
    ((2065764825333777827595126881883534148106012589778858477094021977064864259461 : ℂ) / (118852436889446390291705111795564559204605009013605788110536394375211200000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((56917442043430294379131530365440802146063969988880368914405954584703 : ℂ) / (96346009151626451274080019289530284698934021573934653137594353417000 : ℂ)) * p.p01 * p.p20 * p.p23 +
    ((16062385472189970783746973 : ℂ) / (17807545730792863685480000 : ℂ)) * p.p01 * p.p21 * p.p22 +
    (-(59622731894338941477095303420705924953821210077411077363357605259748101 : ℂ) / (513845382142007740128426769544161518394314781727651483400503218224000 : ℂ)) * p.p01 * p.p43 +
    ((7301072364197247627561575048974693596569380636305985627476801469929799 : ℂ) / (144519013727439676911120028934295427048401032360901979706391530125500000 : ℂ)) * p.p02 ^ 2 * p.p10 ^ 2 * p.p20 +
    ((1841430275149118253090828924592946350582343432235842662682534859805607 : ℂ) / (6423067276775096751605334619302018979928934771595643542506290227800000 : ℂ)) * p.p02 ^ 2 * p.p10 * p.p30 +
    ((77030413891577227067509374334810561142585804136569046427763442802451 : ℂ) / (154153614642602322038528030863248455518294434518295445020150965467200 : ℂ)) * p.p02 ^ 2 * p.p40 +
    (-(1657687113909631473208730772249547815409261600001851233966259144094089 : ℂ) / (8028834095968870939506668274127523724911168464494554428132862784750000 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    (-(139845025971324648156031008858815651210387838800829295655420418662662509029 : ℂ) / (4456966383354239635938941692333670970172687838010217054145114789070420000000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p11 ^ 2 +
    ((57213900777854479750300194561343526699870903719697702067757642400428008839 : ℂ) / (55712079791927995449236771154170887127158597975127713176813934863380250000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    ((21079785056523154888038308161068623693723006827435904257752869104120261241 : ℂ) / (594262184447231951458525558977822796023025045068028940552681971876056000000 : ℂ)) * p.p02 * p.p10 * p.p11 * p.p21 +
    ((4861716050595948095777101679682547975865277601770175388491921789841981 : ℂ) / (12846134553550193503210669238604037959857869543191287085012580455600000 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    ((56917442043430294379131530365440802146063969988880368914405954584703 : ℂ) / (96346009151626451274080019289530284698934021573934653137594353417000 : ℂ)) * p.p02 * p.p10 * p.p32 +
    ((2371436396533020149062116347 : ℂ) / (4647769435736937421910280000 : ℂ)) * p.p02 * p.p11 ^ 2 * p.p20 +
    ((21936707870616752356419199827284422085234447949964342302129188659212313 : ℂ) / (10276907642840154802568535390883230367886295634553029668010064364480000 : ℂ)) * p.p02 * p.p11 * p.p31 +
    ((20873274904833504893317577103652368725424441687438611736831103801343258251 : ℂ) / (11885243688944639029170511179556455920460500901360578811053639437521120000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(70833829634267250460509071044987770453802609950714810155388074013814601 : ℂ) / (3083072292852046440770560617264969110365888690365908900403019309344000 : ℂ)) * p.p02 * p.p42 +
    ((2295611291249503280982076413090357790745480034025841811698906156726297 : ℂ) / (64230672767750967516053346193020189799289347715956435425062902278000000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(4140407996898836039958588342867874888584753427458119819423419156153679 : ℂ) / (12846134553550193503210669238604037959857869543191287085012580455600000 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    ((41339199905565652071867740636241020065804117812688170564249020601 : ℂ) / (208270663968064097004064027863230187416632126186629168044951045000 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(878255274404064231632552914806595345372032173025976735660674199923721 : ℂ) / (1284613455355019350321066923860403795985786954319128708501258045560000 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    ((77030413891577227067509374334810561142585804136569046427763442802451 : ℂ) / (154153614642602322038528030863248455518294434518295445020150965467200 : ℂ)) * p.p04 * p.p20 ^ 2 +
    (-(32161324278957212074423266109919912041600356733056335108834490512786041 : ℂ) / (9634600915162645127408001928953028469893402157393465313759435341700000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    (-(21626377311547990171633035843001487898819754005229646024851174121666369 : ℂ) / (12846134553550193503210669238604037959857869543191287085012580455600000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((6719830003424277682481199184883553194736216879751574281934116090119167 : ℂ) / (256922691071003870064213384772080759197157390863825741700251609112000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    ((1139028822059238627053525264659504257172706079382285047435767883888312274219 : ℂ) / (3565573106683391708751153353866936776138150270408173643316091831256336000000 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    ((2065764825333777827595126881883534148106012589778858477094021977064864259461 : ℂ) / (118852436889446390291705111795564559204605009013605788110536394375211200000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((16062385472189970783746973 : ℂ) / (17807545730792863685480000 : ℂ)) * p.p10 * p.p12 * p.p22 +
    ((5686548529978549079947937918440795209627674513375991006897505839640267 : ℂ) / (963460091516264512740800192895302846989340215739346531375943534170000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(59622731894338941477095303420705924953821210077411077363357605259748101 : ℂ) / (513845382142007740128426769544161518394314781727651483400503218224000 : ℂ)) * p.p10 * p.p34 +
    (-(1679779486059086260850247210719 : ℂ) / (107502907048595362568784776400000 : ℂ)) * p.p11 ^ 4 +
    ((157997924980811466853635517581357904662133410162368705845790969745715679783 : ℂ) / (26411652642099197842601135954569902045467779780801286246785865416713600000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((21936707870616752356419199827284422085234447949964342302129188659212313 : ℂ) / (10276907642840154802568535390883230367886295634553029668010064364480000 : ℂ)) * p.p11 * p.p13 * p.p20 +
    (-(71132488198810348576476193411494265876913519602440824411288033255506451 : ℂ) / (1027690764284015480256853539088323036788629563455302966801006436448000 : ℂ)) * p.p11 * p.p33 +
    (-(70833829634267250460509071044987770453802609950714810155388074013814601 : ℂ) / (3083072292852046440770560617264969110365888690365908900403019309344000 : ℂ)) * p.p20 * p.p24 +
    (-(979739598299460612369 : ℂ) / (69290061209310753640 : ℂ)) * p.p22 ^ 2 +
    ((173667359558092911976699000050060078051908846028947865908614776843790621 : ℂ) / (616614458570409288154112123452993822073177738073181780080603861868800 : ℂ)) * p.p44 := by
  unfold deg6Chunk8Alg qf22
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk9Alg_eq (p : PS5) :
    deg6Chunk9Alg p =
    (-(187670330888768059845676097462000597327331 : ℂ) / (51823789069019349638856338618725544974648812500 : ℂ)) * p.p01 ^ 4 * p.p10 * p.p30 +
    ((70647850903937502255057363626492580998402859177 : ℂ) / (53274855162951891428744316100049860233938979250000 : ℂ)) * p.p01 ^ 4 * p.p40 +
    ((2093106985616530595129391959682011719946155624098557419136530290989866618853532627131827895423759153 : ℂ) / (363596062307574657837953990569566120988920825932352341871162411321463734451284760874314526735343550781250 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    ((808265911960282940325693493861259382688575880546481935833158902247943448659628039828265693782974026897 : ℂ) / (149510700820874699302966680922205588950644243623383282977421983535385887606368293671518133393573268081250000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    ((3246283415564958619846538171781772106699511216872542968087728192367491918323554575758711186405760353 : ℂ) / (116350739938423890508145276982261158716454664298352749398771971622868395024411123479780648555309936250000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    ((262965381630185756975348715313717608832428005795443115869340206069007440169055810003433766916353305255933 : ℂ) / (47843424262679903776949337895105788464206157959482650552775034731323484034037853974885802685943445786000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    ((10942638739139945903095967240383891122624846324960619935380715952242510858012306269528224664243392278471 : ℂ) / (6644920036483319969020741374320248397806410827705923687885421490461595004727479718734139261936589692500000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    (-(16191831239736513207136982192068869605187947594147511116859574873929565320267582546386704450190389763787 : ℂ) / (13289840072966639938041482748640496795612821655411847375770842980923190009454959437468278523873179385000000 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(2779144887594690133549103477090367048984640865375345678486666126616836203813860801492058181939610668711 : ℂ) / (106318720583733119504331861989123974364902573243294779006166743847385520075639675499746228190985435080000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    (-(58334792947736722183306838360563761099766181 : ℂ) / (1166035254052935366874267618921324761929598281250 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 ^ 2 * p.p20 +
    (-(203901771353893890059576991378898291230719346533 : ℂ) / (191789478586626809143479537960179496842180325300000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p10 * p.p30 +
    ((107490907379909732455725222493608325050741717433 : ℂ) / (479473696466567022858698844900448742105450813250000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p20 ^ 2 +
    (-(70928889094305412899347734454503104943637043053 : ℂ) / (12785965239108453942898635864011966456145355020000 : ℂ)) * p.p01 ^ 2 * p.p02 * p.p40 +
    ((808265911960282940325693493861259382688575880546481935833158902247943448659628039828265693782974026897 : ℂ) / (149510700820874699302966680922205588950644243623383282977421983535385887606368293671518133393573268081250000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((6520354505057245997212441296611710113915532542389232017440668841031465582307812194589024141116069817823398383 : ℂ) / (737745602130524116240558790342531258118058955735222471523791035557008123804863708292739077417247934020120000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    ((212299662713348499929367625583762308197815879013137228205285106866210206312995899322447986006653125084601 : ℂ) / (39869520218899919814124448245921490386838464966235542127312528942769570028364878312404835571619538155000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    (-(53559243707939379819862395227808110376644412864579665285624634796434677245209769425039054476326211715277 : ℂ) / (19137369705071961510779735158042315385682463183793060221110013892529393613615141589954321074377378314400000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(8022119809671087551483185607908228618577680740011190118897720628966314232550828160842308007787591920766687 : ℂ) / (95686848525359807553898675790211576928412315918965301105550069462646968068075707949771605371886891572000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(39446238949699560836482746672758946641481945501 : ℂ) / (26637427581475945714372158050024930116969489625000 : ℂ)) * p.p01 ^ 2 * p.p11 ^ 2 * p.p20 +
    (-(35793077777210422269019011631276487695131618238473582302206307302989899980156313769060825739264933562411 : ℂ) / (1328984007296663993804148274864049679561282165541184737577084298092319000945495943746827852387317938500000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    ((3494051509501645035533682759494217157255655616730359223854607997655315425232896736614837810943728900203 : ℂ) / (299021401641749398605933361844411177901288487246766565954843967070771775212736587343036266787146536162500 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((174889852462385962480000739701121485665958192270155252512720107589869570510876408741834785798502152417896057 : ℂ) / (819717335700582351378398655936145842353398839705802746137545595063342359783181898103043419352497704466800000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    ((3246283415564958619846538171781772106699511216872542968087728192367491918323554575758711186405760353 : ℂ) / (116350739938423890508145276982261158716454664298352749398771971622868395024411123479780648555309936250000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    (-(53559243707939379819862395227808110376644412864579665285624634796434677245209769425039054476326211715277 : ℂ) / (19137369705071961510779735158042315385682463183793060221110013892529393613615141589954321074377378314400000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((104207618580673012797996887308591367258299749740915835892532574460634248298149770536866676169784473862181 : ℂ) / (239217121313399518884746689475528942321030789797413252763875173656617420170189269874429013429717228930000000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    (-(1421128293609363388301777594082965312271625432190054723767800086263952118173698205234898909435069467733221 : ℂ) / (737745602130524116240558790342531258118058955735222471523791035557008123804863708292739077417247934020120000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    (-(72822062033168245944010700414879029432722987262003145084616509790829686570035257670664842256494959 : ℂ) / (10342287994526568045168469065089880774795970159853577724335286366477190668836544309313835427138661000 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    ((76392446352539356632308099349447595605160397298364953568386794355088861762948033824912340122034926229 : ℂ) / (159478080875599679256497792983685961547353859864942168509250115771078280113459513249619342286478152620000 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    ((1825878607908570803414183114589795802224463065695886080361534076398773448992028446954026197932533912649 : ℂ) / (23921712131339951888474668947552894232103078979741325276387517365661742017018926987442901342971722893000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(187670330888768059845676097462000597327331 : ℂ) / (51823789069019349638856338618725544974648812500 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 4 +
    (-(203901771353893890059576991378898291230719346533 : ℂ) / (191789478586626809143479537960179496842180325300000 : ℂ)) * p.p01 * p.p03 * p.p10 ^ 2 * p.p20 +
    ((159290571373951344506211248497695673426437741667 : ℂ) / (38357895717325361828695907592035899368436065060000 : ℂ)) * p.p01 * p.p03 * p.p20 ^ 2 +
    ((262965381630185756975348715313717608832428005795443115869340206069007440169055810003433766916353305255933 : ℂ) / (47843424262679903776949337895105788464206157959482650552775034731323484034037853974885802685943445786000000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    ((212299662713348499929367625583762308197815879013137228205285106866210206312995899322447986006653125084601 : ℂ) / (39869520218899919814124448245921490386838464966235542127312528942769570028364878312404835571619538155000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(8022119809671087551483185607908228618577680740011190118897720628966314232550828160842308007787591920766687 : ℂ) / (95686848525359807553898675790211576928412315918965301105550069462646968068075707949771605371886891572000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((4034447941206803754655362720934087477022715070362859783743840729724246571771143136355686088243529529951 : ℂ) / (1661230009120829992255185343580062099451602706926480921971355372615398751181869929683534815484147423125000 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    (-(14040120941482593187286803139961672073300933279470681307065804521478979053158935515222512108388680744033 : ℂ) / (159478080875599679256497792983685961547353859864942168509250115771078280113459513249619342286478152620000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    (-(1421128293609363388301777594082965312271625432190054723767800086263952118173698205234898909435069467733221 : ℂ) / (737745602130524116240558790342531258118058955735222471523791035557008123804863708292739077417247934020120000 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    ((2098312122945367345911859875970527890923334210583356514306420043268021519325501795351013190420726231044553 : ℂ) / (3827473941014392302155947031608463077136492636758612044222002778505878722723028317990864214875475662880000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(4034447941206803754655362720934087477022715070362859783743840729724246571771143136355686088243529529951 : ℂ) / (332246001824165998451037068716012419890320541385296184394271074523079750236373985936706963096829484625000 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    ((78410465553243676677893846737405531901334970021395523565108888031853384502152541757107795912551709165779 : ℂ) / (7973904043779983962824889649184298077367692993247108425462505788553914005672975662480967114323907631000000 : ℂ)) * p.p01 * p.p11 * p.p12 * p.p20 +
    ((65203965476192625424099144414641361456487079123732743296541421038201499170247012707180567226027977171339 : ℂ) / (265796801459332798760829654972809935912256433108236947515416859618463800189099188749365570477463587700000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    (-(576472545777529621661464707514378110345689010873254718626162014465937916271355227717626953298456918363883 : ℂ) / (19137369705071961510779735158042315385682463183793060221110013892529393613615141589954321074377378314400000 : ℂ)) * p.p01 * p.p20 * p.p23 +
    (-(10917892015901976000952946445772862053110111664630702720636683282255079316295720122226272885617560623047 : ℂ) / (10206597176038379472415858750955901539030647031356298784592007409349009927261408847975637906334601767680 : ℂ)) * p.p01 * p.p43 +
    ((107490907379909732455725222493608325050741717433 : ℂ) / (479473696466567022858698844900448742105450813250000 : ℂ)) * p.p02 ^ 2 * p.p10 ^ 2 * p.p20 +
    ((159290571373951344506211248497695673426437741667 : ℂ) / (38357895717325361828695907592035899368436065060000 : ℂ)) * p.p02 ^ 2 * p.p10 * p.p30 +
    (-(2049434830172692428173540017466094684505693897 : ℂ) / (1917894785866268091434795379601794968421803253000 : ℂ)) * p.p02 ^ 2 * p.p40 +
    (-(16191831239736513207136982192068869605187947594147511116859574873929565320267582546386704450190389763787 : ℂ) / (13289840072966639938041482748640496795612821655411847375770842980923190009454959437468278523873179385000000 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    (-(39446238949699560836482746672758946641481945501 : ℂ) / (26637427581475945714372158050024930116969489625000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p11 ^ 2 +
    ((3494051509501645035533682759494217157255655616730359223854607997655315425232896736614837810943728900203 : ℂ) / (299021401641749398605933361844411177901288487246766565954843967070771775212736587343036266787146536162500 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    ((78410465553243676677893846737405531901334970021395523565108888031853384502152541757107795912551709165779 : ℂ) / (7973904043779983962824889649184298077367692993247108425462505788553914005672975662480967114323907631000000 : ℂ)) * p.p02 * p.p10 * p.p11 * p.p21 +
    ((76392446352539356632308099349447595605160397298364953568386794355088861762948033824912340122034926229 : ℂ) / (159478080875599679256497792983685961547353859864942168509250115771078280113459513249619342286478152620000 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    (-(576472545777529621661464707514378110345689010873254718626162014465937916271355227717626953298456918363883 : ℂ) / (19137369705071961510779735158042315385682463183793060221110013892529393613615141589954321074377378314400000 : ℂ)) * p.p02 * p.p10 * p.p32 +
    ((1959236842499879972835991129635513164210437703835847047290919800481669111612514385981307616549000745933 : ℂ) / (63791232350239871702599117193474384618941543945976867403700046308431312045383805299847736914591261048000 : ℂ)) * p.p02 * p.p11 * p.p31 +
    ((3754495145403182099925866691382668793363250627367432594666599412156746471631999276817595372129711490058469 : ℂ) / (147549120426104823248111758068506251623611791147044494304758207111401624760972741658547815483449586804024000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(83188262272841364342399283439220225781325118129689128426141923478167096348369296476956315309749948227603 : ℂ) / (382747394101439230215594703160846307713649263675861204422200277850587872272302831799086421487547566288000 : ℂ)) * p.p02 * p.p42 +
    ((10942638739139945903095967240383891122624846324960619935380715952242510858012306269528224664243392278471 : ℂ) / (6644920036483319969020741374320248397806410827705923687885421490461595004727479718734139261936589692500000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(72822062033168245944010700414879029432722987262003145084616509790829686570035257670664842256494959 : ℂ) / (10342287994526568045168469065089880774795970159853577724335286366477190668836544309313835427138661000 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    ((70647850903937502255057363626492580998402859177 : ℂ) / (53274855162951891428744316100049860233938979250000 : ℂ)) * p.p04 * p.p10 ^ 4 +
    (-(70928889094305412899347734454503104943637043053 : ℂ) / (12785965239108453942898635864011966456145355020000 : ℂ)) * p.p04 * p.p10 ^ 2 * p.p20 +
    (-(2049434830172692428173540017466094684505693897 : ℂ) / (1917894785866268091434795379601794968421803253000 : ℂ)) * p.p04 * p.p20 ^ 2 +
    (-(2779144887594690133549103477090367048984640865375345678486666126616836203813860801492058181939610668711 : ℂ) / (106318720583733119504331861989123974364902573243294779006166743847385520075639675499746228190985435080000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    (-(35793077777210422269019011631276487695131618238473582302206307302989899980156313769060825739264933562411 : ℂ) / (1328984007296663993804148274864049679561282165541184737577084298092319000945495943746827852387317938500000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((174889852462385962480000739701121485665958192270155252512720107589869570510876408741834785798502152417896057 : ℂ) / (819717335700582351378398655936145842353398839705802746137545595063342359783181898103043419352497704466800000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(4034447941206803754655362720934087477022715070362859783743840729724246571771143136355686088243529529951 : ℂ) / (332246001824165998451037068716012419890320541385296184394271074523079750236373985936706963096829484625000 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    ((65203965476192625424099144414641361456487079123732743296541421038201499170247012707180567226027977171339 : ℂ) / (265796801459332798760829654972809935912256433108236947515416859618463800189099188749365570477463587700000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((1825878607908570803414183114589795802224463065695886080361534076398773448992028446954026197932533912649 : ℂ) / (23921712131339951888474668947552894232103078979741325276387517365661742017018926987442901342971722893000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(10917892015901976000952946445772862053110111664630702720636683282255079316295720122226272885617560623047 : ℂ) / (10206597176038379472415858750955901539030647031356298784592007409349009927261408847975637906334601767680 : ℂ)) * p.p10 * p.p34 +
    ((4034447941206803754655362720934087477022715070362859783743840729724246571771143136355686088243529529951 : ℂ) / (66449200364833199690207413743202483978064108277059236878854214904615950047274797187341392619365896925000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((1959236842499879972835991129635513164210437703835847047290919800481669111612514385981307616549000745933 : ℂ) / (63791232350239871702599117193474384618941543945976867403700046308431312045383805299847736914591261048000 : ℂ)) * p.p11 * p.p13 * p.p20 +
    (-(18347099632069402670250870213146590148455572099544030218540192356861318993457270919629275547093665040099 : ℂ) / (26579680145933279876082965497280993591225643310823694751541685961846380018909918874936557047746358770000 : ℂ)) * p.p11 * p.p33 +
    (-(83188262272841364342399283439220225781325118129689128426141923478167096348369296476956315309749948227603 : ℂ) / (382747394101439230215594703160846307713649263675861204422200277850587872272302831799086421487547566288000 : ℂ)) * p.p20 * p.p24 +
    ((306975435480524788322139364583900787715379460601103780153260647157509701831016109560444287147301160035464287 : ℂ) / (131154773712093176220543784949783334776543814352928439382007295210134777565309103696486947096399632714688000 : ℂ)) * p.p44 := by
  unfold deg6Chunk9Alg qf22
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk10Alg_eq (p : PS5) :
    deg6Chunk10Alg p =
    ((4034572810853304298996780495924287301930942285426510173217 : ℂ) / (194889080885300262244274355365952986594657599407754216890625000 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 3 * p.p11 +
    (-(34067953987597617828927841124802742557307550626857958252351 : ℂ) / (2504324689376108369838925466452495877741350152389641687044531250 : ℂ)) * p.p01 ^ 3 * p.p10 ^ 2 * p.p21 +
    (-(298735444177739035581718424070177174348390635948640206437 : ℂ) / (280640276474832377631755071726972300696306943147166072322500000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p11 * p.p20 +
    (-(243718027980792822230183501204058222892401364425078353693701 : ℂ) / (6411071204802837426787649194118389447017856390117482718834000000 : ℂ)) * p.p01 ^ 3 * p.p10 * p.p31 +
    ((1936763824577951868321291080222332141838591717196425517030165262419552891651484212519562044565108305396049442646246442355742287039 : ℂ) / (138372643957851505113242820254457013687863308645091486958435385183323972301885600953720885443987885821810062509012608182114992055000000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    ((1104946926239319578994834802621561768921279867818402179499847 : ℂ) / (16027678012007093566969122985295973617544640975293706797085000000 : ℂ)) * p.p01 ^ 3 * p.p20 * p.p21 +
    (-(1438360457591341960815846314671830685327509537309310202136314260988215163172241444841585541745518531267673195883908173247378676121 : ℂ) / (5534905758314060204529712810178280547514532345803659478337415407332958892075424038148835417759515432872402500360504327284599682200000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    (-(34067953987597617828927841124802742557307550626857958252351 : ℂ) / (2504324689376108369838925466452495877741350152389641687044531250 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 3 * p.p12 +
    ((219541178019860086996689601405407091167167681544349746101057299993764634665080587842838555691027335136089440025126829112252887037911781 : ℂ) / (284494155977342694512827238443163620142246962574308097186543151936914087052676795560850140472839093249641488518529922422428423665080000000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(5509145197759409659242637802198175753266380709095723872348923 : ℂ) / (24041517018010640350453684477943960426316961462940560195627500000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p11 * p.p21 +
    (-(26050108948858860378105172998752320750610354589258128487955043 : ℂ) / (115399281686451073682177685494131010046321415022114688939012000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p12 * p.p20 +
    (-(1448702220257133339610326157211244482652219763016460501853712048380060742849246226644007059858637602265313488656208588292839328388539 : ℂ) / (996283036496530836815348305832090498552615822244658706100734773319932600573576326866790375196712777917032450064890778911227942796000000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(8169819362166057555446091665032843581618390192054744247382861667140125844561645285385160816922826319485865075026125412356010902687 : ℂ) / (83023586374710903067945692152674208212717985187054892175061231109994383381131360572232531266392731493086037505407564909268995233000000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    ((283614536269576255854741301500082391929271768844379045299402574546812728529312565855931996918648210033531476857206172754318889321 : ℂ) / (2767452879157030102264856405089140273757266172901829739168707703666479446037712019074417708879757716436201250180252163642299841100000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    (-(4517695516992293248249369489818129100906505623963288516456985994644534947436756075651183466011432128271506165670542862600089201548529 : ℂ) / (2844941559773426945128272384431636201422469625743080971865431519369140870526767955608501404728390932496414885185299224224284236650800000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(298735444177739035581718424070177174348390635948640206437 : ℂ) / (280640276474832377631755071726972300696306943147166072322500000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 3 * p.p11 +
    (-(26050108948858860378105172998752320750610354589258128487955043 : ℂ) / (115399281686451073682177685494131010046321415022114688939012000000 : ℂ)) * p.p01 * p.p02 * p.p10 ^ 2 * p.p21 +
    ((134411146054120410248260325937146829439821599797044575731637959 : ℂ) / (288498204216127684205444213735327525115803537555286722347530000000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p11 * p.p20 +
    (-(7835851677614731332595575330077644423023065859196978961167153 : ℂ) / (11539928168645107368217768549413101004632141502211468893901200000 : ℂ)) * p.p01 * p.p02 * p.p10 * p.p31 +
    (-(2069233509619164352842480550786180813229008229522481660731917692509103854906031110568758183238094946535120080497168999883906821 : ℂ) / (4038112177758312406028486972406333084276166594701113432639164937256536156669813257404305995447117290519748905905037203758219612500 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    (-(724339120014943660622197843079778813844189369045144264729 : ℂ) / (3741870352997765035090067623026297342617425908628880964300000 : ℂ)) * p.p01 * p.p02 * p.p20 * p.p21 +
    ((3901056121516297246727903276867856094963085581299711736029848593939229085582109689486623367020120937747574729256073038113939447 : ℂ) / (1292195896882659969929115831170026586968373310304356298444532779922091570134340242369377918543077532966319649889611905202630276000 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(243718027980792822230183501204058222892401364425078353693701 : ℂ) / (6411071204802837426787649194118389447017856390117482718834000000 : ℂ)) * p.p01 * p.p10 ^ 3 * p.p13 +
    (-(5509145197759409659242637802198175753266380709095723872348923 : ℂ) / (24041517018010640350453684477943960426316961462940560195627500000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p11 * p.p12 +
    (-(1448702220257133339610326157211244482652219763016460501853712048380060742849246226644007059858637602265313488656208588292839328388539 : ℂ) / (996283036496530836815348305832090498552615822244658706100734773319932600573576326866790375196712777917032450064890778911227942796000000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((371348005908783647066296532834366367041545342814909693137129908105765017810194199233868039547121170985073808616296025419231425556029 : ℂ) / (1245353795620663546019185382290113123190769777805823382625918466649915750716970408583487968995890972396290562581113473639034928495000000 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    (-(10857910121834523969547176171730910731055958552288402797522992847147960697423157565071430462154590548740120789415238599904267223163 : ℂ) / (4151179318735545153397284607633710410635899259352744608753061555499719169056568028611626563319636574654301875270378245463449761650000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    (-(7835851677614731332595575330077644423023065859196978961167153 : ℂ) / (11539928168645107368217768549413101004632141502211468893901200000 : ℂ)) * p.p01 * p.p10 * p.p13 * p.p20 +
    (-(494207661055230010133808957299917374783306714534449519705021077920058806502832971190716229537631602199703913447400190949813708372531 : ℂ) / (39851321459861233472613932233283619942104632889786348244029390932797304022943053074671615007868511116681298002595631156449117711840000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(371348005908783647066296532834366367041545342814909693137129908105765017810194199233868039547121170985073808616296025419231425556029 : ℂ) / (249070759124132709203837076458022624638153955561164676525183693329983150143394081716697593799178194479258112516222694727806985699000000 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    (-(229529888757831591383936367302386944472468200976500421374711 : ℂ) / (400691950300177339174228074632399340438616024382342669927125000 : ℂ)) * p.p01 * p.p11 * p.p12 * p.p20 +
    ((182938848907625365355930735457066712615547709582840606163128424459339876619169911941017532790155857615176392202304203997408812857273 : ℂ) / (16604717274942180613589138430534841642543597037410978435012246221998876676226272114446506253278546298617207501081512981853799046600000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((701530193991976058789258219202048281464765096236551727963145260487612315947901861863328953449508808580187899098350415123008581811329 : ℂ) / (199256607299306167363069661166418099710523164448931741220146954663986520114715265373358075039342555583406490012978155782245588559200000 : ℂ)) * p.p01 * p.p20 * p.p23 +
    ((65204775179187783275568810106367319089727320787530415717278069481626793938174225717980439334261284764822762157061030080452015663547 : ℂ) / (7970264291972246694522786446656723988420926577957269648805878186559460804588610614934323001573702223336259600519126231289823542368000 : ℂ)) * p.p01 * p.p43 +
    ((1104946926239319578994834802621561768921279867818402179499847 : ℂ) / (16027678012007093566969122985295973617544640975293706797085000000 : ℂ)) * p.p02 * p.p10 ^ 3 * p.p12 +
    ((283614536269576255854741301500082391929271768844379045299402574546812728529312565855931996918648210033531476857206172754318889321 : ℂ) / (2767452879157030102264856405089140273757266172901829739168707703666479446037712019074417708879757716436201250180252163642299841100000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    (-(229529888757831591383936367302386944472468200976500421374711 : ℂ) / (400691950300177339174228074632399340438616024382342669927125000 : ℂ)) * p.p02 * p.p10 * p.p11 * p.p21 +
    (-(724339120014943660622197843079778813844189369045144264729 : ℂ) / (3741870352997765035090067623026297342617425908628880964300000 : ℂ)) * p.p02 * p.p10 * p.p12 * p.p20 +
    ((701530193991976058789258219202048281464765096236551727963145260487612315947901861863328953449508808580187899098350415123008581811329 : ℂ) / (199256607299306167363069661166418099710523164448931741220146954663986520114715265373358075039342555583406490012978155782245588559200000 : ℂ)) * p.p02 * p.p10 * p.p32 +
    ((2069233509619164352842480550786180813229008229522481660731917692509103854906031110568758183238094946535120080497168999883906821 : ℂ) / (807622435551662481205697394481266616855233318940222686527832987451307231333962651480861199089423458103949781181007440751643922500 : ℂ)) * p.p02 * p.p11 * p.p31 +
    ((120676647090606355679519685223213472245712599608798984825301203484263197293212870252920323610658626243030401173378471242318791 : ℂ) / (107682991406888330827426319264168882247364442525363024870377731660174297511195020197448159878589794413859970824134325433552523000 : ℂ)) * p.p02 * p.p20 * p.p22 +
    ((39393659215791529395193332620592460706798487893114144922167492764069432745199228435205464610074327440182946687551587163188966113 : ℂ) / (664188690997687224543565537221393665701743881496439137400489848879955067049050884577860250131141851944688300043260519274151961864000 : ℂ)) * p.p02 * p.p42 +
    ((1936763824577951868321291080222332141838591717196425517030165262419552891651484212519562044565108305396049442646246442355742287039 : ℂ) / (138372643957851505113242820254457013687863308645091486958435385183323972301885600953720885443987885821810062509012608182114992055000000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(2069233509619164352842480550786180813229008229522481660731917692509103854906031110568758183238094946535120080497168999883906821 : ℂ) / (4038112177758312406028486972406333084276166594701113432639164937256536156669813257404305995447117290519748905905037203758219612500 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    (-(1438360457591341960815846314671830685327509537309310202136314260988215163172241444841585541745518531267673195883908173247378676121 : ℂ) / (5534905758314060204529712810178280547514532345803659478337415407332958892075424038148835417759515432872402500360504327284599682200000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    (-(8169819362166057555446091665032843581618390192054744247382861667140125844561645285385160816922826319485865075026125412356010902687 : ℂ) / (83023586374710903067945692152674208212717985187054892175061231109994383381131360572232531266392731493086037505407564909268995233000000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    (-(4517695516992293248249369489818129100906505623963288516456985994644534947436756075651183466011432128271506165670542862600089201548529 : ℂ) / (2844941559773426945128272384431636201422469625743080971865431519369140870526767955608501404728390932496414885185299224224284236650800000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(371348005908783647066296532834366367041545342814909693137129908105765017810194199233868039547121170985073808616296025419231425556029 : ℂ) / (249070759124132709203837076458022624638153955561164676525183693329983150143394081716697593799178194479258112516222694727806985699000000 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    ((182938848907625365355930735457066712615547709582840606163128424459339876619169911941017532790155857615176392202304203997408812857273 : ℂ) / (16604717274942180613589138430534841642543597037410978435012246221998876676226272114446506253278546298617207501081512981853799046600000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((3901056121516297246727903276867856094963085581299711736029848593939229085582109689486623367020120937747574729256073038113939447 : ℂ) / (1292195896882659969929115831170026586968373310304356298444532779922091570134340242369377918543077532966319649889611905202630276000 : ℂ)) * p.p10 * p.p14 * p.p20 +
    ((65204775179187783275568810106367319089727320787530415717278069481626793938174225717980439334261284764822762157061030080452015663547 : ℂ) / (7970264291972246694522786446656723988420926577957269648805878186559460804588610614934323001573702223336259600519126231289823542368000 : ℂ)) * p.p10 * p.p34 +
    ((371348005908783647066296532834366367041545342814909693137129908105765017810194199233868039547121170985073808616296025419231425556029 : ℂ) / (49814151824826541840767415291604524927630791112232935305036738665996630028678816343339518759835638895851622503244538945561397139800000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((2069233509619164352842480550786180813229008229522481660731917692509103854906031110568758183238094946535120080497168999883906821 : ℂ) / (807622435551662481205697394481266616855233318940222686527832987451307231333962651480861199089423458103949781181007440751643922500 : ℂ)) * p.p11 * p.p13 * p.p20 +
    (-(18415741920673244370699659385549835456329498845402408859559275861424730007182548041717103089349231948360702002645599175515373891211 : ℂ) / (553490575831406020452971281017828054751453234580365947833741540733295889207542403814883541775951543287240250036050432728459968220000 : ℂ)) * p.p11 * p.p33 +
    ((39393659215791529395193332620592460706798487893114144922167492764069432745199228435205464610074327440182946687551587163188966113 : ℂ) / (664188690997687224543565537221393665701743881496439137400489848879955067049050884577860250131141851944688300043260519274151961864000 : ℂ)) * p.p20 * p.p24 +
    ((260121233660588118643725393827103810117477215772100939092308346492564271460244833252484332854230316632249879365535680475132948520164023 : ℂ) / (1365571948691244933661570744527185376682785420356678866495407129297187617852848618692080674269627647598279144888943627627656433592384000 : ℂ)) * p.p44 := by
  unfold deg6Chunk10Alg qf22
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk11Alg_eq (p : PS5) :
    deg6Chunk11Alg p =
    ((233050877003107216467478276002991987960932840514833146563755334552660391191 : ℂ) / (2218772393014560754675105508009914249180734544380829300031520489274524131000000 : ℂ)) * p.p01 ^ 3 * p.p11 * p.p30 +
    (-(173470145145814165517863466698492660637681220721645294709561429315976553251 : ℂ) / (221877239301456075467510550800991424918073454438082930003152048927452413100000 : ℂ)) * p.p01 ^ 3 * p.p41 +
    ((204447165523576808802270626703676641645352163000593245987757645978891942249807 : ℂ) / (1425561262511855284878755288896369905098621944764682825270251914358881754167500000 : ℂ)) * p.p01 ^ 2 * p.p10 ^ 2 * p.p22 +
    (-(43705851430733415925986454506302887897231086256708663434549740747212076533 : ℂ) / (110938619650728037733755275400495712459036727219041465001576024463726206550000 : ℂ)) * p.p01 ^ 2 * p.p10 * p.p32 +
    (-(5926474460072724515710201114110608681616662345258377777757750094945823631289593901737958835063595792765251390714163755646900454929656034263834881327198647 : ℂ) / (6632718821160131995908796651076652238748926659202464640710517274496508491884030587457709701664905142084792268988227578587950516141120242308621344026207240000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    (-(21527444923569670488960533340827549454115569051317972040701648012596714507 : ℂ) / (110938619650728037733755275400495712459036727219041465001576024463726206550000 : ℂ)) * p.p01 ^ 2 * p.p20 * p.p22 +
    ((178589916947336307286475345643510156376143681980939029563724241602341200801479 : ℂ) / (28511225250237105697575105777927398101972438895293656505405038287177635083350000 : ℂ)) * p.p01 ^ 2 * p.p42 +
    (-(149109991520424883600258966717607503019062317064934773585021437171630697 : ℂ) / (161875417778299665953923067218622148529722851000546884729926105735009056250 : ℂ)) * p.p01 * p.p02 * p.p11 * p.p30 +
    ((119779607016211834080059630533852583251089994229208753844013804393175307 : ℂ) / (21583389037106622127189742295816286470629713466739584630656814098001207500 : ℂ)) * p.p01 * p.p02 * p.p41 +
    (-(43705851430733415925986454506302887897231086256708663434549740747212076533 : ℂ) / (110938619650728037733755275400495712459036727219041465001576024463726206550000 : ℂ)) * p.p01 * p.p10 ^ 2 * p.p23 +
    ((44916913720148993032019893207821867857882190884899701108913791936846543421206208378032321730952929374531600668360224881108230489950084166468366815800296659487 : ℂ) / (127845655277861544221142055449502471901885561356127505949695220465920201181064689573247354499591046613684370984748086577282746198620092670498676406105144551000000 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    (-(1701419517245436144296055634436252411569575964900129713139979882709841439647 : ℂ) / (332815858952184113201265826201487137377110181657124395004728073391178619650000 : ℂ)) * p.p01 * p.p10 * p.p11 * p.p22 +
    ((6660345367776985437639893587458262647255317751017165030428143864449118679194462684155421506948932852128475610085623479435874697512398594720300880029309 : ℂ) / (322603055503897470618132132834467521339928339455372793808877299343215393574126001335491717007047915471050207635614181837935336388186782213454345526566500 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(44916913720148993032019893207821867857882190884899701108913791936846543421206208378032321730952929374531600668360224881108230489950084166468366815800296659487 : ℂ) / (25569131055572308844228411089900494380377112271225501189939044093184040236212937914649470899918209322736874196949617315456549239724018534099735281221028910200000 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    ((207101279935730963193029939233142668275334876720204862636684595060584668830688151892884387974472568741422686967417727959063586465791271501607177048835226919 : ℂ) / (6632718821160131995908796651076652238748926659202464640710517274496508491884030587457709701664905142084792268988227578587950516141120242308621344026207240000 : ℂ)) * p.p01 * p.p11 * p.p32 +
    ((8444294490328112886545756911192829292241935909931469502132232236504931 : ℂ) / (21583389037106622127189742295816286470629713466739584630656814098001207500 : ℂ)) * p.p01 * p.p20 * p.p23 +
    (-(88571872891321824760926776187418216945249852956381123555812299992447779062405205070185964802312415803994683520018507407921755925380225825200986203391062377 : ℂ) / (663271882116013199590879665107665223874892665920246464071051727449650849188403058745770970166490514208479226898822757858795051614112024230862134402620724000 : ℂ)) * p.p01 * p.p43 +
    (-(21527444923569670488960533340827549454115569051317972040701648012596714507 : ℂ) / (110938619650728037733755275400495712459036727219041465001576024463726206550000 : ℂ)) * p.p02 * p.p10 ^ 2 * p.p22 +
    ((8444294490328112886545756911192829292241935909931469502132232236504931 : ℂ) / (21583389037106622127189742295816286470629713466739584630656814098001207500 : ℂ)) * p.p02 * p.p10 * p.p32 +
    ((149109991520424883600258966717607503019062317064934773585021437171630697 : ℂ) / (32375083555659933190784613443724429705944570200109376945985221147001811250 : ℂ)) * p.p02 * p.p11 * p.p31 +
    ((43139971997929906327674426577209238362901414301963736544096260782309577 : ℂ) / (10791694518553311063594871147908143235314856733369792315328407049000603750 : ℂ)) * p.p02 * p.p20 * p.p22 +
    (-(198982508252897282402408425995421328714554962936555619893798389811143060469 : ℂ) / (4437544786029121509350211016019828498361469088761658600063040978549048262000 : ℂ)) * p.p02 * p.p42 +
    ((233050877003107216467478276002991987960932840514833146563755334552660391191 : ℂ) / (2218772393014560754675105508009914249180734544380829300031520489274524131000000 : ℂ)) * p.p03 * p.p10 ^ 3 * p.p11 +
    (-(149109991520424883600258966717607503019062317064934773585021437171630697 : ℂ) / (161875417778299665953923067218622148529722851000546884729926105735009056250 : ℂ)) * p.p03 * p.p10 * p.p11 * p.p20 +
    (-(173470145145814165517863466698492660637681220721645294709561429315976553251 : ℂ) / (221877239301456075467510550800991424918073454438082930003152048927452413100000 : ℂ)) * p.p10 ^ 3 * p.p14 +
    (-(5926474460072724515710201114110608681616662345258377777757750094945823631289593901737958835063595792765251390714163755646900454929656034263834881327198647 : ℂ) / (6632718821160131995908796651076652238748926659202464640710517274496508491884030587457709701664905142084792268988227578587950516141120242308621344026207240000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    ((178589916947336307286475345643510156376143681980939029563724241602341200801479 : ℂ) / (28511225250237105697575105777927398101972438895293656505405038287177635083350000 : ℂ)) * p.p10 ^ 2 * p.p24 +
    (-(44916913720148993032019893207821867857882190884899701108913791936846543421206208378032321730952929374531600668360224881108230489950084166468366815800296659487 : ℂ) / (25569131055572308844228411089900494380377112271225501189939044093184040236212937914649470899918209322736874196949617315456549239724018534099735281221028910200000 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    ((207101279935730963193029939233142668275334876720204862636684595060584668830688151892884387974472568741422686967417727959063586465791271501607177048835226919 : ℂ) / (6632718821160131995908796651076652238748926659202464640710517274496508491884030587457709701664905142084792268988227578587950516141120242308621344026207240000 : ℂ)) * p.p10 * p.p11 * p.p23 +
    ((119779607016211834080059630533852583251089994229208753844013804393175307 : ℂ) / (21583389037106622127189742295816286470629713466739584630656814098001207500 : ℂ)) * p.p10 * p.p14 * p.p20 +
    (-(88571872891321824760926776187418216945249852956381123555812299992447779062405205070185964802312415803994683520018507407921755925380225825200986203391062377 : ℂ) / (663271882116013199590879665107665223874892665920246464071051727449650849188403058745770970166490514208479226898822757858795051614112024230862134402620724000 : ℂ)) * p.p10 * p.p34 +
    ((44916913720148993032019893207821867857882190884899701108913791936846543421206208378032321730952929374531600668360224881108230489950084166468366815800296659487 : ℂ) / (5113826211114461768845682217980098876075422454245100237987808818636808047242587582929894179983641864547374839389923463091309847944803706819947056244205782040000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((149109991520424883600258966717607503019062317064934773585021437171630697 : ℂ) / (32375083555659933190784613443724429705944570200109376945985221147001811250 : ℂ)) * p.p11 * p.p13 * p.p20 +
    (-(110116379155559966663444816086563466933936754946733845975982719069625081301485793245556314892556340862505188300859126818364014267657395842812874697060159927 : ℂ) / (663271882116013199590879665107665223874892665920246464071051727449650849188403058745770970166490514208479226898822757858795051614112024230862134402620724000 : ℂ)) * p.p11 * p.p33 +
    (-(198982508252897282402408425995421328714554962936555619893798389811143060469 : ℂ) / (4437544786029121509350211016019828498361469088761658600063040978549048262000 : ℂ)) * p.p20 * p.p24 +
    ((138123881061929176848169096065861908507037910757869205773733632090882930691914889739170523223814323258323820075124908119554381745262991508401169502316349828347 : ℂ) / (170460873703815392294856073932669962535847415141503341266260293954560268241419586097663139332788062151579161312997448769710328264826790227331568541473526068000 : ℂ)) * p.p44 := by
  unfold deg6Chunk11Alg qf22
  ring
set_option maxHeartbeats 1200000 in
private lemma deg6Chunk12Alg_eq (p : PS5) :
    deg6Chunk12Alg p =
    ((20110866502596747231302355886554566381823705205738746014192706227952062416421779313 : ℂ) / (96033325815935065436308493602749188054352598601237263855524872873825451470412073035000 : ℂ)) * p.p01 ^ 2 * p.p11 * p.p31 +
    ((721448841438268240483645146716113328731134092199349293673354753390552638132425097776453 : ℂ) / (3702084710204296772569692428385981199495292676077696521630483849285971154184385415499250000 : ℂ)) * p.p01 * p.p10 * p.p11 ^ 3 +
    ((638098606208574807274897471249669066998423461802932631595989262570747226874067439 : ℂ) / (149468211386669362546783647630738035882260853854065780319883070620740002288579102000 : ℂ)) * p.p01 * p.p10 * p.p33 +
    (-(721448841438268240483645146716113328731134092199349293673354753390552638132425097776453 : ℂ) / (740416942040859354513938485677196239899058535215539304326096769857194230836877083099850000 : ℂ)) * p.p01 * p.p11 ^ 2 * p.p21 +
    (-(20110866502596747231302355886554566381823705205738746014192706227952062416421779313 : ℂ) / (9603332581593506543630849360274918805435259860123726385552487287382545147041207303500 : ℂ)) * p.p01 * p.p11 * p.p32 +
    (-(638098606208574807274897471249669066998423461802932631595989262570747226874067439 : ℂ) / (29893642277333872509356729526147607176452170770813156063976614124148000457715820400 : ℂ)) * p.p01 * p.p43 +
    ((20110866502596747231302355886554566381823705205738746014192706227952062416421779313 : ℂ) / (96033325815935065436308493602749188054352598601237263855524872873825451470412073035000 : ℂ)) * p.p10 ^ 2 * p.p11 * p.p13 +
    (-(721448841438268240483645146716113328731134092199349293673354753390552638132425097776453 : ℂ) / (740416942040859354513938485677196239899058535215539304326096769857194230836877083099850000 : ℂ)) * p.p10 * p.p11 ^ 2 * p.p12 +
    (-(20110866502596747231302355886554566381823705205738746014192706227952062416421779313 : ℂ) / (9603332581593506543630849360274918805435259860123726385552487287382545147041207303500 : ℂ)) * p.p10 * p.p11 * p.p23 +
    (-(638098606208574807274897471249669066998423461802932631595989262570747226874067439 : ℂ) / (29893642277333872509356729526147607176452170770813156063976614124148000457715820400 : ℂ)) * p.p10 * p.p34 +
    ((721448841438268240483645146716113328731134092199349293673354753390552638132425097776453 : ℂ) / (148083388408171870902787697135439247979811707043107860865219353971438846167375416619970000 : ℂ)) * p.p11 ^ 2 * p.p22 +
    ((20110866502596747231302355886554566381823705205738746014192706227952062416421779313 : ℂ) / (1920666516318701308726169872054983761087051972024745277110497457476509029408241460700 : ℂ)) * p.p11 * p.p33 +
    ((638098606208574807274897471249669066998423461802932631595989262570747226874067439 : ℂ) / (5978728455466774501871345905229521435290434154162631212795322824829600091543164080 : ℂ)) * p.p44 := by
  unfold deg6Chunk12Alg qf22
  ring


set_option maxHeartbeats 1200000 in
private lemma H6_poly_eq_sos_alg (p : PS5) :
    H6Alg p = deg6Chunk0Alg p + deg6Chunk1Alg p + deg6Chunk2Alg p + deg6Chunk3Alg p + deg6Chunk4Alg p + deg6Chunk5Alg p + deg6Chunk6Alg p + deg6Chunk7Alg p + deg6Chunk8Alg p + deg6Chunk9Alg p + deg6Chunk10Alg p + deg6Chunk11Alg p + deg6Chunk12Alg p + deg6UniqAlg p := by
  rw [H6Alg_eq, deg6Chunk0Alg_eq, deg6Chunk1Alg_eq, deg6Chunk2Alg_eq, deg6Chunk3Alg_eq, deg6Chunk4Alg_eq, deg6Chunk5Alg_eq, deg6Chunk6Alg_eq, deg6Chunk7Alg_eq, deg6Chunk8Alg_eq, deg6Chunk9Alg_eq, deg6Chunk10Alg_eq, deg6Chunk11Alg_eq, deg6Chunk12Alg_eq, deg6UniqAlg_eq]
  ring

set_option linter.unusedSimpArgs false in
private lemma deg6Chunk0_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk0 w : ℝ) : ℂ) = deg6Chunk0Alg (ps5Of w) := by
  unfold deg6Chunk0 deg6Chunk0Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq40_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk1_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk1 w : ℝ) : ℂ) = deg6Chunk1Alg (ps5Of w) := by
  unfold deg6Chunk1 deg6Chunk1Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq40_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk2_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk2 w : ℝ) : ℂ) = deg6Chunk2Alg (ps5Of w) := by
  unfold deg6Chunk2 deg6Chunk2Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq31_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk3_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk3 w : ℝ) : ℂ) = deg6Chunk3Alg (ps5Of w) := by
  unfold deg6Chunk3 deg6Chunk3Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq31_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk4_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk4 w : ℝ) : ℂ) = deg6Chunk4Alg (ps5Of w) := by
  unfold deg6Chunk4 deg6Chunk4Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq31_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk5_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk5 w : ℝ) : ℂ) = deg6Chunk5Alg (ps5Of w) := by
  unfold deg6Chunk5 deg6Chunk5Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq31_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk6_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk6 w : ℝ) : ℂ) = deg6Chunk6Alg (ps5Of w) := by
  unfold deg6Chunk6 deg6Chunk6Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq31_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk7_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk7 w : ℝ) : ℂ) = deg6Chunk7Alg (ps5Of w) := by
  unfold deg6Chunk7 deg6Chunk7Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq22_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk8_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk8 w : ℝ) : ℂ) = deg6Chunk8Alg (ps5Of w) := by
  unfold deg6Chunk8 deg6Chunk8Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq22_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk9_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk9 w : ℝ) : ℂ) = deg6Chunk9Alg (ps5Of w) := by
  unfold deg6Chunk9 deg6Chunk9Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq22_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk10_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk10 w : ℝ) : ℂ) = deg6Chunk10Alg (ps5Of w) := by
  unfold deg6Chunk10 deg6Chunk10Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq22_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk11_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk11 w : ℝ) : ℂ) = deg6Chunk11Alg (ps5Of w) := by
  unfold deg6Chunk11 deg6Chunk11Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq22_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]
set_option linter.unusedSimpArgs false in
private lemma deg6Chunk12_cast (w : Fin 5 → ℂ) :
    ((deg6Chunk12 w : ℝ) : ℂ) = deg6Chunk12Alg (ps5Of w) := by
  unfold deg6Chunk12 deg6Chunk12Alg
  dsimp only
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, sq22_cast_eq]
  simp only [map_add, map_mul, map_div₀, map_pow, map_neg, map_one, map_zero, map_ofNat,
    ps5Of_conj_10, ps5Of_conj_01, ps5Of_conj_20, ps5Of_conj_02, ps5Of_conj_11, ps5Of_conj_30, ps5Of_conj_03, ps5Of_conj_21, ps5Of_conj_12, ps5Of_conj_40, ps5Of_conj_04, ps5Of_conj_31, ps5Of_conj_13, ps5Of_conj_22, ps5Of_conj_41, ps5Of_conj_14, ps5Of_conj_32, ps5Of_conj_23, ps5Of_conj_42, ps5Of_conj_24, ps5Of_conj_33, ps5Of_conj_43, ps5Of_conj_34, ps5Of_conj_44]


private lemma deg6GlobalUniqSq_cast (w : Fin 5 → ℂ) :
    ((deg6GlobalUniqSq w : ℝ) : ℂ) = deg6UniqAlg (ps5Of w) := by
  have hsq : deg6GlobalUniqSq w =
      ((1 : ℝ) / (1250 : ℝ)) * sq22 w 0 0 0 (-(ps5Of w).p10 * (ps5Of w).p11) (5 * (ps5Of w).p11) 0 0 0 0 := by
    unfold deg6GlobalUniqSq sq22 ps5Of
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  rw [hsq]
  unfold deg6UniqAlg
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sq22_cast_eq]
  simp only [map_mul, map_neg, map_zero, map_ofNat, ps5Of_conj_10, ps5Of_conj_11]

/-- **Exact Global 36-Square Rational Power-Sum SOS Identity for Degree 6**:
    For EVERY `w : Fin 5 → ℂ`:
      `∑ j : Fin 5, ‖P6 w j‖^2 - 100 * ∑ j : Fin 5, ‖w j‖^8`
        `= deg6GlobalSosRest w + deg6GlobalUniqSq w`. -/
theorem H6_exact_sos (w : Fin 5 → ℂ) :
    ∑ j : Fin 5, ‖P6 w j‖ ^ 2 - 100 * ∑ j : Fin 5, ‖w j‖ ^ 8 =
      deg6GlobalSosRest w + deg6GlobalUniqSq w := by
  apply Complex.ofReal_injective
  rw [H6_cast_eq, H6_poly_eq_sos_alg]
  unfold deg6GlobalSosRest
  push_cast
  rw [deg6Chunk0_cast, deg6Chunk1_cast, deg6Chunk2_cast, deg6Chunk3_cast, deg6Chunk4_cast, deg6Chunk5_cast, deg6Chunk6_cast, deg6Chunk7_cast, deg6Chunk8_cast, deg6Chunk9_cast, deg6Chunk10_cast, deg6Chunk11_cast, deg6Chunk12_cast, deg6GlobalUniqSq_cast]

/-! ### Part 4: Unconditional Global Weighted `L^2` & Classical Dual Smale Theorems for Degree 6 -/

private lemma eq_all_of_uniq_sq_zero (w : Fin 5 → ℂ)
    (h0 : deg6GlobalUniqSq w = 0) :
    w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 := by
  by_cases hall0 : ∀ j : Fin 5, w j = 0
  · exact ⟨by rw [hall0 0, hall0 1], by rw [hall0 1, hall0 2],
           by rw [hall0 2, hall0 3], by rw [hall0 3, hall0 4]⟩
  · push Not at hall0
    obtain ⟨j0, hj0⟩ := hall0
    have hp11_pos : (0 : ℝ) < ∑ j : Fin 5, ‖w j‖ ^ 2 := by
      have hterm_pos : 0 < ‖w j0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj0)
      have hle : ‖w j0‖ ^ 2 ≤ ∑ j : Fin 5, ‖w j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 5 => ‖w j‖ ^ 2) (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ j0)
      linarith
    have hp11_ne : psum5 w 1 1 ≠ 0 := by
      rw [psum5_one_one_eq_sum_norm_sq]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hp11_pos)
    unfold deg6GlobalUniqSq at h0
    have hsum0 : ∑ j : Fin 5, ‖(5 * w j - psum5 w 1 0) * starRingEnd ℂ (w j) * psum5 w 1 1‖ ^ 2 = 0 := by
      have h1250 : ((1 : ℝ) / (1250 : ℝ)) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h1250
    have heach0 : ∀ j : Fin 5, (5 * w j - psum5 w 1 0) * starRingEnd ℂ (w j) = 0 := by
      intro j
      let g : Fin 5 → ℝ := fun k => ‖(5 * w k - psum5 w 1 0) * starRingEnd ℂ (w k) * psum5 w 1 1‖ ^ 2
      have hle : g j ≤ ∑ k : Fin 5, g k :=
        Finset.single_le_sum (f := g) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have hnn : 0 ≤ g j := sq_nonneg _
      have hsq0 : g j = 0 := by
        have hgsum : ∑ k : Fin 5, g k = 0 := hsum0
        linarith
      have hm0 : (5 * w j - psum5 w 1 0) * starRingEnd ℂ (w j) * psum5 w 1 1 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact (mul_eq_zero.mp hm0).resolve_right hp11_ne
    have hcase : ∀ j : Fin 5, w j ≠ 0 → 5 * w j = psum5 w 1 0 := by
      intro j hj
      have hcb : starRingEnd ℂ (w j) ≠ 0 := fun h => hj (by simpa using congrArg (starRingEnd ℂ) h)
      have hsub := (mul_eq_zero.mp (heach0 j)).resolve_right hcb
      exact sub_eq_zero.mp hsub
    -- Since `w j0 ≠ 0`, `5 * w j0 = p10 ≠ 0`. Thus every nonzero `w j` equals `p10 / 5`,
    -- and summing `w j` over `j : Fin 5` forces all 5 entries to be nonzero!
    have hp10_ne : psum5 w 1 0 ≠ 0 := by
      have := hcase j0 hj0
      rw [← this]
      exact mul_ne_zero (by norm_num) hj0
    -- Suppose for contradiction some `w j1 = 0`; count nonzero entries ≤ 4, contradicting `∑ w j = p10`.
    have hall_ne : ∀ j : Fin 5, w j ≠ 0 := by
      intro j1 hj1
      have h5sum : 5 * psum5 w 1 0 = ∑ k : Fin 5, (if w k = 0 then (0 : ℂ) else psum5 w 1 0) := by
        have hdef : psum5 w 1 0 = ∑ k : Fin 5, w k := by
          unfold psum5; apply Finset.sum_congr rfl; intro k _; simp
        conv_lhs => rw [hdef, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : w k = 0
        · simp [hk]
        · simp [hk, hcase k hk]
      have hcnt : ∑ k : Fin 5, (if w k = 0 then (0 : ℂ) else psum5 w 1 0) =
          (((Finset.univ.filter (fun k : Fin 5 => w k ≠ 0)).card : ℕ) : ℂ) * psum5 w 1 0 := by
        rw [← Finset.sum_filter_ne_zero]
        have hfilt : (Finset.univ.filter (fun k : Fin 5 => (if w k = 0 then (0 : ℂ) else psum5 w 1 0) ≠ 0)) =
            Finset.univ.filter (fun k : Fin 5 => w k ≠ 0) := by
          ext k; simp [hp10_ne]
        rw [hfilt]
        have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => w k ≠ 0),
            (if w k = 0 then (0 : ℂ) else psum5 w 1 0) =
            ∑ _k ∈ Finset.univ.filter (fun k : Fin 5 => w k ≠ 0), psum5 w 1 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have hne : w k ≠ 0 := (Finset.mem_filter.mp hk).2
          simp [hne]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hcnt] at h5sum
      have hcard_eq : (5 : ℂ) = (((Finset.univ.filter (fun k : Fin 5 => w k ≠ 0)).card : ℕ) : ℂ) :=
        mul_right_cancel₀ hp10_ne h5sum
      have hcard_nat : (Finset.univ.filter (fun k : Fin 5 => w k ≠ 0)).card = 5 := by
        exact_mod_cast hcard_eq.symm
      have hlt : (Finset.univ.filter (fun k : Fin 5 => w k ≠ 0)).card < (Finset.univ : Finset (Fin 5)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : j1 ∈ Finset.univ.filter (fun k : Fin 5 => w k ≠ 0) := by
          rw [heq]; exact Finset.mem_univ j1
        exact (Finset.mem_filter.mp hmem).2 hj1
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    have heq_all : ∀ i j : Fin 5, w i = w j := by
      intro i j
      have hi := hcase i (hall_ne i)
      have hj := hcase j (hall_ne j)
      have h5 : (5 : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h5 (hi.trans hj.symm)
    exact ⟨heq_all 0 1, heq_all 1 2, heq_all 2 3, heq_all 3 4⟩

/-- **Global Polynomial Form of the Degree-6 Weighted `L^2` Dual Smale Inequality**:
    For EVERY `w : Fin 5 → ℂ` (even allowing zero components):
      `100 * ∑ j, ‖w j‖^8 ≤ ∑ j, ‖P6 w j‖^2`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3 = w 4`. -/
theorem degree6_weighted_L2_global_poly (w : Fin 5 → ℂ) :
    100 * ∑ j : Fin 5, ‖w j‖ ^ 8 ≤ ∑ j : Fin 5, ‖P6 w j‖ ^ 2 ∧
      (∑ j : Fin 5, ‖P6 w j‖ ^ 2 = 100 * ∑ j : Fin 5, ‖w j‖ ^ 8 ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4) := by
  have hsos := H6_exact_sos w
  have hrest := deg6GlobalSosRest_nonneg w
  have huniq := deg6GlobalUniqSq_nonneg w
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have huniq0 : deg6GlobalUniqSq w = 0 := by linarith
    exact eq_all_of_uniq_sq_zero w huniq0
  · rintro ⟨h01, h12, h23, h34⟩
    have hw_eq : ∀ k : Fin 5, w k = w 0 := by
      intro k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
    have hP6_eq : ∀ j : Fin 5, P6 w j = 10 * w 0 ^ 4 := by
      intro j
      unfold P6
      have hfun : w = fun _ : Fin 5 => w 0 := funext hw_eq
      rw [hfun]
      simp only [elemSym_const]
      have hc2 : Nat.choose 5 2 = 10 := by decide
      have hc3 : Nat.choose 5 3 = 10 := by decide
      have hc4 : Nat.choose 5 4 = 5 := by decide
      rw [hc2, hc3, hc4]
      norm_num
      ring
    have hsum_P6 : ∑ j : Fin 5, ‖P6 w j‖ ^ 2 = 5 * (100 * ‖w 0‖ ^ 8) := by
      have hterm : ∀ j : Fin 5, ‖P6 w j‖ ^ 2 = 100 * ‖w 0‖ ^ 8 := by
        intro j
        rw [hP6_eq j, norm_mul, norm_pow, Complex.norm_ofNat]
        ring
      simp_rw [hterm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsum_w8 : ∑ j : Fin 5, ‖w j‖ ^ 8 = 5 * ‖w 0‖ ^ 8 := by
      have hterm : ∀ j : Fin 5, ‖w j‖ ^ 8 = ‖w 0‖ ^ 8 := fun j => by rw [hw_eq j]
      simp_rw [hterm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum_P6, hsum_w8]
    ring

/-- **Unconditional Global Weighted `L^2` Dual Smale Inequality for Degree 6 (`w : Fin 5 → ℂ`)**:
    For EVERY `w : Fin 5 → ℂ` with `∀ j, w j ≠ 0`:
      `∑ j, ‖w j‖^8 ≤ ∑ j, ‖w j‖^8 * ‖6 * Q_j(w)‖^2`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3 = w 4`. -/
theorem degree6_weighted_L2_global (w : Fin 5 → ℂ) (hw : ∀ j, w j ≠ 0) :
    ∑ j : Fin 5, ‖w j‖ ^ 8 ≤ ∑ j : Fin 5, ‖w j‖ ^ 8 * ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 ∧
      (∑ j : Fin 5, ‖w j‖ ^ 8 * ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 = ∑ j : Fin 5, ‖w j‖ ^ 8 ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4) := by
  have hP6_norm : ∑ j : Fin 5, ‖P6 w j‖ ^ 2 =
      100 * ∑ j : Fin 5, ‖w j‖ ^ 8 * ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ten_mul_pow_four_mul_six_quotient w j (hw j)]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  have hmain := degree6_weighted_L2_global_poly w
  rw [hP6_norm] at hmain
  refine ⟨by linarith [hmain.1], ?_⟩
  constructor
  · intro heq
    exact hmain.2.mp (by linarith)
  · intro hdiag
    have := hmain.2.mpr hdiag
    linarith

/-- **Unconditional Global Classical Dual Smale Conjecture in Degree 6 (on `w : Fin 5 → ℂ`)**:
    For EVERY `w : Fin 5 → ℂ` with `∀ j, w j ≠ 0`:
      1. `∃ j : Fin 5, 1 ≤ ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖`, and
      2. `(∀ j : Fin 5, ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ≤ 1) ↔`
         `w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4`. -/
theorem degree6_dual_smale_global (w : Fin 5 → ℂ) (hw : ∀ j, w j ≠ 0) :
    (∃ j : Fin 5, 1 ≤ ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖) ∧
      ((∀ j : Fin 5, ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ≤ 1) ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4) := by
  have hL2 := degree6_weighted_L2_global w hw
  constructor
  · by_contra hno
    push Not at hno
    have hlt : ∑ j : Fin 5, ‖w j‖ ^ 8 * ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 <
        ∑ j : Fin 5, ‖w j‖ ^ 8 := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
      intro j _
      have hwpos : 0 < ‖w j‖ ^ 8 := pow_pos (norm_pos_iff.mpr (hw j)) 8
      have hqlt : ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 < 1 := by
        have hnn : 0 ≤ ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ := norm_nonneg _
        nlinarith [hno j]
      nlinarith
    linarith [hL2.1]
  · constructor
    · intro hle
      have hsum_le : ∑ j : Fin 5, ‖w j‖ ^ 8 * ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 ≤
          ∑ j : Fin 5, ‖w j‖ ^ 8 := by
        apply Finset.sum_le_sum
        intro j _
        have hwnn : 0 ≤ ‖w j‖ ^ 8 := pow_nonneg (norm_nonneg _) 8
        have hqle : ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 ≤ 1 := by
          have hnn : 0 ≤ ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ := norm_nonneg _
          nlinarith [hle j]
        nlinarith
      exact hL2.2.mp (le_antisymm hsum_le hL2.1)
    · rintro ⟨h01, h12, h23, h34⟩ j
      have hw_eq : ∀ k : Fin 5, w k = w 0 := by
        intro k; fin_cases k
        · rfl
        · exact h01.symm
        · exact (h01.trans h12).symm
        · exact (h01.trans (h12.trans h23)).symm
        · exact (h01.trans (h12.trans (h23.trans h34))).symm
      have hP6_eq : P6 w j = 10 * w 0 ^ 4 := by
        unfold P6
        have hfun : w = fun _ : Fin 5 => w 0 := funext hw_eq
        rw [hfun]
        simp only [elemSym_const]
        have hc2 : Nat.choose 5 2 = 10 := by decide
        have hc3 : Nat.choose 5 3 = 10 := by decide
        have hc4 : Nat.choose 5 4 = 5 := by decide
        rw [hc2, hc3, hc4]
        norm_num
        ring
      have hq_eq : (6 : ℂ) * dualSmaleQuotient 6 w j = 1 := by
        have hmul := ten_mul_pow_four_mul_six_quotient w j (hw j)
        rw [hP6_eq, hw_eq j] at hmul
        have hne : (10 : ℂ) * w 0 ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 (hw 0))
        exact mul_left_cancel₀ hne (by rw [hmul, mul_one])
      rw [hq_eq, norm_one]

/-! ### Part 5: Literal `P : ℂ[X]` Lifted Unconditional Global Degree-6 Dual Smale Theorem -/

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global Weighted `L^2` and Classical Dual Smale
    Conjecture for ALL Complex Sextics `n = 6`, with Strict Uniqueness of the Extremal Sextic)**:
    For EVERY normalized degree-6 polynomial `P : ℂ[X]` (`P.natDegree = 6`, `P(0) = 0`, `P'(0) = 1`):
      1. **Global Weighted `L^2` Inequality**:
         `((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 8)).sum ≤`
         `((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 8 * ‖(6 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum`
      2. **Classical Dual Smale Mean Value Conjecture (`n = 6`)**:
         `∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 / 6 ≤ ‖P.eval ζ / ζ‖`
         (equivalently `1 ≤ ‖(6 : ℂ) * (P.eval ζ / ζ)‖`)
      3. **Strict Equality Characterization**:
         `(∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 6) ↔`
         `∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)`. -/
theorem degree6_dual_smale_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 6)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    (((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 8)).sum ≤
      ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 8 * ‖(6 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum) ∧
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 / 6 : ℝ) ≤ ‖P.eval ζ / ζ‖) ∧
    ((∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 6) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 6) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hL2 := degree6_weighted_L2_global w hw
  have hDS := degree6_dual_smale_global w hw
  have hQne : derivative P ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP'0; exact zero_ne_one hP'0
  have hsum_lhs : ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 8)).sum = ∑ j : Fin 5, ‖w j‖ ^ 8 := by
    rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp only [Function.comp_apply, norm_inv, inv_inv]
  have hsum_rhs : ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 8 * ‖(6 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum =
      ∑ j : Fin 5, ‖w j‖ ^ 8 * ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 := by
    rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp only [Function.comp_apply, norm_inv, inv_inv]
    rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
  have hnorm6 : ∀ x : ℂ, ‖(6 : ℂ) * x‖ = 6 * ‖x‖ := fun x => by
    rw [norm_mul, Complex.norm_ofNat]
  refine ⟨by rw [hsum_lhs, hsum_rhs]; exact hL2.1, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hDS.1
    refine ⟨(w j)⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (n := 6) (by omega) w j (hw j)
    · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
      rw [hnorm6] at hj
      linarith
  · have hequiv_le : (∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 6) ↔
        (∀ j : Fin 5, ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ≤ 1) := by
      constructor
      · intro hall j
        have hcrit : (derivative P).eval (w j)⁻¹ = 0 := by
          rw [hP]; exact is_critical_point_inv (n := 6) (by omega) w j (hw j)
        have hle := hall (w j)⁻¹ hcrit
        rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)] at hle
        rw [hnorm6]; linarith
      · intro hall ζ hζ
        have hmem : ζ ∈ (derivative P).roots := (Polynomial.mem_roots hQne).mpr hζ
        rw [hroots, Multiset.mem_coe, List.mem_ofFn] at hmem
        obtain ⟨j, rfl⟩ := hmem
        have hle := hall j
        rw [hnorm6] at hle
        rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
        linarith
    rw [hequiv_le, hDS.2]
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
        rw [← hP]
        apply Polynomial.funext; intro z
        rw [heval z]
        simpa using (polyFromInvCrits_const_eval (n := 6) (by omega) c hc z).symm
      have hderiv : derivative (polyFromInvCrits 6 w) = derivative (polyFromInvCrits 6 (fun _ => c)) :=
        congrArg derivative hPeq
      have hroot : ∀ j : Fin 5, w j = c := by
        intro j
        have hr : (derivative (polyFromInvCrits 6 (fun _ => c))).eval (w j)⁻¹ = 0 := by
          rw [← hderiv]
          exact is_critical_point_inv (n := 6) (by omega) w j (hw j)
        have hev : (derivative (polyFromInvCrits 6 (fun _ => c))).eval (w j)⁻¹ = (1 - c * (w j)⁻¹) ^ 5 := by
          rw [derivative_polyFromInvCrits]
          have h1 : (∑ m ∈ Finset.range 6, C ((-1 : ℂ) ^ m * elemSym 5 (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
              ∑ m ∈ Finset.range 6, (-1 : ℂ) ^ m * elemSym 5 (fun _ => c) m * ((w j)⁻¹) ^ m := by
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
      exact ⟨by rw [hroot 0, hroot 1], by rw [hroot 1, hroot 2],
             by rw [hroot 2, hroot 3], by rw [hroot 3, hroot 4]⟩

end DualSmaleLp
