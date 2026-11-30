/-
  DualSmaleLp/Degree4L4Global.lean

  Unconditional pure algebraic Sum-of-Squares proof of the global L^4 Dual Smale
  Mean Value Inequality for ALL complex quartic polynomials (`n = 4`), with strict
  equality characterization:
    Φ_{4,4}(P) = (1/3) * ∑_{j=1}^3 ‖4 P(ζ_j)/ζ_j‖^4 ≥ 1,
  with equality if and only if ζ_1 = ζ_2 = ζ_3 (i.e. `P` is the extremal quartic
  `P(z) = (1 - (1 - c*z)^4) / (4*c)`).

  Proof architecture (zero `Real.sqrt`, zero case splits, pure polynomial algebra):
  1. Cauchy-Schwarz with weights `‖w_j‖^2`:
       (3 * Q) * Φ_{4,4}(w) = (∑ ‖w_j‖^4) * (∑ ‖4 Q_j‖^4) ≥ (∑ ‖w_j‖^2 * ‖4 Q_j‖^2)^2 = L^2,
     where `S = ∑ ‖w_j‖^2` and `Q = ∑ ‖w_j‖^4`.
  2. AM-GM identity without square roots:
       (3 * Q + S^2)^2 = 12 * S^2 * Q + (3 * Q - S^2)^2 ≥ 12 * S^2 * Q.
     Hence `2 * S * L ≥ 3 * Q + S^2` implies `4 * S^2 * L^2 ≥ 12 * S^2 * Q`, i.e. `L^2 ≥ 3 * Q`,
     and therefore `Φ_{4,4}(w) ≥ 1`.
  3. Exact `S_3`-symmetric homogeneous 11-cyclic-square rational SOS identity (`G4_exact_sos`):
       2 * S * (‖A4 w0 w1 w2‖^2 + ‖A4 w1 w2 w0‖^2 + ‖A4 w2 w0 w1‖^2) - 9 * (3 * Q + S^2)
         = G4SosCycle w0 w1 w2 + G4SosCycle w1 w2 w0 + G4SosCycle w2 w0 w1 ≥ 0,
     where `A4 a b c = 6*a - 2*(b + c) + b*c/a = 3 * a * (4 * Q_a)` and the final odd square is
     `(601 / 666) * ‖(b - c) * starRingEnd ℂ a‖^2`, yielding 1-line strict uniqueness `w0 = w1 = w2`.
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Explicit Evaluation and Cyclic SOS Definitions -/

/-- Scaled quartic quotient numerator `A4 a b c = 6*a - 2*(b + c) + b*c/a = 3 * a * (4 * Q_a)`. -/
noncomputable def A4 (a b c : ℂ) : ℂ :=
  6 * a - 2 * (b + c) + b * c / a

lemma four_mul_quotient_zero_eq_A4 (w : Fin 3 → ℂ) (hw0 : w 0 ≠ 0) :
    (4 : ℂ) * dualSmaleQuotient 4 w 0 = A4 (w 0) (w 1) (w 2) / (3 * w 0) := by
  unfold dualSmaleQuotient A4
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw0]
  ring

lemma four_mul_quotient_one_eq_A4 (w : Fin 3 → ℂ) (hw1 : w 1 ≠ 0) :
    (4 : ℂ) * dualSmaleQuotient 4 w 1 = A4 (w 1) (w 2) (w 0) / (3 * w 1) := by
  unfold dualSmaleQuotient A4
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw1]
  ring

lemma four_mul_quotient_two_eq_A4 (w : Fin 3 → ℂ) (hw2 : w 2 ≠ 0) :
    (4 : ℂ) * dualSmaleQuotient 4 w 2 = A4 (w 2) (w 0) (w 1) / (3 * w 2) := by
  unfold dualSmaleQuotient A4
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw2]
  ring

/-- The 10-square nonnegative part of one cyclic block of `G4`, separating out the final
    uniqueness square `(601 / 666) * ‖(b - c) * conj a‖^2`. -/
noncomputable def G4SosCycleRest (a b c : ℂ) : ℝ :=
  let ab := starRingEnd ℂ a
  let bb := starRingEnd ℂ b
  let cb := starRingEnd ℂ c
  let e0 := b * c * ab / a - a * ab
  let e1 := b * c * (bb + cb) / a - 2 * a * ab
  let e2 := (b * bb + c * cb) - 2 * a * ab
  let e3 := a * (bb + cb) - 2 * a * ab
  let e4 := (b + c) * ab - 2 * a * ab
  let e5 := (b * cb + c * bb) - 2 * a * ab
  let o0 := b * c * (bb - cb) / a
  let o1 := b * bb - c * cb
  let o2 := a * (bb - cb)
  let o3 := b * cb - c * bb
  let o4 := (b - c) * ab
  ((194 : ℝ) / (9 : ℝ)) * ‖e0 + ((-15 : ℂ) / (97 : ℂ)) * e1 + ((50 : ℂ) / (97 : ℂ)) * e2 + ((-225 : ℂ) / (194 : ℂ)) * e4 + ((-1 : ℂ) / (97 : ℂ)) * e5‖ ^ 2 +
  ((47 : ℝ) / (97 : ℝ)) * ‖e1 + ((-179 : ℂ) / (141 : ℂ)) * e2 + ((485 : ℂ) / (423 : ℂ)) * e3 + ((20 : ℂ) / (423 : ℂ)) * e4 + ((-10 : ℂ) / (141 : ℂ)) * e5‖ ^ 2 +
  ((1477 : ℝ) / (423 : ℝ)) * ‖e2 + ((-797 : ℂ) / (4431 : ℂ)) * e3 + ((-3068 : ℂ) / (4431 : ℂ)) * e4 + ((-111 : ℂ) / (1477 : ℂ)) * e5‖ ^ 2 +
  ((149552 : ℝ) / (119637 : ℝ)) * ‖e3 + ((-95047 : ℂ) / (149552 : ℂ)) * e4 + ((-933 : ℂ) / (149552 : ℂ)) * e5‖ ^ 2 +
  ((1566641 : ℝ) / (448656 : ℝ)) * ‖e4 + ((-348197 : ℂ) / (1566641 : ℂ)) * e5‖ ^ 2 +
  ((1471633 : ℝ) / (3133282 : ℝ)) * ‖e5‖ ^ 2 +
  (1 : ℝ) * ‖o0 + ((-5 : ℂ) / (3 : ℂ)) * o1 + ((1 : ℂ) / (3 : ℂ)) * o2 + ((4 : ℂ) / (3 : ℂ)) * o4‖ ^ 2 +
  ((26 : ℝ) / (9 : ℝ)) * ‖o1 + ((-5 : ℂ) / (13 : ℂ)) * o2 + ((-19 : ℂ) / (26 : ℂ)) * o4‖ ^ 2 +
  ((31 : ℝ) / (39 : ℝ)) * ‖o2 + ((13 : ℂ) / (31 : ℂ)) * o3 + ((-23 : ℂ) / (31 : ℂ)) * o4‖ ^ 2 +
  ((37 : ℝ) / (31 : ℝ)) * ‖o3 + ((-8 : ℂ) / (111 : ℂ)) * o4‖ ^ 2

/-- One full 11-square cyclic block of the `n = 4, L^4` SOS certificate. -/
noncomputable def G4SosCycle (a b c : ℂ) : ℝ :=
  G4SosCycleRest a b c + ((601 : ℝ) / (666 : ℝ)) * ‖(b - c) * starRingEnd ℂ a‖ ^ 2

lemma G4SosCycleRest_nonneg (a b c : ℂ) : 0 ≤ G4SosCycleRest a b c := by
  unfold G4SosCycleRest
  positivity

lemma G4SosCycle_nonneg (a b c : ℂ) : 0 ≤ G4SosCycle a b c := by
  unfold G4SosCycle
  have h := G4SosCycleRest_nonneg a b c
  positivity

private lemma ofReal_norm_pow_two_eq_n4 (z : ℂ) :
    ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma ofReal_norm_pow_four_eq_n4 (z : ℂ) :
    ((‖z‖ : ℂ) ^ 4) = (z * starRingEnd ℂ z) ^ 2 := by
  calc ((‖z‖ : ℂ) ^ 4) = ((‖z‖ : ℂ) ^ 2) ^ 2 := by ring
    _ = (z * starRingEnd ℂ z) ^ 2 := by rw [ofReal_norm_pow_two_eq_n4]

/-- Algebraic core in 6 formal complex variables `(a, b, c, ab, bb, cb)` representing
    `(w0, w1, w2, conj w0, conj w1, conj w2)`, proved purely by `ring`. -/
private noncomputable def cycleAlg (a b c ab bb cb : ℂ) : ℂ :=
  let e0 := b * c * ab - a ^ 2 * ab
  let e1 := b * c * (bb + cb) - 2 * a ^ 2 * ab
  let e2 := a * ((b * bb + c * cb) - 2 * a * ab)
  let e3 := a * (a * (bb + cb) - 2 * a * ab)
  let e4 := a * ((b + c) * ab - 2 * a * ab)
  let e5 := a * ((b * cb + c * bb) - 2 * a * ab)
  let o0 := b * c * (bb - cb)
  let o1 := a * (b * bb - c * cb)
  let o2 := a * (a * (bb - cb))
  let o3 := a * (b * cb - c * bb)
  let o4 := a * ((b - c) * ab)
  let e0b := bb * cb * a - ab ^ 2 * a
  let e1b := bb * cb * (b + c) - 2 * ab ^ 2 * a
  let e2b := ab * ((bb * b + cb * c) - 2 * ab * a)
  let e3b := ab * (ab * (b + c) - 2 * ab * a)
  let e4b := ab * ((bb + cb) * a - 2 * ab * a)
  let e5b := ab * ((bb * c + cb * b) - 2 * ab * a)
  let o0b := bb * cb * (b - c)
  let o1b := ab * (bb * b - cb * c)
  let o2b := ab * (ab * (b - c))
  let o3b := ab * (bb * c - cb * b)
  let o4b := ab * ((bb - cb) * a)
  ((194 : ℂ) / 9) * (e0 + (-15 / 97) * e1 + (50 / 97) * e2 + (-225 / 194) * e4 + (-1 / 97) * e5) *
                    (e0b + (-15 / 97) * e1b + (50 / 97) * e2b + (-225 / 194) * e4b + (-1 / 97) * e5b) +
  ((47 : ℂ) / 97) * (e1 + (-179 / 141) * e2 + (485 / 423) * e3 + (20 / 423) * e4 + (-10 / 141) * e5) *
                    (e1b + (-179 / 141) * e2b + (485 / 423) * e3b + (20 / 423) * e4b + (-10 / 141) * e5b) +
  ((1477 : ℂ) / 423) * (e2 + (-797 / 4431) * e3 + (-3068 / 4431) * e4 + (-111 / 1477) * e5) *
                       (e2b + (-797 / 4431) * e3b + (-3068 / 4431) * e4b + (-111 / 1477) * e5b) +
  ((149552 : ℂ) / 119637) * (e3 + (-95047 / 149552) * e4 + (-933 / 149552) * e5) *
                            (e3b + (-95047 / 149552) * e4b + (-933 / 149552) * e5b) +
  ((1566641 : ℂ) / 448656) * (e4 + (-348197 / 1566641) * e5) *
                             (e4b + (-348197 / 1566641) * e5b) +
  ((1471633 : ℂ) / 3133282) * e5 * e5b +
  (1 : ℂ) * (o0 + (-5 / 3) * o1 + (1 / 3) * o2 + (4 / 3) * o4) *
            (o0b + (-5 / 3) * o1b + (1 / 3) * o2b + (4 / 3) * o4b) +
  ((26 : ℂ) / 9) * (o1 + (-5 / 13) * o2 + (-19 / 26) * o4) *
                   (o1b + (-5 / 13) * o2b + (-19 / 26) * o4b) +
  ((31 : ℂ) / 39) * (o2 + (13 / 31) * o3 + (-23 / 31) * o4) *
                    (o2b + (13 / 31) * o3b + (-23 / 31) * o4b) +
  ((37 : ℂ) / 31) * (o3 + (-8 / 111) * o4) * (o3b + (-8 / 111) * o4b) +
  ((601 : ℂ) / 666) * o4 * o4b

set_option maxHeartbeats 1600000 in
private lemma G4_poly_identity (w0 w1 w2 wb0 wb1 wb2 : ℂ) :
    let S := w0 * wb0 + w1 * wb1 + w2 * wb2
    let Q := (w0 * wb0) ^ 2 + (w1 * wb1) ^ 2 + (w2 * wb2) ^ 2
    let N0 := 6 * w0 ^ 2 - 2 * w0 * (w1 + w2) + w1 * w2
    let N0b := 6 * wb0 ^ 2 - 2 * wb0 * (wb1 + wb2) + wb1 * wb2
    let N1 := 6 * w1 ^ 2 - 2 * w1 * (w2 + w0) + w2 * w0
    let N1b := 6 * wb1 ^ 2 - 2 * wb1 * (wb2 + wb0) + wb2 * wb0
    let N2 := 6 * w2 ^ 2 - 2 * w2 * (w0 + w1) + w0 * w1
    let N2b := 6 * wb2 ^ 2 - 2 * wb2 * (wb0 + wb1) + wb0 * wb1
    2 * S * (w1 * wb1 * w2 * wb2 * (N0 * N0b) +
             w2 * wb2 * w0 * wb0 * (N1 * N1b) +
             w0 * wb0 * w1 * wb1 * (N2 * N2b)) -
      9 * (3 * Q + S ^ 2) * (w0 * wb0 * w1 * wb1 * w2 * wb2) =
    w1 * wb1 * w2 * wb2 * cycleAlg w0 w1 w2 wb0 wb1 wb2 +
    w2 * wb2 * w0 * wb0 * cycleAlg w1 w2 w0 wb1 wb2 wb0 +
    w0 * wb0 * w1 * wb1 * cycleAlg w2 w0 w1 wb2 wb0 wb1 := by
  dsimp only [cycleAlg]
  ring

private lemma G4SosCycle_cast_eq {a b c : ℂ} (ha : a ≠ 0) :
    ((G4SosCycle a b c : ℝ) : ℂ) = cycleAlg a b c (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) / (a * starRingEnd ℂ a) := by
  have hab : starRingEnd ℂ a ≠ 0 := by
    intro h
    have := congrArg (starRingEnd ℂ) h
    simp at this
    exact ha this
  unfold G4SosCycle G4SosCycleRest cycleAlg
  push_cast
  simp only [ofReal_norm_pow_two_eq_n4, map_div₀, map_sub, map_add, map_mul,
    map_neg, map_one, map_ofNat, starRingEnd_self_apply]
  field_simp [ha, hab]

/-- **Exact Global `S_3`-Symmetric 11-Cyclic-Square Rational SOS Identity for `n = 4, L^4`**:
    For ALL nonzero `w0, w1, w2 : ℂ`, letting `S = ‖w0‖^2 + ‖w1‖^2 + ‖w2‖^2` and
    `Q = ‖w0‖^4 + ‖w1‖^4 + ‖w2‖^4`:
      `2 * S * (‖A4 w0 w1 w2‖^2 + ‖A4 w1 w2 w0‖^2 + ‖A4 w2 w0 w1‖^2) - 9 * (3 * Q + S^2)`
        `= G4SosCycle w0 w1 w2 + G4SosCycle w1 w2 w0 + G4SosCycle w2 w0 w1`. -/
theorem G4_exact_sos {w0 w1 w2 : ℂ} (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    let S : ℝ := ‖w0‖ ^ 2 + ‖w1‖ ^ 2 + ‖w2‖ ^ 2
    let Q : ℝ := ‖w0‖ ^ 4 + ‖w1‖ ^ 4 + ‖w2‖ ^ 4
    2 * S * (‖A4 w0 w1 w2‖ ^ 2 + ‖A4 w1 w2 w0‖ ^ 2 + ‖A4 w2 w0 w1‖ ^ 2) - 9 * (3 * Q + S ^ 2) =
      G4SosCycle w0 w1 w2 + G4SosCycle w1 w2 w0 + G4SosCycle w2 w0 w1 := by
  intro S Q
  have hwb0 : starRingEnd ℂ w0 ≠ 0 := fun h => hw0 (by simpa using congrArg (starRingEnd ℂ) h)
  have hwb1 : starRingEnd ℂ w1 ≠ 0 := fun h => hw1 (by simpa using congrArg (starRingEnd ℂ) h)
  have hwb2 : starRingEnd ℂ w2 ≠ 0 := fun h => hw2 (by simpa using congrArg (starRingEnd ℂ) h)
  apply Complex.ofReal_injective
  push_cast
  rw [G4SosCycle_cast_eq hw0, G4SosCycle_cast_eq hw1, G4SosCycle_cast_eq hw2]
  dsimp only [S, Q]
  push_cast
  rw [ofReal_norm_pow_two_eq_n4 w0, ofReal_norm_pow_two_eq_n4 w1, ofReal_norm_pow_two_eq_n4 w2,
      ofReal_norm_pow_four_eq_n4 w0, ofReal_norm_pow_four_eq_n4 w1, ofReal_norm_pow_four_eq_n4 w2,
      ofReal_norm_pow_two_eq_n4 (A4 w0 w1 w2),
      ofReal_norm_pow_two_eq_n4 (A4 w1 w2 w0),
      ofReal_norm_pow_two_eq_n4 (A4 w2 w0 w1)]
  unfold A4
  simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat]
  have hid := G4_poly_identity w0 w1 w2 (starRingEnd ℂ w0) (starRingEnd ℂ w1) (starRingEnd ℂ w2)
  dsimp only at hid
  field_simp [hw0, hw1, hw2, hwb0, hwb1, hwb2]
  linear_combination hid

/-! ### Part 2: Unconditional Global `L^4` Dual Smale Inequality for `n = 4` -/

/-- **Unconditional Global `L^4` Dual Smale Inequality for `n = 4` (on `w : Fin 3 → ℂ`)**,
    with strict equality iff `w 0 = w 1 ∧ w 1 = w 2`. -/
theorem degree4_L4_global (w : Fin 3 → ℂ) (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiL4 4 w ∧ (phiL4 4 w = 1 ↔ w 0 = w 1 ∧ w 1 = w 2) := by
  have hw0 : w 0 ≠ 0 := hw 0
  have hw1 : w 1 ≠ 0 := hw 1
  have hw2 : w 2 ≠ 0 := hw 2
  set S : ℝ := ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2
  set Q : ℝ := ‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4
  set q0 : ℝ := ‖(4 : ℂ) * dualSmaleQuotient 4 w 0‖ ^ 2
  set q1 : ℝ := ‖(4 : ℂ) * dualSmaleQuotient 4 w 1‖ ^ 2
  set q2 : ℝ := ‖(4 : ℂ) * dualSmaleQuotient 4 w 2‖ ^ 2
  set L : ℝ := ‖w 0‖ ^ 2 * q0 + ‖w 1‖ ^ 2 * q1 + ‖w 2‖ ^ 2 * q2
  have hn0 : 0 < ‖w 0‖ := norm_pos_iff.mpr hw0
  have hn1 : 0 < ‖w 1‖ := norm_pos_iff.mpr hw1
  have hn2 : 0 < ‖w 2‖ := norm_pos_iff.mpr hw2
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  -- Relate ‖A4‖^2 to 9 * ‖w j‖^2 * qj
  have hA0 : ‖A4 (w 0) (w 1) (w 2)‖ ^ 2 = 9 * (‖w 0‖ ^ 2 * q0) := by
    dsimp only [q0]
    rw [four_mul_quotient_zero_eq_A4 w hw0, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 0‖ ≠ 0 := ne_of_gt hn0
    field_simp [hne]; ring
  have hA1 : ‖A4 (w 1) (w 2) (w 0)‖ ^ 2 = 9 * (‖w 1‖ ^ 2 * q1) := by
    dsimp only [q1]
    rw [four_mul_quotient_one_eq_A4 w hw1, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 1‖ ≠ 0 := ne_of_gt hn1
    field_simp [hne]; ring
  have hA2 : ‖A4 (w 2) (w 0) (w 1)‖ ^ 2 = 9 * (‖w 2‖ ^ 2 * q2) := by
    dsimp only [q2]
    rw [four_mul_quotient_two_eq_A4 w hw2, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 2‖ ≠ 0 := ne_of_gt hn2
    field_simp [hne]; ring
  have hsos := G4_exact_sos hw0 hw1 hw2
  dsimp only at hsos
  have hsos_L : 9 * (2 * S * L - (3 * Q + S ^ 2)) =
      G4SosCycle (w 0) (w 1) (w 2) + G4SosCycle (w 1) (w 2) (w 0) + G4SosCycle (w 2) (w 0) (w 1) := by
    have hsumA : ‖A4 (w 0) (w 1) (w 2)‖ ^ 2 + ‖A4 (w 1) (w 2) (w 0)‖ ^ 2 + ‖A4 (w 2) (w 0) (w 1)‖ ^ 2 =
        9 * L := by
      dsimp only [L]; rw [hA0, hA1, hA2]; ring
    rw [← hsos, hsumA]
    dsimp only [S, Q]
    ring
  have hc0 : 0 ≤ G4SosCycle (w 0) (w 1) (w 2) := G4SosCycle_nonneg _ _ _
  have hc1 : 0 ≤ G4SosCycle (w 1) (w 2) (w 0) := G4SosCycle_nonneg _ _ _
  have hc2 : 0 ≤ G4SosCycle (w 2) (w 0) (w 1) := G4SosCycle_nonneg _ _ _
  have h2SL : 3 * Q + S ^ 2 ≤ 2 * S * L := by linarith
  -- AM-GM without square roots: (2 S L)^2 ≥ (3 Q + S^2)^2 = 12 S^2 Q + (3 Q - S^2)^2 ≥ 12 S^2 Q
  have h3QS_nn : 0 ≤ 3 * Q + S ^ 2 := by positivity
  have h4S2L2 : 4 * S ^ 2 * (3 * Q) ≤ 4 * S ^ 2 * L ^ 2 := by
    have hsq : (3 * Q + S ^ 2) ^ 2 ≤ (2 * S * L) ^ 2 := by
      have hdiff : (2 * S * L) ^ 2 - (3 * Q + S ^ 2) ^ 2 =
          (2 * S * L - (3 * Q + S ^ 2)) * (2 * S * L + (3 * Q + S ^ 2)) := by ring
      have hprod : 0 ≤ (2 * S * L - (3 * Q + S ^ 2)) * (2 * S * L + (3 * Q + S ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hamgm : (3 * Q + S ^ 2) ^ 2 - 12 * S ^ 2 * Q = (3 * Q - S ^ 2) ^ 2 := by ring
    have hsq_nn : 0 ≤ (3 * Q - S ^ 2) ^ 2 := sq_nonneg _
    have h4 : (2 * S * L) ^ 2 = 4 * S ^ 2 * L ^ 2 := by ring
    have h12 : 4 * S ^ 2 * (3 * Q) = 12 * S ^ 2 * Q := by ring
    linarith
  have hL2_ge : 3 * Q ≤ L ^ 2 :=
    le_of_mul_le_mul_left h4S2L2 (by positivity : 0 < 4 * S ^ 2)
  -- Cauchy-Schwarz: 3 * Q * phiL4 4 w = Q * (q0^2 + q1^2 + q2^2) ≥ L^2
  have hphi_eq : 3 * phiL4 4 w = q0 ^ 2 + q1 ^ 2 + q2 ^ 2 := by
    unfold phiL4
    rw [Fin.sum_univ_three]
    dsimp only [q0, q1, q2]
    have h4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
    rw [h4]
    norm_num
    ring
  have hCS : L ^ 2 ≤ Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) := by
    have hid_cs : Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) - L ^ 2 =
        (‖w 0‖ ^ 2 * q1 - ‖w 1‖ ^ 2 * q0) ^ 2 +
        (‖w 0‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q0) ^ 2 +
        (‖w 1‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q1) ^ 2 := by
      dsimp only [Q, L]; ring
    have hnn : 0 ≤ (‖w 0‖ ^ 2 * q1 - ‖w 1‖ ^ 2 * q0) ^ 2 +
        (‖w 0‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q0) ^ 2 +
        (‖w 1‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q1) ^ 2 := by positivity
    linarith
  have h3Q_phi : (3 * Q) * 1 ≤ (3 * Q) * phiL4 4 w := by
    calc (3 * Q) * 1 = 3 * Q := mul_one _
      _ ≤ L ^ 2 := hL2_ge
      _ ≤ Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) := hCS
      _ = Q * (3 * phiL4 4 w) := by rw [hphi_eq]
      _ = (3 * Q) * phiL4 4 w := by ring
  have hge1 : 1 ≤ phiL4 4 w :=
    le_of_mul_le_mul_left h3Q_phi (by positivity : 0 < 3 * Q)
  refine ⟨hge1, ?_⟩
  constructor
  · intro heq
    have hL2_eq : L ^ 2 = 3 * Q := by
      have hle : L ^ 2 ≤ 3 * Q := by
        calc L ^ 2 ≤ Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) := hCS
          _ = Q * (3 * phiL4 4 w) := by rw [hphi_eq]
          _ = 3 * Q := by rw [heq]; ring
      linarith
    have h2SL_eq : 2 * S * L = 3 * Q + S ^ 2 := by
      have hsq_eq : (2 * S * L) ^ 2 = 12 * S ^ 2 * Q := by
        calc (2 * S * L) ^ 2 = 4 * S ^ 2 * L ^ 2 := by ring
          _ = 4 * S ^ 2 * (3 * Q) := by rw [hL2_eq]
          _ = 12 * S ^ 2 * Q := by ring
      have hdiff : (2 * S * L) ^ 2 - (3 * Q + S ^ 2) ^ 2 =
          (2 * S * L - (3 * Q + S ^ 2)) * (2 * S * L + (3 * Q + S ^ 2)) := by ring
      have hprod_nn : 0 ≤ (2 * S * L - (3 * Q + S ^ 2)) * (2 * S * L + (3 * Q + S ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      have hamgm : (3 * Q + S ^ 2) ^ 2 - 12 * S ^ 2 * Q = (3 * Q - S ^ 2) ^ 2 := by ring
      have hsq_nn : 0 ≤ (3 * Q - S ^ 2) ^ 2 := sq_nonneg _
      have hprod0 : (2 * S * L - (3 * Q + S ^ 2)) * (2 * S * L + (3 * Q + S ^ 2)) = 0 := by linarith
      have h3QS_pos : 0 < 3 * Q + S ^ 2 := by positivity
      have hpos_sum : 2 * S * L + (3 * Q + S ^ 2) ≠ 0 := ne_of_gt (by linarith)
      have hsub0 : 2 * S * L - (3 * Q + S ^ 2) = 0 := (mul_eq_zero.mp hprod0).resolve_right hpos_sum
      linarith
    have hsum0 : G4SosCycle (w 0) (w 1) (w 2) + G4SosCycle (w 1) (w 2) (w 0) +
        G4SosCycle (w 2) (w 0) (w 1) = 0 := by linarith
    have hc0_eq : G4SosCycle (w 0) (w 1) (w 2) = 0 := by linarith
    have hc1_eq : G4SosCycle (w 1) (w 2) (w 0) = 0 := by linarith
    have hr0 := G4SosCycleRest_nonneg (w 0) (w 1) (w 2)
    have hr1 := G4SosCycleRest_nonneg (w 1) (w 2) (w 0)
    unfold G4SosCycle at hc0_eq hc1_eq
    have hn12 : ‖(w 1 - w 2) * starRingEnd ℂ (w 0)‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ‖(w 1 - w 2) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      linarith
    have hn20 : ‖(w 2 - w 0) * starRingEnd ℂ (w 1)‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ‖(w 2 - w 0) * starRingEnd ℂ (w 1)‖ ^ 2 := sq_nonneg _
      linarith
    have hmul12 : (w 1 - w 2) * starRingEnd ℂ (w 0) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn12)
    have hmul20 : (w 2 - w 0) * starRingEnd ℂ (w 1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn20)
    have hwb0 : starRingEnd ℂ (w 0) ≠ 0 := fun h => hw0 (by simpa using congrArg (starRingEnd ℂ) h)
    have hwb1 : starRingEnd ℂ (w 1) ≠ 0 := fun h => hw1 (by simpa using congrArg (starRingEnd ℂ) h)
    have h12 : w 1 = w 2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul12).resolve_right hwb0)
    have h20 : w 2 = w 0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul20).resolve_right hwb1)
    exact ⟨(h12.trans h20).symm, h12⟩
  · rintro ⟨h01, h12⟩
    have h02 : w 0 = w 2 := h01.trans h12
    have hA_eq : A4 (w 0) (w 1) (w 2) = 3 * w 0 := by
      unfold A4; rw [← h01, ← h02]; field_simp [hw0]; ring
    have hq0_val : q0 = 1 := by
      dsimp only [q0]
      rw [four_mul_quotient_zero_eq_A4 w hw0, hA_eq, div_self (mul_ne_zero (by norm_num) hw0)]
      norm_num
    have hA1_eq : A4 (w 1) (w 2) (w 0) = 3 * w 1 := by
      unfold A4; rw [← h12, h01]; field_simp [hw1]; ring
    have hq1_val : q1 = 1 := by
      dsimp only [q1]
      rw [four_mul_quotient_one_eq_A4 w hw1, hA1_eq, div_self (mul_ne_zero (by norm_num) hw1)]
      norm_num
    have hA2_eq : A4 (w 2) (w 0) (w 1) = 3 * w 2 := by
      unfold A4; rw [h02, h12]; field_simp [hw2]; ring
    have hq2_val : q2 = 1 := by
      dsimp only [q2]
      rw [four_mul_quotient_two_eq_A4 w hw2, hA2_eq, div_self (mul_ne_zero (by norm_num) hw2)]
      norm_num
    rw [hq0_val, hq1_val, hq2_val] at hphi_eq
    linarith

/-! ### Part 3: Literal `P : ℂ[X]` Lifted Theorem for All Complex Quartics -/

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global `L^4` Dual Smale for ALL Complex Quartics)**:
    For EVERY normalized quartic polynomial `P : ℂ[X]` (`P.natDegree = 4`, `P(0) = 0`, `P'(0) = 1`):
      1. `1 ≤ polyPhiLp 4 4 P`, and
      2. equality `polyPhiLp 4 4 P = 1` holds if and only if `P` is an extremal quartic
         `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z)^4) / (4 * c)`. -/
theorem degree4_L4_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 4)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 4 4 P ∧
      (polyPhiLp 4 4 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 4) / (4 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 4) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiLp_eq_phiLp (n := 4) 4 P w hw hP hroots, phiLp_four_eq_phiL4]
  have hmain := degree4_L4_global w hw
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
      rw [← hP]
      apply Polynomial.funext
      intro z
      rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 4) (by omega) c hc z).symm
    have hderiv : derivative (polyFromInvCrits 4 w) = derivative (polyFromInvCrits 4 (fun _ => c)) :=
      congrArg derivative hPeq
    have hroot : ∀ j : Fin 3, w j = c := by
      intro j
      have hr : (derivative (polyFromInvCrits 4 (fun _ => c))).eval (w j)⁻¹ = 0 := by
        rw [← hderiv]
        exact is_critical_point_inv (n := 4) (by omega) w j (hw j)
      have hev : (derivative (polyFromInvCrits 4 (fun _ => c))).eval (w j)⁻¹ = (1 - c * (w j)⁻¹) ^ 3 := by
        rw [derivative_polyFromInvCrits]
        have h1 : (∑ m ∈ Finset.range 4, C ((-1 : ℂ) ^ m * elemSym 3 (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
            ∑ m ∈ Finset.range 4, (-1 : ℂ) ^ m * elemSym 3 (fun _ => c) m * ((w j)⁻¹) ^ m := by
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
    exact ⟨by rw [hroot 0, hroot 1], by rw [hroot 1, hroot 2]⟩

end DualSmaleLp
