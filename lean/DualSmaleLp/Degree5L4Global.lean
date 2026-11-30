/-
  DualSmaleLp/Degree5L4Global.lean

  Unconditional pure algebraic Sum-of-Squares proof of the global L^4 Dual Smale
  Mean Value Inequality for ALL complex quintic polynomials (`n = 5`), with strict
  equality characterization:
    Φ_{5,4}(P) = (1/4) * ∑_{j=1}^4 ‖5 P(ζ_j)/ζ_j‖^4 ≥ 1,
  with equality if and only if ζ_1 = ζ_2 = ζ_3 = ζ_4 (i.e. `P` is the extremal quintic
  `P(z) = (1 - (1 - c*z)^5) / (5*c)`).

  Proof architecture (zero `Real.sqrt`, zero case splits, pure polynomial algebra):
  1. Cauchy-Schwarz with weights `‖w_j‖^2`:
       (4 * Q) * Φ_{5,4}(w) = (∑ ‖w_j‖^4) * (∑ ‖5 Q_j‖^4) ≥ (∑ ‖w_j‖^2 * ‖5 Q_j‖^2)^2 = L^2,
     where `S = ∑ ‖w_j‖^2` and `Q = ∑ ‖w_j‖^4`.
  2. AM-GM identity without square roots:
       (4 * Q + S^2)^2 = 16 * S^2 * Q + (4 * Q - S^2)^2 ≥ 16 * S^2 * Q.
     Hence `2 * S * L ≥ 4 * Q + S^2` implies `4 * S^2 * L^2 ≥ 16 * S^2 * Q`, i.e. `L^2 ≥ 4 * Q`,
     and therefore `Φ_{5,4}(w) ≥ 1`.
  3. Exact `S_4`-symmetric rational SOS identity (`G5_exact_sos`) decomposed into 4 identical
     `S_3`-symmetric blocks (8 trivial + 1 sign + 8 cyclic-3 standard squares per block):
       2 * S * ∑_{cyc} ‖A5 w0 w1 w2 w3‖^2 - 144 * (4 * Q + S^2)
         = ∑_{cyc} G5SosBlock w0 w1 w2 w3 ≥ 0,
     where `A5 a b c d = 30*a - 10*(b+c+d) + 5*(b*c+b*d+c*d)/a - 3*(b*c*d)/a^2 = 12*a*(5*Q_a)`
     and the final standard square is
       `(1408222163665289 / 231549965636805) * (‖(b - c) * starRingEnd ℂ a‖^2 + ‖(c - d) * starRingEnd ℂ a‖^2 + ‖(d - b) * starRingEnd ℂ a‖^2)`,
     yielding immediate strict uniqueness `w 0 = w 1 = w 2 = w 3`.
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Explicit Evaluation and `S_3`-Symmetric Block SOS Definitions -/

/-- Scaled quintic quotient numerator `A5 a b c d = 12 * a * (5 * Q_a)`. -/
noncomputable def A5 (a b c d : ℂ) : ℂ :=
  30 * a - 10 * (b + c + d) + 5 * (b * c + b * d + c * d) / a - 3 * (b * c * d) / a ^ 2

lemma five_mul_quotient_zero_eq_A5 (w : Fin 4 → ℂ) (hw0 : w 0 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 0 = A5 (w 0) (w 1) (w 2) (w 3) / (12 * w 0) := by
  unfold dualSmaleQuotient A5
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw0]
  ring

lemma five_mul_quotient_one_eq_A5 (w : Fin 4 → ℂ) (hw1 : w 1 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 1 = A5 (w 1) (w 2) (w 3) (w 0) / (12 * w 1) := by
  unfold dualSmaleQuotient A5
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw1]
  ring

lemma five_mul_quotient_two_eq_A5 (w : Fin 4 → ℂ) (hw2 : w 2 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 2 = A5 (w 2) (w 3) (w 0) (w 1) / (12 * w 2) := by
  unfold dualSmaleQuotient A5
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw2]
  ring

lemma five_mul_quotient_three_eq_A5 (w : Fin 4 → ℂ) (hw3 : w 3 ≠ 0) :
    (5 : ℂ) * dualSmaleQuotient 5 w 3 = A5 (w 3) (w 0) (w 1) (w 2) / (12 * w 3) := by
  unfold dualSmaleQuotient A5
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw3]
  ring

/-- Trivial-irrep (8-square) SOS part of one `S_3`-symmetric block. -/
noncomputable def G5SosTriv (a b c d : ℂ) : ℝ :=
  let ab := starRingEnd ℂ a
  let bb := starRingEnd ℂ b
  let cb := starRingEnd ℂ c
  let db := starRingEnd ℂ d
  let e0 := b * c * d * ab / a ^ 2 - a * ab
  let e1 := 3 * (b * c * d * (bb + cb + db) / a ^ 2 - 3 * a * ab) -
            5 * ((b * c * (bb + cb) + b * d * (bb + db) + c * d * (cb + db)) / a - 6 * a * ab)
  let e2 := (b * c + b * d + c * d) * ab / a - 3 * a * ab
  let e3 := (b * c * db + b * d * cb + c * d * bb) / a - 3 * a * ab
  let e4 := (b + c + d) * ab - 3 * a * ab
  let e5 := a * (bb + cb + db) - 3 * a * ab
  let e6 := (b * bb + c * cb + d * db) - 3 * a * ab
  let e7 := (b * (cb + db) + c * (bb + db) + d * (bb + cb)) - 6 * a * ab
  ((41478 : ℝ) / (175 : ℝ)) * ‖e0 + ((-567 : ℂ) / (13826 : ℂ)) * e1 + ((-22675 : ℂ) / (20739 : ℂ)) * e2 + ((315 : ℂ) / (6913 : ℂ)) * e3 + ((237193 : ℂ) / (165912 : ℂ)) * e4 + ((-341005 : ℂ) / (497736 : ℂ)) * e6 + ((-8365 : ℂ) / (497736 : ℂ)) * e7‖ ^ 2 +
  ((277957 : ℝ) / (1036950 : ℝ)) * ‖e1 + ((-13831096 : ℂ) / (1945699 : ℂ)) * e2 + ((362488 : ℂ) / (277957 : ℂ)) * e3 + ((18648579 : ℂ) / (1111828 : ℂ)) * e4 + ((-6671045 : ℂ) / (1667742 : ℂ)) * e5 + ((3901875 : ℂ) / (1111828 : ℂ)) * e6 + ((151995 : ℂ) / (1111828 : ℂ)) * e7‖ ^ 2 +
  ((27976173994 : ℝ) / (1021491975 : ℝ)) * ‖e2 + ((-1893267782 : ℂ) / (13988086997 : ℂ)) * e3 + ((-116130292397 : ℂ) / (55952347988 : ℂ)) * e4 + ((-8001260575 : ℂ) / (41964260991 : ℂ)) * e5 + ((7256915015 : ℂ) / (167857043964 : ℂ)) * e6 + ((25399598945 : ℂ) / (167857043964 : ℂ)) * e7‖ ^ 2 +
  ((234320253414 : ℝ) / (69940434985 : ℝ)) * ‖e3 + ((-86023319438933 : ℂ) / (98414506433880 : ℂ)) * e4 + ((8189652598201 : ℂ) / (8435529122904 : ℂ)) * e5 + ((-4701652822913 : ℂ) / (8435529122904 : ℂ)) * e6 + ((-768881513849 : ℂ) / (8435529122904 : ℂ)) * e7‖ ^ 2 +
  ((5791461592627015243 : ℝ) / (206670463511148000 : ℝ)) * ‖e4 + ((1853286429988989065 : ℂ) / (17374384777881045729 : ℂ)) * e5 + ((989020805560879805 : ℂ) / (17374384777881045729 : ℂ)) * e6 + ((-2554306875520573915 : ℂ) / (17374384777881045729 : ℂ)) * e7‖ ^ 2 +
  ((75299628668818321641287 : ℝ) / (6254778520037176462440 : ℝ)) * ‖e5 + ((-468029256099159380178 : ℂ) / (2035125099157251936251 : ℂ)) * e6 + ((-29568424841934817533078 : ℂ) / (75299628668818321641287 : ℂ)) * e7‖ ^ 2 +
  ((643662251422909595291794 : ℝ) / (91580629462076337131295 : ℝ)) * ‖e6 + ((6426337672437174853370 : ℂ) / (321831125711454797645897 : ℂ)) * e7‖ ^ 2 +
  ((262963219710472999552258149 : ℝ) / (119077516513238275128981890 : ℝ)) * ‖e7‖ ^ 2

/-- Sign-irrep (1-square) SOS part of one `S_3`-symmetric block. -/
noncomputable def G5SosSgn (_a b c d : ℂ) : ℝ :=
  let bb := starRingEnd ℂ b
  let cb := starRingEnd ℂ c
  let db := starRingEnd ℂ d
  (2 : ℝ) * ‖b * (cb - db) + c * (db - bb) + d * (bb - cb)‖ ^ 2

/-- First 7 standard-irrep squares for one cyclic difference `(b, c)` in block `a`,
    separating out the 8th uniqueness square `‖(b - c) * conj a‖^2`. -/
noncomputable def G5SosStdOneRest (a b c d : ℂ) : ℝ :=
  let ab := starRingEnd ℂ a
  let bb := starRingEnd ℂ b
  let cb := starRingEnd ℂ c
  let db := starRingEnd ℂ d
  let u0 := (3 * (b * c * d / a ^ 2) - 5 * ((b * c + b * d) / a)) * bb -
            (3 * (b * c * d / a ^ 2) - 5 * ((c * d + c * b) / a)) * cb
  let u1 := (c * d * ab / a) - (d * b * ab / a)
  let u2 := (c * d * bb / a) - (d * b * cb / a)
  let u3 := a * bb - a * cb
  let u4 := b * bb - c * cb
  let u5 := b * (cb + db) - c * (db + bb)
  let u6 := (c + d) * bb - (d + b) * cb
  let u7 := (b - c) * ab
  ((2 : ℝ) / (3 : ℝ)) * ‖u0 + ((-1963 : ℂ) / (175 : ℂ)) * u1 + ((-7 : ℂ) / (50 : ℂ)) * u2 + ((-18 : ℂ) / (5 : ℂ)) * u3 + ((93 : ℂ) / (10 : ℂ)) * u4 + ((9 : ℂ) / (10 : ℂ)) * u5 + ((21 : ℂ) / (10 : ℂ)) * u6 + ((-153 : ℂ) / (10 : ℂ)) * u7‖ ^ 2 +
  ((4769887 : ℝ) / (91875 : ℝ)) * ‖u1 + ((-426937 : ℂ) / (4769887 : ℂ)) * u2 + ((-2252880 : ℂ) / (4769887 : ℂ)) * u3 + ((-2669310 : ℂ) / (4769887 : ℂ)) * u4 + ((489720 : ℂ) / (4769887 : ℂ)) * u5 + ((1718430 : ℂ) / (4769887 : ℂ)) * u6 + ((6723885 : ℂ) / (4769887 : ℂ)) * u7‖ ^ 2 +
  ((208491833 : ℝ) / (47698870 : ℝ)) * ‖u2 + ((117777698 : ℂ) / (208491833 : ℂ)) * u3 + ((-139877081 : ℂ) / (208491833 : ℂ)) * u4 + ((-5372209 : ℂ) / (18953803 : ℂ)) * u5 + ((-130211527 : ℂ) / (208491833 : ℂ)) * u6 + ((168022275 : ℂ) / (208491833 : ℂ)) * u7‖ ^ 2 +
  ((13117773277 : ℝ) / (1042459165 : ℝ)) * ‖u3 + ((-3696423520 : ℂ) / (13117773277 : ℂ)) * u4 + ((-2108452698 : ℂ) / (13117773277 : ℂ)) * u5 + ((-1188961346 : ℂ) / (1873967611 : ℂ)) * u6 + ((-1817639199 : ℂ) / (13117773277 : ℂ)) * u7‖ ^ 2 +
  ((282979910911 : ℝ) / (65588866385 : ℝ)) * ‖u4 + ((26353762950 : ℂ) / (282979910911 : ℂ)) * u5 + ((50233968337 : ℂ) / (282979910911 : ℂ)) * u6 + ((-243491333789 : ℂ) / (282979910911 : ℂ)) * u7‖ ^ 2 +
  ((3111477222043 : ℝ) / (1414899554555 : ℝ)) * ‖u5 + ((412241522153 : ℂ) / (3111477222043 : ℂ)) * u6 + ((-98971768241 : ℂ) / (3111477222043 : ℂ)) * u7‖ ^ 2 +
  ((46309993127361 : ℝ) / (15557386110215 : ℝ)) * ‖u6 + ((3358287973112 : ℂ) / (46309993127361 : ℂ)) * u7‖ ^ 2

/-- Nonnegative remainder of one block excluding the final uniqueness squares. -/
noncomputable def G5SosBlockRest (a b c d : ℂ) : ℝ :=
  G5SosTriv a b c d + G5SosSgn a b c d +
  G5SosStdOneRest a b c d + G5SosStdOneRest a c d b + G5SosStdOneRest a d b c

/-- One complete `S_3`-symmetric 17-family SOS block for `n = 5, L^4`. -/
noncomputable def G5SosBlock (a b c d : ℂ) : ℝ :=
  G5SosBlockRest a b c d +
  ((1408222163665289 : ℝ) / (231549965636805 : ℝ)) * (‖(b - c) * starRingEnd ℂ a‖ ^ 2 +
                           ‖(c - d) * starRingEnd ℂ a‖ ^ 2 +
                           ‖(d - b) * starRingEnd ℂ a‖ ^ 2)

lemma G5SosTriv_nonneg (a b c d : ℂ) : 0 ≤ G5SosTriv a b c d := by
  unfold G5SosTriv; positivity

lemma G5SosSgn_nonneg (a b c d : ℂ) : 0 ≤ G5SosSgn a b c d := by
  unfold G5SosSgn; positivity

lemma G5SosStdOneRest_nonneg (a b c d : ℂ) : 0 ≤ G5SosStdOneRest a b c d := by
  unfold G5SosStdOneRest; positivity

lemma G5SosBlockRest_nonneg (a b c d : ℂ) : 0 ≤ G5SosBlockRest a b c d := by
  unfold G5SosBlockRest
  have h1 := G5SosTriv_nonneg a b c d
  have h2 := G5SosSgn_nonneg a b c d
  have h3 := G5SosStdOneRest_nonneg a b c d
  have h4 := G5SosStdOneRest_nonneg a c d b
  have h5 := G5SosStdOneRest_nonneg a d b c
  positivity

lemma G5SosBlock_nonneg (a b c d : ℂ) : 0 ≤ G5SosBlock a b c d := by
  unfold G5SosBlock
  have h := G5SosBlockRest_nonneg a b c d
  positivity

/-! ### Part 2: Exact Algebraic Identities (LDL^T + Single-Block Separation) -/

private lemma ofReal_norm_pow_two_eq_n5 (z : ℂ) :
    ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma ofReal_norm_pow_four_eq_n5 (z : ℂ) :
    ((‖z‖ : ℂ) ^ 4) = (z * starRingEnd ℂ z) ^ 2 := by
  calc ((‖z‖ : ℂ) ^ 4) = ((‖z‖ : ℂ) ^ 2) ^ 2 := by ring
    _ = (z * starRingEnd ℂ z) ^ 2 := by rw [ofReal_norm_pow_two_eq_n5]

private noncomputable def trivLdltForm (e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 : ℂ) : ℂ :=
  ((41478 : ℂ) / (175 : ℂ)) * ((e0 + ((-567 : ℂ) / (13826 : ℂ)) * e1 + ((-22675 : ℂ) / (20739 : ℂ)) * e2 + ((315 : ℂ) / (6913 : ℂ)) * e3 + ((237193 : ℂ) / (165912 : ℂ)) * e4 + ((-341005 : ℂ) / (497736 : ℂ)) * e6 + ((-8365 : ℂ) / (497736 : ℂ)) * e7) * (eb0 + ((-567 : ℂ) / (13826 : ℂ)) * eb1 + ((-22675 : ℂ) / (20739 : ℂ)) * eb2 + ((315 : ℂ) / (6913 : ℂ)) * eb3 + ((237193 : ℂ) / (165912 : ℂ)) * eb4 + ((-341005 : ℂ) / (497736 : ℂ)) * eb6 + ((-8365 : ℂ) / (497736 : ℂ)) * eb7)) +
  ((277957 : ℂ) / (1036950 : ℂ)) * ((e1 + ((-13831096 : ℂ) / (1945699 : ℂ)) * e2 + ((362488 : ℂ) / (277957 : ℂ)) * e3 + ((18648579 : ℂ) / (1111828 : ℂ)) * e4 + ((-6671045 : ℂ) / (1667742 : ℂ)) * e5 + ((3901875 : ℂ) / (1111828 : ℂ)) * e6 + ((151995 : ℂ) / (1111828 : ℂ)) * e7) * (eb1 + ((-13831096 : ℂ) / (1945699 : ℂ)) * eb2 + ((362488 : ℂ) / (277957 : ℂ)) * eb3 + ((18648579 : ℂ) / (1111828 : ℂ)) * eb4 + ((-6671045 : ℂ) / (1667742 : ℂ)) * eb5 + ((3901875 : ℂ) / (1111828 : ℂ)) * eb6 + ((151995 : ℂ) / (1111828 : ℂ)) * eb7)) +
  ((27976173994 : ℂ) / (1021491975 : ℂ)) * ((e2 + ((-1893267782 : ℂ) / (13988086997 : ℂ)) * e3 + ((-116130292397 : ℂ) / (55952347988 : ℂ)) * e4 + ((-8001260575 : ℂ) / (41964260991 : ℂ)) * e5 + ((7256915015 : ℂ) / (167857043964 : ℂ)) * e6 + ((25399598945 : ℂ) / (167857043964 : ℂ)) * e7) * (eb2 + ((-1893267782 : ℂ) / (13988086997 : ℂ)) * eb3 + ((-116130292397 : ℂ) / (55952347988 : ℂ)) * eb4 + ((-8001260575 : ℂ) / (41964260991 : ℂ)) * eb5 + ((7256915015 : ℂ) / (167857043964 : ℂ)) * eb6 + ((25399598945 : ℂ) / (167857043964 : ℂ)) * eb7)) +
  ((234320253414 : ℂ) / (69940434985 : ℂ)) * ((e3 + ((-86023319438933 : ℂ) / (98414506433880 : ℂ)) * e4 + ((8189652598201 : ℂ) / (8435529122904 : ℂ)) * e5 + ((-4701652822913 : ℂ) / (8435529122904 : ℂ)) * e6 + ((-768881513849 : ℂ) / (8435529122904 : ℂ)) * e7) * (eb3 + ((-86023319438933 : ℂ) / (98414506433880 : ℂ)) * eb4 + ((8189652598201 : ℂ) / (8435529122904 : ℂ)) * eb5 + ((-4701652822913 : ℂ) / (8435529122904 : ℂ)) * eb6 + ((-768881513849 : ℂ) / (8435529122904 : ℂ)) * eb7)) +
  ((5791461592627015243 : ℂ) / (206670463511148000 : ℂ)) * ((e4 + ((1853286429988989065 : ℂ) / (17374384777881045729 : ℂ)) * e5 + ((989020805560879805 : ℂ) / (17374384777881045729 : ℂ)) * e6 + ((-2554306875520573915 : ℂ) / (17374384777881045729 : ℂ)) * e7) * (eb4 + ((1853286429988989065 : ℂ) / (17374384777881045729 : ℂ)) * eb5 + ((989020805560879805 : ℂ) / (17374384777881045729 : ℂ)) * eb6 + ((-2554306875520573915 : ℂ) / (17374384777881045729 : ℂ)) * eb7)) +
  ((75299628668818321641287 : ℂ) / (6254778520037176462440 : ℂ)) * ((e5 + ((-468029256099159380178 : ℂ) / (2035125099157251936251 : ℂ)) * e6 + ((-29568424841934817533078 : ℂ) / (75299628668818321641287 : ℂ)) * e7) * (eb5 + ((-468029256099159380178 : ℂ) / (2035125099157251936251 : ℂ)) * eb6 + ((-29568424841934817533078 : ℂ) / (75299628668818321641287 : ℂ)) * eb7)) +
  ((643662251422909595291794 : ℂ) / (91580629462076337131295 : ℂ)) * ((e6 + ((6426337672437174853370 : ℂ) / (321831125711454797645897 : ℂ)) * e7) * (eb6 + ((6426337672437174853370 : ℂ) / (321831125711454797645897 : ℂ)) * eb7)) +
  ((262963219710472999552258149 : ℂ) / (119077516513238275128981890 : ℂ)) * ((e7) * (eb7))

private noncomputable def trivGramForm (e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 : ℂ) : ℂ :=
  ((41478 : ℂ) / (175 : ℂ)) * (e0 * eb0) +
  ((-243 : ℂ) / (25 : ℂ)) * (e0 * eb1 + e1 * eb0) +
  ((-1814 : ℂ) / (7 : ℂ)) * (e0 * eb2 + e2 * eb0) +
  ((54 : ℂ) / (5 : ℂ)) * (e0 * eb3 + e3 * eb0) +
  ((237193 : ℂ) / (700 : ℂ)) * (e0 * eb4 + e4 * eb0) +
  ((-9743 : ℂ) / (60 : ℂ)) * (e0 * eb6 + e6 * eb0) +
  ((-239 : ℂ) / (60 : ℂ)) * (e0 * eb7 + e7 * eb0) +
  ((2 : ℂ) / (3 : ℂ)) * (e1 * eb1) +
  ((4579 : ℂ) / (525 : ℂ)) * (e1 * eb2 + e2 * eb1) +
  ((-7 : ℂ) / (75 : ℂ)) * (e1 * eb3 + e3 * eb1) +
  ((-47 : ℂ) / (5 : ℂ)) * (e1 * eb4 + e4 * eb1) +
  ((-193 : ℂ) / (180 : ℂ)) * (e1 * eb5 + e5 * eb1) +
  ((38 : ℂ) / (5 : ℂ)) * (e1 * eb6 + e6 * eb1) +
  ((1 : ℂ) / (5 : ℂ)) * (e1 * eb7 + e7 * eb1) +
  ((4864 : ℂ) / (15 : ℂ)) * (e2 * eb2) +
  (-18 : ℂ) * (e2 * eb3 + e3 * eb2) +
  ((-964493 : ℂ) / (2100 : ℂ)) * (e2 * eb4 + e4 * eb2) +
  ((12 : ℂ) / (5 : ℂ)) * (e2 * eb5 + e5 * eb2) +
  ((30967 : ℂ) / (180 : ℂ)) * (e2 * eb6 + e6 * eb2) +
  ((1483 : ℂ) / (180 : ℂ)) * (e2 * eb7 + e7 * eb2) +
  ((24 : ℂ) / (5 : ℂ)) * (e3 * eb3) +
  ((4562 : ℂ) / (175 : ℂ)) * (e3 * eb4 + e4 * eb3) +
  ((461 : ℂ) / (180 : ℂ)) * (e3 * eb5 + e5 * eb3) +
  ((-41 : ℂ) / (5 : ℂ)) * (e3 * eb6 + e6 * eb3) +
  (-1 : ℂ) * (e3 * eb7 + e7 * eb3) +
  ((3542 : ℂ) / (5 : ℂ)) * (e4 * eb4) +
  (-7 : ℂ) * (e4 * eb5 + e5 * eb4) +
  ((-1078 : ℂ) / (5 : ℂ)) * (e4 * eb6 + e6 * eb4) +
  ((-6137 : ℂ) / (350 : ℂ)) * (e4 * eb7 + e7 * eb4) +
  ((104 : ℂ) / (5 : ℂ)) * (e5 * eb5) +
  ((-42 : ℂ) / (5 : ℂ)) * (e5 * eb6 + e6 * eb5) +
  ((-32 : ℂ) / (5 : ℂ)) * (e5 * eb7 + e7 * eb5) +
  ((617 : ℂ) / (5 : ℂ)) * (e6 * eb6) +
  ((21 : ℂ) / (5 : ℂ)) * (e6 * eb7 + e7 * eb6) +
  ((27 : ℂ) / (5 : ℂ)) * (e7 * eb7)

set_option maxHeartbeats 800000 in
private lemma triv_ldlt_eq_gram (e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 : ℂ) :
    trivLdltForm e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 =
    trivGramForm e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 := by
  unfold trivLdltForm trivGramForm
  ring

private noncomputable def stdLdltForm (u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 : ℂ) : ℂ :=
  ((2 : ℂ) / (3 : ℂ)) * ((u0 + ((-1963 : ℂ) / (175 : ℂ)) * u1 + ((-7 : ℂ) / (50 : ℂ)) * u2 + ((-18 : ℂ) / (5 : ℂ)) * u3 + ((93 : ℂ) / (10 : ℂ)) * u4 + ((9 : ℂ) / (10 : ℂ)) * u5 + ((21 : ℂ) / (10 : ℂ)) * u6 + ((-153 : ℂ) / (10 : ℂ)) * u7) * (ub0 + ((-1963 : ℂ) / (175 : ℂ)) * ub1 + ((-7 : ℂ) / (50 : ℂ)) * ub2 + ((-18 : ℂ) / (5 : ℂ)) * ub3 + ((93 : ℂ) / (10 : ℂ)) * ub4 + ((9 : ℂ) / (10 : ℂ)) * ub5 + ((21 : ℂ) / (10 : ℂ)) * ub6 + ((-153 : ℂ) / (10 : ℂ)) * ub7)) +
  ((4769887 : ℂ) / (91875 : ℂ)) * ((u1 + ((-426937 : ℂ) / (4769887 : ℂ)) * u2 + ((-2252880 : ℂ) / (4769887 : ℂ)) * u3 + ((-2669310 : ℂ) / (4769887 : ℂ)) * u4 + ((489720 : ℂ) / (4769887 : ℂ)) * u5 + ((1718430 : ℂ) / (4769887 : ℂ)) * u6 + ((6723885 : ℂ) / (4769887 : ℂ)) * u7) * (ub1 + ((-426937 : ℂ) / (4769887 : ℂ)) * ub2 + ((-2252880 : ℂ) / (4769887 : ℂ)) * ub3 + ((-2669310 : ℂ) / (4769887 : ℂ)) * ub4 + ((489720 : ℂ) / (4769887 : ℂ)) * ub5 + ((1718430 : ℂ) / (4769887 : ℂ)) * ub6 + ((6723885 : ℂ) / (4769887 : ℂ)) * ub7)) +
  ((208491833 : ℂ) / (47698870 : ℂ)) * ((u2 + ((117777698 : ℂ) / (208491833 : ℂ)) * u3 + ((-139877081 : ℂ) / (208491833 : ℂ)) * u4 + ((-5372209 : ℂ) / (18953803 : ℂ)) * u5 + ((-130211527 : ℂ) / (208491833 : ℂ)) * u6 + ((168022275 : ℂ) / (208491833 : ℂ)) * u7) * (ub2 + ((117777698 : ℂ) / (208491833 : ℂ)) * ub3 + ((-139877081 : ℂ) / (208491833 : ℂ)) * ub4 + ((-5372209 : ℂ) / (18953803 : ℂ)) * ub5 + ((-130211527 : ℂ) / (208491833 : ℂ)) * ub6 + ((168022275 : ℂ) / (208491833 : ℂ)) * ub7)) +
  ((13117773277 : ℂ) / (1042459165 : ℂ)) * ((u3 + ((-3696423520 : ℂ) / (13117773277 : ℂ)) * u4 + ((-2108452698 : ℂ) / (13117773277 : ℂ)) * u5 + ((-1188961346 : ℂ) / (1873967611 : ℂ)) * u6 + ((-1817639199 : ℂ) / (13117773277 : ℂ)) * u7) * (ub3 + ((-3696423520 : ℂ) / (13117773277 : ℂ)) * ub4 + ((-2108452698 : ℂ) / (13117773277 : ℂ)) * ub5 + ((-1188961346 : ℂ) / (1873967611 : ℂ)) * ub6 + ((-1817639199 : ℂ) / (13117773277 : ℂ)) * ub7)) +
  ((282979910911 : ℂ) / (65588866385 : ℂ)) * ((u4 + ((26353762950 : ℂ) / (282979910911 : ℂ)) * u5 + ((50233968337 : ℂ) / (282979910911 : ℂ)) * u6 + ((-243491333789 : ℂ) / (282979910911 : ℂ)) * u7) * (ub4 + ((26353762950 : ℂ) / (282979910911 : ℂ)) * ub5 + ((50233968337 : ℂ) / (282979910911 : ℂ)) * ub6 + ((-243491333789 : ℂ) / (282979910911 : ℂ)) * ub7)) +
  ((3111477222043 : ℂ) / (1414899554555 : ℂ)) * ((u5 + ((412241522153 : ℂ) / (3111477222043 : ℂ)) * u6 + ((-98971768241 : ℂ) / (3111477222043 : ℂ)) * u7) * (ub5 + ((412241522153 : ℂ) / (3111477222043 : ℂ)) * ub6 + ((-98971768241 : ℂ) / (3111477222043 : ℂ)) * ub7)) +
  ((46309993127361 : ℂ) / (15557386110215 : ℂ)) * ((u6 + ((3358287973112 : ℂ) / (46309993127361 : ℂ)) * u7) * (ub6 + ((3358287973112 : ℂ) / (46309993127361 : ℂ)) * ub7)) +
  ((1408222163665289 : ℂ) / (231549965636805 : ℂ)) * ((u7) * (ub7))

private noncomputable def stdGramForm (u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 : ℂ) : ℂ :=
  ((2 : ℂ) / (3 : ℂ)) * (u0 * ub0) +
  ((-3926 : ℂ) / (525 : ℂ)) * (u0 * ub1 + u1 * ub0) +
  ((-7 : ℂ) / (75 : ℂ)) * (u0 * ub2 + u2 * ub0) +
  ((-12 : ℂ) / (5 : ℂ)) * (u0 * ub3 + u3 * ub0) +
  ((31 : ℂ) / (5 : ℂ)) * (u0 * ub4 + u4 * ub0) +
  ((3 : ℂ) / (5 : ℂ)) * (u0 * ub5 + u5 * ub0) +
  ((7 : ℂ) / (5 : ℂ)) * (u0 * ub6 + u6 * ub0) +
  ((-51 : ℂ) / (5 : ℂ)) * (u0 * ub7 + u7 * ub0) +
  ((679 : ℂ) / (5 : ℂ)) * (u1 * ub1) +
  ((-18 : ℂ) / (5 : ℂ)) * (u1 * ub2 + u2 * ub1) +
  ((12 : ℂ) / (5 : ℂ)) * (u1 * ub3 + u3 * ub1) +
  ((-493 : ℂ) / (5 : ℂ)) * (u1 * ub4 + u4 * ub1) +
  ((-7 : ℂ) / (5 : ℂ)) * (u1 * ub5 + u5 * ub1) +
  (3 : ℂ) * (u1 * ub6 + u6 * ub1) +
  ((938 : ℂ) / (5 : ℂ)) * (u1 * ub7 + u7 * ub1) +
  ((24 : ℂ) / (5 : ℂ)) * (u2 * ub2) +
  (5 : ℂ) * (u2 * ub3 + u3 * ub2) +
  ((-6 : ℂ) / (5 : ℂ)) * (u2 * ub4 + u4 * ub2) +
  ((-9 : ℂ) / (5 : ℂ)) * (u2 * ub5 + u5 * ub2) +
  ((-23 : ℂ) / (5 : ℂ)) * (u2 * ub6 + u6 * ub2) +
  ((-8 : ℂ) / (5 : ℂ)) * (u2 * ub7 + u7 * ub2) +
  ((171 : ℂ) / (5 : ℂ)) * (u3 * ub3) +
  ((-69 : ℂ) / (5 : ℂ)) * (u3 * ub4 + u4 * ub3) +
  ((-37 : ℂ) / (5 : ℂ)) * (u3 * ub5 + u5 * ub3) +
  ((-117 : ℂ) / (5 : ℂ)) * (u3 * ub6 + u6 * ub3) +
  ((12 : ℂ) / (5 : ℂ)) * (u3 * ub7 + u7 * ub3) +
  ((406 : ℂ) / (5 : ℂ)) * (u4 * ub4) +
  ((22 : ℂ) / (5 : ℂ)) * (u4 * ub5 + u5 * ub4) +
  ((37 : ℂ) / (5 : ℂ)) * (u4 * ub6 + u6 * ub4) +
  ((-707 : ℂ) / (5 : ℂ)) * (u4 * ub7 + u7 * ub4) +
  (4 : ℂ) * (u5 * ub5) +
  ((28 : ℂ) / (5 : ℂ)) * (u5 * ub6 + u6 * ub5) +
  ((-14 : ℂ) / (5 : ℂ)) * (u5 * ub7 + u7 * ub5) +
  ((98 : ℂ) / (5 : ℂ)) * (u6 * ub6) +
  ((17 : ℂ) / (5 : ℂ)) * (u6 * ub7 + u7 * ub6) +
  ((1358 : ℂ) / (5 : ℂ)) * (u7 * ub7)

set_option maxHeartbeats 800000 in
private lemma std_ldlt_eq_gram (u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 : ℂ) :
    stdLdltForm u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 =
    stdGramForm u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 := by
  unfold stdLdltForm stdGramForm
  ring

private noncomputable def trivGramAlg (a b c d ab bb cb db : ℂ) : ℂ :=
  let e0 := b * c * d * ab - a ^ 3 * ab
  let e1 := 3 * (b * c * d * (bb + cb + db) - 3 * a ^ 3 * ab) -
            5 * (a * (b * c * (bb + cb) + b * d * (bb + db) + c * d * (cb + db)) - 6 * a ^ 3 * ab)
  let e2 := a * (b * c + b * d + c * d) * ab - 3 * a ^ 3 * ab
  let e3 := a * (b * c * db + b * d * cb + c * d * bb) - 3 * a ^ 3 * ab
  let e4 := a ^ 2 * ((b + c + d) * ab - 3 * a * ab)
  let e5 := a ^ 2 * (a * (bb + cb + db) - 3 * a * ab)
  let e6 := a ^ 2 * ((b * bb + c * cb + d * db) - 3 * a * ab)
  let e7 := a ^ 2 * ((b * (cb + db) + c * (bb + db) + d * (bb + cb)) - 6 * a * ab)
  let eb0 := bb * cb * db * a - ab ^ 3 * a
  let eb1 := 3 * (bb * cb * db * (b + c + d) - 3 * ab ^ 3 * a) -
             5 * (ab * (bb * cb * (b + c) + bb * db * (b + d) + cb * db * (c + d)) - 6 * ab ^ 3 * a)
  let eb2 := ab * (bb * cb + bb * db + cb * db) * a - 3 * ab ^ 3 * a
  let eb3 := ab * (bb * cb * d + bb * db * c + cb * db * b) - 3 * ab ^ 3 * a
  let eb4 := ab ^ 2 * ((bb + cb + db) * a - 3 * ab * a)
  let eb5 := ab ^ 2 * (ab * (b + c + d) - 3 * ab * a)
  let eb6 := ab ^ 2 * ((bb * b + cb * c + db * d) - 3 * ab * a)
  let eb7 := ab ^ 2 * ((bb * (c + d) + cb * (b + d) + db * (b + c)) - 6 * ab * a)
  trivGramForm e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7

private noncomputable def sgnAlg (a b c d ab bb cb db : ℂ) : ℂ :=
  2 * a ^ 2 * ab ^ 2 *
    (b * (cb - db) + c * (db - bb) + d * (bb - cb)) *
    (bb * (c - d) + cb * (d - b) + db * (b - c))

private noncomputable def stdGramOneAlg (a b c d ab bb cb db : ℂ) : ℂ :=
  let u0 := (3 * b * c * d - 5 * a * (b * c + b * d)) * bb -
            (3 * b * c * d - 5 * a * (c * d + c * b)) * cb
  let u1 := a * (c * d * ab - d * b * ab)
  let u2 := a * (c * d * bb - d * b * cb)
  let u3 := a ^ 2 * (a * bb - a * cb)
  let u4 := a ^ 2 * (b * bb - c * cb)
  let u5 := a ^ 2 * (b * (cb + db) - c * (db + bb))
  let u6 := a ^ 2 * ((c + d) * bb - (d + b) * cb)
  let u7 := a ^ 2 * ((b - c) * ab)
  let ub0 := (3 * bb * cb * db - 5 * ab * (bb * cb + bb * db)) * b -
             (3 * bb * cb * db - 5 * ab * (cb * db + cb * bb)) * c
  let ub1 := ab * (cb * db * a - db * bb * a)
  let ub2 := ab * (cb * db * b - db * bb * c)
  let ub3 := ab ^ 2 * (ab * b - ab * c)
  let ub4 := ab ^ 2 * (bb * b - cb * c)
  let ub5 := ab ^ 2 * (bb * (c + d) - cb * (d + b))
  let ub6 := ab ^ 2 * ((cb + db) * b - (db + bb) * c)
  let ub7 := ab ^ 2 * ((bb - cb) * a)
  stdGramForm u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7

private noncomputable def blockGramAlg (a b c d ab bb cb db : ℂ) : ℂ :=
  trivGramAlg a b c d ab bb cb db +
  sgnAlg a b c d ab bb cb db +
  stdGramOneAlg a b c d ab bb cb db +
  stdGramOneAlg a c d b ab cb db bb +
  stdGramOneAlg a d b c ab db bb cb

/-- Pure degree-4 remainder polynomial `P_rem(a,b,c,d,ab,bb,cb,db)` for a single block:
    `2 * S * |A5(a;b,c,d)|^2 - G5SosBlock(a;b,c,d) = P_rem(a,b,c,d,conj a,conj b,conj c,conj d)`. -/
private noncomputable def P_rem (a b c d ab bb cb db : ℂ) : ℂ :=
  ((-429 : ℂ) / (5 : ℂ)) * (d ^ 2 * db ^ 2) +
  ((154 : ℂ) / (5 : ℂ)) * (d ^ 2 * cb * db) +
  ((-11 : ℂ) / (5 : ℂ)) * (d ^ 2 * cb ^ 2) +
  ((154 : ℂ) / (5 : ℂ)) * (d ^ 2 * bb * db) +
  ((-292 : ℂ) / (175 : ℂ)) * (d ^ 2 * bb * cb) +
  ((-11 : ℂ) / (5 : ℂ)) * (d ^ 2 * bb ^ 2) +
  ((-328 : ℂ) / (5 : ℂ)) * (d ^ 2 * ab * db) +
  ((2007 : ℂ) / (350 : ℂ)) * (d ^ 2 * ab * cb) +
  ((2007 : ℂ) / (350 : ℂ)) * (d ^ 2 * ab * bb) +
  ((11 : ℂ) / (5 : ℂ)) * (d ^ 2 * ab ^ 2) +
  ((154 : ℂ) / (5 : ℂ)) * (c * d * db ^ 2) +
  ((-4516 : ℂ) / (15 : ℂ)) * (c * d * cb * db) +
  ((154 : ℂ) / (5 : ℂ)) * (c * d * cb ^ 2) +
  ((11233 : ℂ) / (525 : ℂ)) * (c * d * bb * db) +
  ((11233 : ℂ) / (525 : ℂ)) * (c * d * bb * cb) +
  ((-292 : ℂ) / (175 : ℂ)) * (c * d * bb ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (c * d * ab * db) +
  ((7999 : ℂ) / (70 : ℂ)) * (c * d * ab * cb) +
  ((-49 : ℂ) / (5 : ℂ)) * (c * d * ab ^ 2) +
  ((-11 : ℂ) / (5 : ℂ)) * (c ^ 2 * db ^ 2) +
  ((154 : ℂ) / (5 : ℂ)) * (c ^ 2 * cb * db) +
  ((-429 : ℂ) / (5 : ℂ)) * (c ^ 2 * cb ^ 2) +
  ((-292 : ℂ) / (175 : ℂ)) * (c ^ 2 * bb * db) +
  ((154 : ℂ) / (5 : ℂ)) * (c ^ 2 * bb * cb) +
  ((-11 : ℂ) / (5 : ℂ)) * (c ^ 2 * bb ^ 2) +
  ((2007 : ℂ) / (350 : ℂ)) * (c ^ 2 * ab * db) +
  ((-328 : ℂ) / (5 : ℂ)) * (c ^ 2 * ab * cb) +
  ((2007 : ℂ) / (350 : ℂ)) * (c ^ 2 * ab * bb) +
  ((11 : ℂ) / (5 : ℂ)) * (c ^ 2 * ab ^ 2) +
  ((154 : ℂ) / (5 : ℂ)) * (b * d * db ^ 2) +
  ((11233 : ℂ) / (525 : ℂ)) * (b * d * cb * db) +
  ((-292 : ℂ) / (175 : ℂ)) * (b * d * cb ^ 2) +
  ((-4516 : ℂ) / (15 : ℂ)) * (b * d * bb * db) +
  ((11233 : ℂ) / (525 : ℂ)) * (b * d * bb * cb) +
  ((154 : ℂ) / (5 : ℂ)) * (b * d * bb ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (b * d * ab * db) +
  ((7999 : ℂ) / (70 : ℂ)) * (b * d * ab * bb) +
  ((-49 : ℂ) / (5 : ℂ)) * (b * d * ab ^ 2) +
  ((-292 : ℂ) / (175 : ℂ)) * (b * c * db ^ 2) +
  ((11233 : ℂ) / (525 : ℂ)) * (b * c * cb * db) +
  ((154 : ℂ) / (5 : ℂ)) * (b * c * cb ^ 2) +
  ((11233 : ℂ) / (525 : ℂ)) * (b * c * bb * db) +
  ((-4516 : ℂ) / (15 : ℂ)) * (b * c * bb * cb) +
  ((154 : ℂ) / (5 : ℂ)) * (b * c * bb ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (b * c * ab * cb) +
  ((7999 : ℂ) / (70 : ℂ)) * (b * c * ab * bb) +
  ((-49 : ℂ) / (5 : ℂ)) * (b * c * ab ^ 2) +
  ((-11 : ℂ) / (5 : ℂ)) * (b ^ 2 * db ^ 2) +
  ((-292 : ℂ) / (175 : ℂ)) * (b ^ 2 * cb * db) +
  ((-11 : ℂ) / (5 : ℂ)) * (b ^ 2 * cb ^ 2) +
  ((154 : ℂ) / (5 : ℂ)) * (b ^ 2 * bb * db) +
  ((154 : ℂ) / (5 : ℂ)) * (b ^ 2 * bb * cb) +
  ((-429 : ℂ) / (5 : ℂ)) * (b ^ 2 * bb ^ 2) +
  ((2007 : ℂ) / (350 : ℂ)) * (b ^ 2 * ab * db) +
  ((2007 : ℂ) / (350 : ℂ)) * (b ^ 2 * ab * cb) +
  ((-328 : ℂ) / (5 : ℂ)) * (b ^ 2 * ab * bb) +
  ((11 : ℂ) / (5 : ℂ)) * (b ^ 2 * ab ^ 2) +
  ((-328 : ℂ) / (5 : ℂ)) * (a * d * db ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (a * d * cb * db) +
  ((2007 : ℂ) / (350 : ℂ)) * (a * d * cb ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (a * d * bb * db) +
  ((2007 : ℂ) / (350 : ℂ)) * (a * d * bb ^ 2) +
  ((6676 : ℂ) / (15 : ℂ)) * (a * d * ab * db) +
  ((-131218 : ℂ) / (525 : ℂ)) * (a * d * ab * cb) +
  ((-131218 : ℂ) / (525 : ℂ)) * (a * d * ab * bb) +
  (4 : ℂ) * (a * d * ab ^ 2) +
  ((2007 : ℂ) / (350 : ℂ)) * (a * c * db ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (a * c * cb * db) +
  ((-328 : ℂ) / (5 : ℂ)) * (a * c * cb ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (a * c * bb * cb) +
  ((2007 : ℂ) / (350 : ℂ)) * (a * c * bb ^ 2) +
  ((-131218 : ℂ) / (525 : ℂ)) * (a * c * ab * db) +
  ((6676 : ℂ) / (15 : ℂ)) * (a * c * ab * cb) +
  ((-131218 : ℂ) / (525 : ℂ)) * (a * c * ab * bb) +
  (4 : ℂ) * (a * c * ab ^ 2) +
  ((2007 : ℂ) / (350 : ℂ)) * (a * b * db ^ 2) +
  ((2007 : ℂ) / (350 : ℂ)) * (a * b * cb ^ 2) +
  ((7999 : ℂ) / (70 : ℂ)) * (a * b * bb * db) +
  ((7999 : ℂ) / (70 : ℂ)) * (a * b * bb * cb) +
  ((-328 : ℂ) / (5 : ℂ)) * (a * b * bb ^ 2) +
  ((-131218 : ℂ) / (525 : ℂ)) * (a * b * ab * db) +
  ((-131218 : ℂ) / (525 : ℂ)) * (a * b * ab * cb) +
  ((6676 : ℂ) / (15 : ℂ)) * (a * b * ab * bb) +
  (4 : ℂ) * (a * b * ab ^ 2) +
  ((11 : ℂ) / (5 : ℂ)) * (a ^ 2 * db ^ 2) +
  ((-49 : ℂ) / (5 : ℂ)) * (a ^ 2 * cb * db) +
  ((11 : ℂ) / (5 : ℂ)) * (a ^ 2 * cb ^ 2) +
  ((-49 : ℂ) / (5 : ℂ)) * (a ^ 2 * bb * db) +
  ((-49 : ℂ) / (5 : ℂ)) * (a ^ 2 * bb * cb) +
  ((11 : ℂ) / (5 : ℂ)) * (a ^ 2 * bb ^ 2) +
  (4 : ℂ) * (a ^ 2 * ab * db) +
  (4 : ℂ) * (a ^ 2 * ab * cb) +
  (4 : ℂ) * (a ^ 2 * ab * bb) +
  ((4887 : ℂ) / (5 : ℂ)) * (a ^ 2 * ab ^ 2)

set_option maxHeartbeats 4000000 in
private lemma G5_single_block_gram_id (a b c d ab bb cb db : ℂ) :
    let S := a * ab + b * bb + c * cb + d * db
    let N5 := 30 * a ^ 3 - 10 * a ^ 2 * (b + c + d) + 5 * a * (b * c + b * d + c * d) - 3 * b * c * d
    let N5b := 30 * ab ^ 3 - 10 * ab ^ 2 * (bb + cb + db) + 5 * ab * (bb * cb + bb * db + cb * db) - 3 * bb * cb * db
    2 * S * (N5 * N5b) - blockGramAlg a b c d ab bb cb db =
      a ^ 2 * ab ^ 2 * P_rem a b c d ab bb cb db := by
  dsimp only [blockGramAlg, trivGramAlg, trivGramForm, sgnAlg, stdGramOneAlg, stdGramForm, P_rem]
  ring

set_option maxHeartbeats 800000 in
private lemma G5_Prem_sum_id (w0 w1 w2 w3 wb0 wb1 wb2 wb3 : ℂ) :
    let S := w0 * wb0 + w1 * wb1 + w2 * wb2 + w3 * wb3
    let Q := (w0 * wb0) ^ 2 + (w1 * wb1) ^ 2 + (w2 * wb2) ^ 2 + (w3 * wb3) ^ 2
    P_rem w0 w1 w2 w3 wb0 wb1 wb2 wb3 +
    P_rem w1 w2 w3 w0 wb1 wb2 wb3 wb0 +
    P_rem w2 w3 w0 w1 wb2 wb3 wb0 wb1 +
    P_rem w3 w0 w1 w2 wb3 wb0 wb1 wb2 = 144 * (4 * Q + S ^ 2) := by
  dsimp only [P_rem]
  ring

private lemma trivLdltForm_div (a ab e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 : ℂ)
    (ha : a ≠ 0) (hab : ab ≠ 0) :
    trivLdltForm (e0 / a ^ 2) (e1 / a ^ 2) (e2 / a ^ 2) (e3 / a ^ 2)
                 (e4 / a ^ 2) (e5 / a ^ 2) (e6 / a ^ 2) (e7 / a ^ 2)
                 (eb0 / ab ^ 2) (eb1 / ab ^ 2) (eb2 / ab ^ 2) (eb3 / ab ^ 2)
                 (eb4 / ab ^ 2) (eb5 / ab ^ 2) (eb6 / ab ^ 2) (eb7 / ab ^ 2) =
    trivLdltForm e0 e1 e2 e3 e4 e5 e6 e7 eb0 eb1 eb2 eb3 eb4 eb5 eb6 eb7 / (a ^ 2 * ab ^ 2) := by
  unfold trivLdltForm
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hab2 : ab ^ 2 ≠ 0 := pow_ne_zero 2 hab
  field_simp [ha2, hab2]

private lemma stdLdltForm_div (a ab u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 : ℂ)
    (ha : a ≠ 0) (hab : ab ≠ 0) :
    stdLdltForm (u0 / a ^ 2) (u1 / a ^ 2) (u2 / a ^ 2) (u3 / a ^ 2)
                (u4 / a ^ 2) (u5 / a ^ 2) (u6 / a ^ 2) (u7 / a ^ 2)
                (ub0 / ab ^ 2) (ub1 / ab ^ 2) (ub2 / ab ^ 2) (ub3 / ab ^ 2)
                (ub4 / ab ^ 2) (ub5 / ab ^ 2) (ub6 / ab ^ 2) (ub7 / ab ^ 2) =
    stdLdltForm u0 u1 u2 u3 u4 u5 u6 u7 ub0 ub1 ub2 ub3 ub4 ub5 ub6 ub7 / (a ^ 2 * ab ^ 2) := by
  unfold stdLdltForm
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hab2 : ab ^ 2 ≠ 0 := pow_ne_zero 2 hab
  field_simp [ha2, hab2]

private lemma G5SosTriv_cast_eq {a b c d : ℂ} (ha : a ≠ 0) :
    ((G5SosTriv a b c d : ℝ) : ℂ) =
      trivGramAlg a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) /
      (a ^ 2 * (starRingEnd ℂ a) ^ 2) := by
  have hab : starRingEnd ℂ a ≠ 0 := fun h => ha (by simpa using congrArg (starRingEnd ℂ) h)
  set ab := starRingEnd ℂ a
  set bb := starRingEnd ℂ b
  set cb := starRingEnd ℂ c
  set db := starRingEnd ℂ d
  have h1 : ((G5SosTriv a b c d : ℝ) : ℂ) =
      trivLdltForm
        (b * c * d * ab / a ^ 2 - a * ab)
        (3 * (b * c * d * (bb + cb + db) / a ^ 2 - 3 * a * ab) -
          5 * ((b * c * (bb + cb) + b * d * (bb + db) + c * d * (cb + db)) / a - 6 * a * ab))
        ((b * c + b * d + c * d) * ab / a - 3 * a * ab)
        ((b * c * db + b * d * cb + c * d * bb) / a - 3 * a * ab)
        ((b + c + d) * ab - 3 * a * ab)
        (a * (bb + cb + db) - 3 * a * ab)
        ((b * bb + c * cb + d * db) - 3 * a * ab)
        ((b * (cb + db) + c * (bb + db) + d * (bb + cb)) - 6 * a * ab)
        (bb * cb * db * a / ab ^ 2 - ab * a)
        (3 * (bb * cb * db * (b + c + d) / ab ^ 2 - 3 * ab * a) -
          5 * ((bb * cb * (b + c) + bb * db * (b + d) + cb * db * (c + d)) / ab - 6 * ab * a))
        ((bb * cb + bb * db + cb * db) * a / ab - 3 * ab * a)
        ((bb * cb * d + bb * db * c + cb * db * b) / ab - 3 * ab * a)
        ((bb + cb + db) * a - 3 * ab * a)
        (ab * (b + c + d) - 3 * ab * a)
        ((bb * b + cb * c + db * d) - 3 * ab * a)
        ((bb * (c + d) + cb * (b + d) + db * (b + c)) - 6 * ab * a) := by
    unfold G5SosTriv trivLdltForm
    push_cast
    simp only [ofReal_norm_pow_two_eq_n5, map_div₀, map_sub, map_add, map_mul,
      map_neg, map_pow, map_ofNat, starRingEnd_self_apply]
    rfl
  rw [h1]
  have he0 : b * c * d * ab / a ^ 2 - a * ab = (b * c * d * ab - a ^ 3 * ab) / a ^ 2 := by field_simp [ha]
  have he1 : 3 * (b * c * d * (bb + cb + db) / a ^ 2 - 3 * a * ab) -
      5 * ((b * c * (bb + cb) + b * d * (bb + db) + c * d * (cb + db)) / a - 6 * a * ab) =
      (3 * (b * c * d * (bb + cb + db) - 3 * a ^ 3 * ab) -
        5 * (a * (b * c * (bb + cb) + b * d * (bb + db) + c * d * (cb + db)) - 6 * a ^ 3 * ab)) / a ^ 2 := by
    field_simp [ha]
  have he2 : (b * c + b * d + c * d) * ab / a - 3 * a * ab =
      (a * (b * c + b * d + c * d) * ab - 3 * a ^ 3 * ab) / a ^ 2 := by field_simp [ha]
  have he3 : (b * c * db + b * d * cb + c * d * bb) / a - 3 * a * ab =
      (a * (b * c * db + b * d * cb + c * d * bb) - 3 * a ^ 3 * ab) / a ^ 2 := by field_simp [ha]
  have he4 : (b + c + d) * ab - 3 * a * ab = (a ^ 2 * ((b + c + d) * ab - 3 * a * ab)) / a ^ 2 := by field_simp [ha]
  have he5 : a * (bb + cb + db) - 3 * a * ab = (a ^ 2 * (a * (bb + cb + db) - 3 * a * ab)) / a ^ 2 := by field_simp [ha]
  have he6 : (b * bb + c * cb + d * db) - 3 * a * ab = (a ^ 2 * ((b * bb + c * cb + d * db) - 3 * a * ab)) / a ^ 2 := by field_simp [ha]
  have he7 : (b * (cb + db) + c * (bb + db) + d * (bb + cb)) - 6 * a * ab =
      (a ^ 2 * ((b * (cb + db) + c * (bb + db) + d * (bb + cb)) - 6 * a * ab)) / a ^ 2 := by field_simp [ha]
  have heb0 : bb * cb * db * a / ab ^ 2 - ab * a = (bb * cb * db * a - ab ^ 3 * a) / ab ^ 2 := by field_simp [hab]
  have heb1 : 3 * (bb * cb * db * (b + c + d) / ab ^ 2 - 3 * ab * a) -
      5 * ((bb * cb * (b + c) + bb * db * (b + d) + cb * db * (c + d)) / ab - 6 * ab * a) =
      (3 * (bb * cb * db * (b + c + d) - 3 * ab ^ 3 * a) -
        5 * (ab * (bb * cb * (b + c) + bb * db * (b + d) + cb * db * (c + d)) - 6 * ab ^ 3 * a)) / ab ^ 2 := by
    field_simp [hab]
  have heb2 : (bb * cb + bb * db + cb * db) * a / ab - 3 * ab * a =
      (ab * (bb * cb + bb * db + cb * db) * a - 3 * ab ^ 3 * a) / ab ^ 2 := by field_simp [hab]
  have heb3 : (bb * cb * d + bb * db * c + cb * db * b) / ab - 3 * ab * a =
      (ab * (bb * cb * d + bb * db * c + cb * db * b) - 3 * ab ^ 3 * a) / ab ^ 2 := by field_simp [hab]
  have heb4 : (bb + cb + db) * a - 3 * ab * a = (ab ^ 2 * ((bb + cb + db) * a - 3 * ab * a)) / ab ^ 2 := by field_simp [hab]
  have heb5 : ab * (b + c + d) - 3 * ab * a = (ab ^ 2 * (ab * (b + c + d) - 3 * ab * a)) / ab ^ 2 := by field_simp [hab]
  have heb6 : (bb * b + cb * c + db * d) - 3 * ab * a = (ab ^ 2 * ((bb * b + cb * c + db * d) - 3 * ab * a)) / ab ^ 2 := by field_simp [hab]
  have heb7 : (bb * (c + d) + cb * (b + d) + db * (b + c)) - 6 * ab * a =
      (ab ^ 2 * ((bb * (c + d) + cb * (b + d) + db * (b + c)) - 6 * ab * a)) / ab ^ 2 := by field_simp [hab]
  rw [he0, he1, he2, he3, he4, he5, he6, he7, heb0, heb1, heb2, heb3, heb4, heb5, heb6, heb7,
      trivLdltForm_div a ab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hab,
      triv_ldlt_eq_gram]
  rfl

private lemma G5SosStdOne_cast_eq {a b c d : ℂ} (ha : a ≠ 0) :
    ((G5SosStdOneRest a b c d : ℝ) : ℂ) +
      ((1408222163665289 : ℂ) / (231549965636805 : ℂ)) * ((‖(b - c) * starRingEnd ℂ a‖ : ℂ) ^ 2) =
      stdGramOneAlg a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) /
      (a ^ 2 * (starRingEnd ℂ a) ^ 2) := by
  have hab : starRingEnd ℂ a ≠ 0 := fun h => ha (by simpa using congrArg (starRingEnd ℂ) h)
  set ab := starRingEnd ℂ a
  set bb := starRingEnd ℂ b
  set cb := starRingEnd ℂ c
  set db := starRingEnd ℂ d
  have h1 : ((G5SosStdOneRest a b c d : ℝ) : ℂ) + ((1408222163665289 : ℂ) / (231549965636805 : ℂ)) * ((‖(b - c) * starRingEnd ℂ a‖ : ℂ) ^ 2) =
      stdLdltForm
        ((3 * (b * c * d / a ^ 2) - 5 * ((b * c + b * d) / a)) * bb -
          (3 * (b * c * d / a ^ 2) - 5 * ((c * d + c * b) / a)) * cb)
        ((c * d * ab / a) - (d * b * ab / a))
        ((c * d * bb / a) - (d * b * cb / a))
        (a * bb - a * cb)
        (b * bb - c * cb)
        (b * (cb + db) - c * (db + bb))
        ((c + d) * bb - (d + b) * cb)
        ((b - c) * ab)
        ((3 * (bb * cb * db / ab ^ 2) - 5 * ((bb * cb + bb * db) / ab)) * b -
          (3 * (bb * cb * db / ab ^ 2) - 5 * ((cb * db + cb * bb) / ab)) * c)
        ((cb * db * a / ab) - (db * bb * a / ab))
        ((cb * db * b / ab) - (db * bb * c / ab))
        (ab * b - ab * c)
        (bb * b - cb * c)
        (bb * (c + d) - cb * (d + b))
        ((cb + db) * b - (db + bb) * c)
        ((bb - cb) * a) := by
    unfold G5SosStdOneRest stdLdltForm
    push_cast
    simp only [ofReal_norm_pow_two_eq_n5, map_div₀, map_sub, map_add, map_mul,
      map_neg, map_pow, map_ofNat, starRingEnd_self_apply]
    rfl
  rw [h1]
  have hu0 : (3 * (b * c * d / a ^ 2) - 5 * ((b * c + b * d) / a)) * bb -
      (3 * (b * c * d / a ^ 2) - 5 * ((c * d + c * b) / a)) * cb =
      ((3 * b * c * d - 5 * a * (b * c + b * d)) * bb -
        (3 * b * c * d - 5 * a * (c * d + c * b)) * cb) / a ^ 2 := by field_simp [ha]
  have hu1 : (c * d * ab / a) - (d * b * ab / a) = (a * (c * d * ab - d * b * ab)) / a ^ 2 := by field_simp [ha]
  have hu2 : (c * d * bb / a) - (d * b * cb / a) = (a * (c * d * bb - d * b * cb)) / a ^ 2 := by field_simp [ha]
  have hu3 : a * bb - a * cb = (a ^ 2 * (a * bb - a * cb)) / a ^ 2 := by field_simp [ha]
  have hu4 : b * bb - c * cb = (a ^ 2 * (b * bb - c * cb)) / a ^ 2 := by field_simp [ha]
  have hu5 : b * (cb + db) - c * (db + bb) = (a ^ 2 * (b * (cb + db) - c * (db + bb))) / a ^ 2 := by field_simp [ha]
  have hu6 : (c + d) * bb - (d + b) * cb = (a ^ 2 * ((c + d) * bb - (d + b) * cb)) / a ^ 2 := by field_simp [ha]
  have hu7 : (b - c) * ab = (a ^ 2 * ((b - c) * ab)) / a ^ 2 := by field_simp [ha]
  have hub0 : (3 * (bb * cb * db / ab ^ 2) - 5 * ((bb * cb + bb * db) / ab)) * b -
      (3 * (bb * cb * db / ab ^ 2) - 5 * ((cb * db + cb * bb) / ab)) * c =
      ((3 * bb * cb * db - 5 * ab * (bb * cb + bb * db)) * b -
        (3 * bb * cb * db - 5 * ab * (cb * db + cb * bb)) * c) / ab ^ 2 := by field_simp [hab]
  have hub1 : (cb * db * a / ab) - (db * bb * a / ab) = (ab * (cb * db * a - db * bb * a)) / ab ^ 2 := by field_simp [hab]
  have hub2 : (cb * db * b / ab) - (db * bb * c / ab) = (ab * (cb * db * b - db * bb * c)) / ab ^ 2 := by field_simp [hab]
  have hub3 : ab * b - ab * c = (ab ^ 2 * (ab * b - ab * c)) / ab ^ 2 := by field_simp [hab]
  have hub4 : bb * b - cb * c = (ab ^ 2 * (bb * b - cb * c)) / ab ^ 2 := by field_simp [hab]
  have hub5 : bb * (c + d) - cb * (d + b) = (ab ^ 2 * (bb * (c + d) - cb * (d + b))) / ab ^ 2 := by field_simp [hab]
  have hub6 : (cb + db) * b - (db + bb) * c = (ab ^ 2 * ((cb + db) * b - (db + bb) * c)) / ab ^ 2 := by field_simp [hab]
  have hub7 : (bb - cb) * a = (ab ^ 2 * ((bb - cb) * a)) / ab ^ 2 := by field_simp [hab]
  rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hub0, hub1, hub2, hub3, hub4, hub5, hub6, hub7,
      stdLdltForm_div a ab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hab,
      std_ldlt_eq_gram]
  rfl

private lemma G5SosBlock_cast_eq {a b c d : ℂ} (ha : a ≠ 0) :
    ((G5SosBlock a b c d : ℝ) : ℂ) =
      blockGramAlg a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) /
      (a ^ 2 * (starRingEnd ℂ a) ^ 2) := by
  have hab : starRingEnd ℂ a ≠ 0 := fun h => ha (by simpa using congrArg (starRingEnd ℂ) h)
  have hsplit : G5SosBlock a b c d =
      G5SosTriv a b c d + G5SosSgn a b c d +
      (G5SosStdOneRest a b c d + ((1408222163665289 : ℝ) / (231549965636805 : ℝ)) * ‖(b - c) * starRingEnd ℂ a‖ ^ 2) +
      (G5SosStdOneRest a c d b + ((1408222163665289 : ℝ) / (231549965636805 : ℝ)) * ‖(c - d) * starRingEnd ℂ a‖ ^ 2) +
      (G5SosStdOneRest a d b c + ((1408222163665289 : ℝ) / (231549965636805 : ℝ)) * ‖(d - b) * starRingEnd ℂ a‖ ^ 2) := by
    unfold G5SosBlock G5SosBlockRest; ring
  rw [hsplit]
  push_cast
  rw [G5SosTriv_cast_eq ha, G5SosStdOne_cast_eq ha, G5SosStdOne_cast_eq ha, G5SosStdOne_cast_eq ha]
  have hsgn : ((G5SosSgn a b c d : ℝ) : ℂ) =
      sgnAlg a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) /
      (a ^ 2 * (starRingEnd ℂ a) ^ 2) := by
    unfold G5SosSgn sgnAlg
    push_cast
    simp only [ofReal_norm_pow_two_eq_n5, map_sub, map_add, map_mul, starRingEnd_self_apply]
    field_simp [ha, hab]
  rw [hsgn]
  unfold blockGramAlg
  ring

private lemma G5_single_block_eq {a b c d : ℂ} (ha : a ≠ 0) :
    let S : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2
    ((2 * S * ‖A5 a b c d‖ ^ 2 - G5SosBlock a b c d : ℝ) : ℂ) =
      P_rem a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) := by
  intro S
  have hab : starRingEnd ℂ a ≠ 0 := fun h => ha (by simpa using congrArg (starRingEnd ℂ) h)
  push_cast
  rw [G5SosBlock_cast_eq ha]
  dsimp only [S]
  push_cast
  rw [ofReal_norm_pow_two_eq_n5 a, ofReal_norm_pow_two_eq_n5 b,
      ofReal_norm_pow_two_eq_n5 c, ofReal_norm_pow_two_eq_n5 d,
      ofReal_norm_pow_two_eq_n5 (A5 a b c d)]
  unfold A5
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat]
  have hid := G5_single_block_gram_id a b c d (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d)
  dsimp only at hid
  field_simp [ha, hab]
  linear_combination hid

/-- **Exact Global `S_4`-Symmetric 17-Family Block Rational SOS Identity for `n = 5, L^4`**:
    For ALL nonzero `w0, w1, w2, w3 : ℂ`, letting `S = ∑ ‖w_j‖^2` and `Q = ∑ ‖w_j‖^4`:
      `2 * S * (‖A5 w0 w1 w2 w3‖^2 + ‖A5 w1 w2 w3 w0‖^2 + ‖A5 w2 w3 w0 w1‖^2 + ‖A5 w3 w0 w1 w2‖^2) - 144 * (4 * Q + S^2)`
        `= G5SosBlock w0 w1 w2 w3 + G5SosBlock w1 w2 w3 w0 + G5SosBlock w2 w3 w0 w1 + G5SosBlock w3 w0 w1 w2`. -/
theorem G5_exact_sos {w0 w1 w2 w3 : ℂ} (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0) :
    let S : ℝ := ‖w0‖ ^ 2 + ‖w1‖ ^ 2 + ‖w2‖ ^ 2 + ‖w3‖ ^ 2
    let Q : ℝ := ‖w0‖ ^ 4 + ‖w1‖ ^ 4 + ‖w2‖ ^ 4 + ‖w3‖ ^ 4
    2 * S * (‖A5 w0 w1 w2 w3‖ ^ 2 + ‖A5 w1 w2 w3 w0‖ ^ 2 +
             ‖A5 w2 w3 w0 w1‖ ^ 2 + ‖A5 w3 w0 w1 w2‖ ^ 2) - 144 * (4 * Q + S ^ 2) =
      G5SosBlock w0 w1 w2 w3 + G5SosBlock w1 w2 w3 w0 +
      G5SosBlock w2 w3 w0 w1 + G5SosBlock w3 w0 w1 w2 := by
  intro S Q
  apply Complex.ofReal_injective
  have h0 := G5_single_block_eq (b := w1) (c := w2) (d := w3) hw0
  have h1 := G5_single_block_eq (b := w2) (c := w3) (d := w0) hw1
  have h2 := G5_single_block_eq (b := w3) (c := w0) (d := w1) hw2
  have h3 := G5_single_block_eq (b := w0) (c := w1) (d := w2) hw3
  dsimp only at h0 h1 h2 h3
  have hsum := G5_Prem_sum_id w0 w1 w2 w3 (starRingEnd ℂ w0) (starRingEnd ℂ w1) (starRingEnd ℂ w2) (starRingEnd ℂ w3)
  dsimp only at hsum
  have hS_eq : ((S : ℝ) : ℂ) =
      w0 * starRingEnd ℂ w0 + w1 * starRingEnd ℂ w1 + w2 * starRingEnd ℂ w2 + w3 * starRingEnd ℂ w3 := by
    dsimp only [S]; push_cast
    rw [ofReal_norm_pow_two_eq_n5 w0, ofReal_norm_pow_two_eq_n5 w1,
        ofReal_norm_pow_two_eq_n5 w2, ofReal_norm_pow_two_eq_n5 w3]
  have hQ_eq : ((Q : ℝ) : ℂ) =
      (w0 * starRingEnd ℂ w0) ^ 2 + (w1 * starRingEnd ℂ w1) ^ 2 +
      (w2 * starRingEnd ℂ w2) ^ 2 + (w3 * starRingEnd ℂ w3) ^ 2 := by
    dsimp only [Q]; push_cast
    rw [ofReal_norm_pow_four_eq_n5 w0, ofReal_norm_pow_four_eq_n5 w1,
        ofReal_norm_pow_four_eq_n5 w2, ofReal_norm_pow_four_eq_n5 w3]
  have hS1 : ‖w1‖ ^ 2 + ‖w2‖ ^ 2 + ‖w3‖ ^ 2 + ‖w0‖ ^ 2 = S := by dsimp only [S]; ring
  have hS2 : ‖w2‖ ^ 2 + ‖w3‖ ^ 2 + ‖w0‖ ^ 2 + ‖w1‖ ^ 2 = S := by dsimp only [S]; ring
  have hS3 : ‖w3‖ ^ 2 + ‖w0‖ ^ 2 + ‖w1‖ ^ 2 + ‖w2‖ ^ 2 = S := by dsimp only [S]; ring
  rw [hS1] at h1; rw [hS2] at h2; rw [hS3] at h3
  change ((2 * S * ‖A5 w0 w1 w2 w3‖ ^ 2 - G5SosBlock w0 w1 w2 w3 : ℝ) : ℂ) = _ at h0
  push_cast at h0 h1 h2 h3 ⊢
  linear_combination h0 + h1 + h2 + h3 + hsum - 576 * hQ_eq - 144 * (((S : ℝ) : ℂ) +
    (w0 * starRingEnd ℂ w0 + w1 * starRingEnd ℂ w1 + w2 * starRingEnd ℂ w2 + w3 * starRingEnd ℂ w3)) * hS_eq

/-! ### Part 3: Unconditional Global `L^4` Dual Smale Inequality for `n = 5` -/

set_option maxHeartbeats 600000 in
/-- **Unconditional Global `L^4` Dual Smale Inequality for `n = 5` (on `w : Fin 4 → ℂ`)**,
    with strict equality iff `∀ j, w j = w 0`. -/
theorem degree5_L4_global (w : Fin 4 → ℂ) (hw : ∀ j, w j ≠ 0) :
    1 ≤ phiL4 5 w ∧ (phiL4 5 w = 1 ↔ ∀ j : Fin 4, w j = w 0) := by
  have hw0 : w 0 ≠ 0 := hw 0
  have hw1 : w 1 ≠ 0 := hw 1
  have hw2 : w 2 ≠ 0 := hw 2
  have hw3 : w 3 ≠ 0 := hw 3
  set S : ℝ := ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2
  set Q : ℝ := ‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 + ‖w 3‖ ^ 4
  set q0 : ℝ := ‖(5 : ℂ) * dualSmaleQuotient 5 w 0‖ ^ 2
  set q1 : ℝ := ‖(5 : ℂ) * dualSmaleQuotient 5 w 1‖ ^ 2
  set q2 : ℝ := ‖(5 : ℂ) * dualSmaleQuotient 5 w 2‖ ^ 2
  set q3 : ℝ := ‖(5 : ℂ) * dualSmaleQuotient 5 w 3‖ ^ 2
  set L : ℝ := ‖w 0‖ ^ 2 * q0 + ‖w 1‖ ^ 2 * q1 + ‖w 2‖ ^ 2 * q2 + ‖w 3‖ ^ 2 * q3
  have hn0 : 0 < ‖w 0‖ := norm_pos_iff.mpr hw0
  have hn1 : 0 < ‖w 1‖ := norm_pos_iff.mpr hw1
  have hn2 : 0 < ‖w 2‖ := norm_pos_iff.mpr hw2
  have hn3 : 0 < ‖w 3‖ := norm_pos_iff.mpr hw3
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  -- Relate ‖A5‖^2 to 144 * ‖w j‖^2 * qj
  have hA0 : ‖A5 (w 0) (w 1) (w 2) (w 3)‖ ^ 2 = 144 * (‖w 0‖ ^ 2 * q0) := by
    dsimp only [q0]
    rw [five_mul_quotient_zero_eq_A5 w hw0, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 0‖ ≠ 0 := ne_of_gt hn0
    field_simp [hne]; ring
  have hA1 : ‖A5 (w 1) (w 2) (w 3) (w 0)‖ ^ 2 = 144 * (‖w 1‖ ^ 2 * q1) := by
    dsimp only [q1]
    rw [five_mul_quotient_one_eq_A5 w hw1, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 1‖ ≠ 0 := ne_of_gt hn1
    field_simp [hne]; ring
  have hA2 : ‖A5 (w 2) (w 3) (w 0) (w 1)‖ ^ 2 = 144 * (‖w 2‖ ^ 2 * q2) := by
    dsimp only [q2]
    rw [five_mul_quotient_two_eq_A5 w hw2, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 2‖ ≠ 0 := ne_of_gt hn2
    field_simp [hne]; ring
  have hA3 : ‖A5 (w 3) (w 0) (w 1) (w 2)‖ ^ 2 = 144 * (‖w 3‖ ^ 2 * q3) := by
    dsimp only [q3]
    rw [five_mul_quotient_three_eq_A5 w hw3, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    have hne : ‖w 3‖ ≠ 0 := ne_of_gt hn3
    field_simp [hne]; ring
  have hsos := G5_exact_sos hw0 hw1 hw2 hw3
  dsimp only at hsos
  have hsos_L : 144 * (2 * S * L - (4 * Q + S ^ 2)) =
      G5SosBlock (w 0) (w 1) (w 2) (w 3) + G5SosBlock (w 1) (w 2) (w 3) (w 0) +
      G5SosBlock (w 2) (w 3) (w 0) (w 1) + G5SosBlock (w 3) (w 0) (w 1) (w 2) := by
    have hsumA : ‖A5 (w 0) (w 1) (w 2) (w 3)‖ ^ 2 + ‖A5 (w 1) (w 2) (w 3) (w 0)‖ ^ 2 +
        ‖A5 (w 2) (w 3) (w 0) (w 1)‖ ^ 2 + ‖A5 (w 3) (w 0) (w 1) (w 2)‖ ^ 2 = 144 * L := by
      dsimp only [L]; rw [hA0, hA1, hA2, hA3]; ring
    rw [← hsos, hsumA]
    dsimp only [S, Q]
    ring
  have hc0 : 0 ≤ G5SosBlock (w 0) (w 1) (w 2) (w 3) := G5SosBlock_nonneg _ _ _ _
  have hc1 : 0 ≤ G5SosBlock (w 1) (w 2) (w 3) (w 0) := G5SosBlock_nonneg _ _ _ _
  have hc2 : 0 ≤ G5SosBlock (w 2) (w 3) (w 0) (w 1) := G5SosBlock_nonneg _ _ _ _
  have hc3 : 0 ≤ G5SosBlock (w 3) (w 0) (w 1) (w 2) := G5SosBlock_nonneg _ _ _ _
  have h2SL : 4 * Q + S ^ 2 ≤ 2 * S * L := by linarith
  -- AM-GM without square roots: (2 S L)^2 ≥ (4 Q + S^2)^2 = 16 S^2 Q + (4 Q - S^2)^2 ≥ 16 S^2 Q
  have h4QS_nn : 0 ≤ 4 * Q + S ^ 2 := by positivity
  have h4S2L2 : 4 * S ^ 2 * (4 * Q) ≤ 4 * S ^ 2 * L ^ 2 := by
    have hsq : (4 * Q + S ^ 2) ^ 2 ≤ (2 * S * L) ^ 2 := by
      have hdiff : (2 * S * L) ^ 2 - (4 * Q + S ^ 2) ^ 2 =
          (2 * S * L - (4 * Q + S ^ 2)) * (2 * S * L + (4 * Q + S ^ 2)) := by ring
      have hprod : 0 ≤ (2 * S * L - (4 * Q + S ^ 2)) * (2 * S * L + (4 * Q + S ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hamgm : (4 * Q + S ^ 2) ^ 2 - 16 * S ^ 2 * Q = (4 * Q - S ^ 2) ^ 2 := by ring
    have hsq_nn : 0 ≤ (4 * Q - S ^ 2) ^ 2 := sq_nonneg _
    have h4 : (2 * S * L) ^ 2 = 4 * S ^ 2 * L ^ 2 := by ring
    have h16 : 4 * S ^ 2 * (4 * Q) = 16 * S ^ 2 * Q := by ring
    linarith
  have hL2_ge : 4 * Q ≤ L ^ 2 :=
    le_of_mul_le_mul_left h4S2L2 (by positivity : 0 < 4 * S ^ 2)
  -- Cauchy-Schwarz: 4 * Q * phiL4 5 w = Q * (q0^2 + q1^2 + q2^2 + q3^2) ≥ L^2
  have hphi_eq : 4 * phiL4 5 w = q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 := by
    unfold phiL4
    rw [Fin.sum_univ_four]
    dsimp only [q0, q1, q2, q3]
    have h5 : ((5 : ℕ) : ℂ) = 5 := by norm_num
    rw [h5]
    norm_num
    ring
  have hCS : L ^ 2 ≤ Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by
    have hid_cs : Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) - L ^ 2 =
        (‖w 0‖ ^ 2 * q1 - ‖w 1‖ ^ 2 * q0) ^ 2 +
        (‖w 0‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q0) ^ 2 +
        (‖w 0‖ ^ 2 * q3 - ‖w 3‖ ^ 2 * q0) ^ 2 +
        (‖w 1‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q1) ^ 2 +
        (‖w 1‖ ^ 2 * q3 - ‖w 3‖ ^ 2 * q1) ^ 2 +
        (‖w 2‖ ^ 2 * q3 - ‖w 3‖ ^ 2 * q2) ^ 2 := by
      dsimp only [Q, L]; ring
    have hnn : 0 ≤ (‖w 0‖ ^ 2 * q1 - ‖w 1‖ ^ 2 * q0) ^ 2 +
        (‖w 0‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q0) ^ 2 +
        (‖w 0‖ ^ 2 * q3 - ‖w 3‖ ^ 2 * q0) ^ 2 +
        (‖w 1‖ ^ 2 * q2 - ‖w 2‖ ^ 2 * q1) ^ 2 +
        (‖w 1‖ ^ 2 * q3 - ‖w 3‖ ^ 2 * q1) ^ 2 +
        (‖w 2‖ ^ 2 * q3 - ‖w 3‖ ^ 2 * q2) ^ 2 := by positivity
    linarith
  have h4Q_phi : (4 * Q) * 1 ≤ (4 * Q) * phiL4 5 w := by
    calc (4 * Q) * 1 = 4 * Q := mul_one _
      _ ≤ L ^ 2 := hL2_ge
      _ ≤ Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := hCS
      _ = Q * (4 * phiL4 5 w) := by rw [hphi_eq]
      _ = (4 * Q) * phiL4 5 w := by ring
  have hge1 : 1 ≤ phiL4 5 w :=
    le_of_mul_le_mul_left h4Q_phi (by positivity : 0 < 4 * Q)
  refine ⟨hge1, ?_⟩
  constructor
  · intro heq
    have hL2_eq : L ^ 2 = 4 * Q := by
      have hle : L ^ 2 ≤ 4 * Q := by
        calc L ^ 2 ≤ Q * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := hCS
          _ = Q * (4 * phiL4 5 w) := by rw [hphi_eq]
          _ = 4 * Q := by rw [heq]; ring
      linarith
    have h2SL_eq : 2 * S * L = 4 * Q + S ^ 2 := by
      have hsq_eq : (2 * S * L) ^ 2 = 16 * S ^ 2 * Q := by
        calc (2 * S * L) ^ 2 = 4 * S ^ 2 * L ^ 2 := by ring
          _ = 4 * S ^ 2 * (4 * Q) := by rw [hL2_eq]
          _ = 16 * S ^ 2 * Q := by ring
      have hdiff : (2 * S * L) ^ 2 - (4 * Q + S ^ 2) ^ 2 =
          (2 * S * L - (4 * Q + S ^ 2)) * (2 * S * L + (4 * Q + S ^ 2)) := by ring
      have hprod_nn : 0 ≤ (2 * S * L - (4 * Q + S ^ 2)) * (2 * S * L + (4 * Q + S ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      have hamgm : (4 * Q + S ^ 2) ^ 2 - 16 * S ^ 2 * Q = (4 * Q - S ^ 2) ^ 2 := by ring
      have hsq_nn : 0 ≤ (4 * Q - S ^ 2) ^ 2 := sq_nonneg _
      have hprod0 : (2 * S * L - (4 * Q + S ^ 2)) * (2 * S * L + (4 * Q + S ^ 2)) = 0 := by linarith
      have h4QS_pos : 0 < 4 * Q + S ^ 2 := by positivity
      have hpos_sum : 2 * S * L + (4 * Q + S ^ 2) ≠ 0 := ne_of_gt (by linarith)
      have hsub0 : 2 * S * L - (4 * Q + S ^ 2) = 0 := (mul_eq_zero.mp hprod0).resolve_right hpos_sum
      linarith
    have hc0_eq : G5SosBlock (w 0) (w 1) (w 2) (w 3) = 0 := by linarith
    have hc1_eq : G5SosBlock (w 1) (w 2) (w 3) (w 0) = 0 := by linarith
    have hr0 := G5SosBlockRest_nonneg (w 0) (w 1) (w 2) (w 3)
    have hr1 := G5SosBlockRest_nonneg (w 1) (w 2) (w 3) (w 0)
    unfold G5SosBlock at hc0_eq hc1_eq
    have hn12 : ‖(w 1 - w 2) * starRingEnd ℂ (w 0)‖ ^ 2 = 0 := by
      have ha1 : 0 ≤ ‖(w 1 - w 2) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      have ha2 : 0 ≤ ‖(w 2 - w 3) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      have ha3 : 0 ≤ ‖(w 3 - w 1) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      linarith
    have hn23 : ‖(w 2 - w 3) * starRingEnd ℂ (w 0)‖ ^ 2 = 0 := by
      have ha1 : 0 ≤ ‖(w 1 - w 2) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      have ha2 : 0 ≤ ‖(w 2 - w 3) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      have ha3 : 0 ≤ ‖(w 3 - w 1) * starRingEnd ℂ (w 0)‖ ^ 2 := sq_nonneg _
      linarith
    have hn30 : ‖(w 3 - w 0) * starRingEnd ℂ (w 1)‖ ^ 2 = 0 := by
      have ha1 : 0 ≤ ‖(w 2 - w 3) * starRingEnd ℂ (w 1)‖ ^ 2 := sq_nonneg _
      have ha2 : 0 ≤ ‖(w 3 - w 0) * starRingEnd ℂ (w 1)‖ ^ 2 := sq_nonneg _
      have ha3 : 0 ≤ ‖(w 0 - w 2) * starRingEnd ℂ (w 1)‖ ^ 2 := sq_nonneg _
      linarith
    have hwb0 : starRingEnd ℂ (w 0) ≠ 0 := fun h => hw0 (by simpa using congrArg (starRingEnd ℂ) h)
    have hwb1 : starRingEnd ℂ (w 1) ≠ 0 := fun h => hw1 (by simpa using congrArg (starRingEnd ℂ) h)
    have h12 : w 1 = w 2 := sub_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn12))).resolve_right hwb0)
    have h23 : w 2 = w 3 := sub_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn23))).resolve_right hwb0)
    have h30 : w 3 = w 0 := sub_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn30))).resolve_right hwb1)
    intro j; fin_cases j
    · rfl
    · exact h12.trans (h23.trans h30)
    · exact h23.trans h30
    · exact h30
  · intro hall
    have h1 : w 1 = w 0 := hall 1
    have h2 : w 2 = w 0 := hall 2
    have h3 : w 3 = w 0 := hall 3
    have hA0_eq : A5 (w 0) (w 1) (w 2) (w 3) = 12 * w 0 := by
      unfold A5; rw [h1, h2, h3]; field_simp [hw0]; ring
    have hA1_eq : A5 (w 1) (w 2) (w 3) (w 0) = 12 * w 1 := by
      unfold A5; rw [h1, h2, h3]; field_simp [hw0]; ring
    have hA2_eq : A5 (w 2) (w 3) (w 0) (w 1) = 12 * w 2 := by
      unfold A5; rw [h1, h2, h3]; field_simp [hw0]; ring
    have hA3_eq : A5 (w 3) (w 0) (w 1) (w 2) = 12 * w 3 := by
      unfold A5; rw [h1, h2, h3]; field_simp [hw0]; ring
    have hq0_val : q0 = 1 := by
      dsimp only [q0]
      rw [five_mul_quotient_zero_eq_A5 w hw0, hA0_eq, div_self (mul_ne_zero (by norm_num) hw0)]
      norm_num
    have hq1_val : q1 = 1 := by
      dsimp only [q1]
      rw [five_mul_quotient_one_eq_A5 w hw1, hA1_eq, div_self (mul_ne_zero (by norm_num) hw1)]
      norm_num
    have hq2_val : q2 = 1 := by
      dsimp only [q2]
      rw [five_mul_quotient_two_eq_A5 w hw2, hA2_eq, div_self (mul_ne_zero (by norm_num) hw2)]
      norm_num
    have hq3_val : q3 = 1 := by
      dsimp only [q3]
      rw [five_mul_quotient_three_eq_A5 w hw3, hA3_eq, div_self (mul_ne_zero (by norm_num) hw3)]
      norm_num
    rw [hq0_val, hq1_val, hq2_val, hq3_val] at hphi_eq
    linarith

/-! ### Part 4: Literal `P : ℂ[X]` Lifted Theorem for All Complex Quintics -/

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global `L^4` Dual Smale for ALL Complex Quintics)**:
    For EVERY normalized quintic polynomial `P : ℂ[X]` (`P.natDegree = 5`, `P(0) = 0`, `P'(0) = 1`):
      1. `1 ≤ polyPhiLp 5 4 P`, and
      2. equality `polyPhiLp 5 4 P = 1` holds if and only if `P` is an extremal quintic
         `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z)^5) / (5 * c)`. -/
theorem degree5_L4_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 5)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 5 4 P ∧
      (polyPhiLp 5 4 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 5) / (5 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 5) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiLp_eq_phiLp (n := 5) 4 P w hw hP hroots, phiLp_four_eq_phiL4]
  have hmain := degree5_L4_global w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · intro hall
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 4 => w 0 := funext hall
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 5) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hPeq : polyFromInvCrits 5 w = polyFromInvCrits 5 (fun _ => c) := by
      rw [← hP]
      apply Polynomial.funext
      intro z
      rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 5) (by omega) c hc z).symm
    have hderiv : derivative (polyFromInvCrits 5 w) = derivative (polyFromInvCrits 5 (fun _ => c)) :=
      congrArg derivative hPeq
    have hroot : ∀ j : Fin 4, w j = c := by
      intro j
      have hr : (derivative (polyFromInvCrits 5 (fun _ => c))).eval (w j)⁻¹ = 0 := by
        rw [← hderiv]
        exact is_critical_point_inv (n := 5) (by omega) w j (hw j)
      have hev : (derivative (polyFromInvCrits 5 (fun _ => c))).eval (w j)⁻¹ = (1 - c * (w j)⁻¹) ^ 4 := by
        rw [derivative_polyFromInvCrits]
        have h1 : (∑ m ∈ Finset.range 5, C ((-1 : ℂ) ^ m * elemSym 4 (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
            ∑ m ∈ Finset.range 5, (-1 : ℂ) ^ m * elemSym 4 (fun _ => c) m * ((w j)⁻¹) ^ m := by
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
    intro j
    rw [hroot j, hroot 0]

end DualSmaleLp
