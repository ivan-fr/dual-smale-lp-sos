/-
  DualSmaleLp/Degree6UnweightedL2Global.lean

  **Unconditional Pure Algebraic Sum-of-Squares Proof of the Full UNWEIGHTED `L^2`
  Dual Smale Conjecture in Degree 6** (`Φ_{6,2}(P) ≥ 1` for EVERY complex sextic `P : ℂ[X]`),
  with strict uniqueness of the extremal sextic `P_6(z) = (1 - (1 - c*z)^6) / (6*c)`.

  Key algebraic discovery:
  1. In critical-point coordinates `ζ_j = (w_j)⁻¹`, the denominator `e_5(ζ) = ∏_k ζ_k`
     is COMMON to every quotient `6 * Q_j(w)`:
       `10 * e_5(ζ) * (6 * Q_j(w)) = R6Zeta ζ j`,
     where `R6Zeta ζ j = 50 e_5 - 20 e_4 ζ_j + 10 e_3 ζ_j^2 - 5 e_2 ζ_j^3 + 2 e_1 ζ_j^4`
     is homogeneous of degree 5. Thus unweighted `Φ_{6,2}(w) ≥ 1` is equivalent to the
     bidegree-`(5,5)` `S_5`-invariant polynomial inequality
       `U6Zeta ζ := ∑_j ‖R6Zeta ζ j‖^2 - 500 ‖e_5(ζ)‖^2 ≥ 0`.
  2. While `U6Zeta` is strictly nonnegative outside the diagonal (and non-SOS at bidegree `(5,5)`
     with exact SOS maximum `c_max ≈ 0.900449`), multiplying by the strictly positive Quillen-Reznick
     multiplier `p11Zeta ζ = ∑_j ‖ζ_j‖^2` yields an EXACT bidegree-`(6,6)` Hermitian Sum-of-Squares
     identity across 12 `S_5`-isotypic blocks in sectors `(5,1), (4,2), (3,3)` and irreps
     `(5), (4,1), (3,2), (3,1,1)`, with an explicit uniqueness floor `WuniqZeta ζ`:
       `2400 * D * p11Zeta ζ * U6Zeta ζ = D * WuniqZeta ζ + ∑_{b=0}^{11} blockForm (Q0_b + Δ_b) v_b ζ ≥ 0`.
  3. All 12 blocks and 7 sector-partition contractions are kernel-verified modularly under
     `DualSmaleLp.Degree6UnweightedL2.*` (keeping peak memory well under 9 GB per module) and
     assembled here via the exact 333-orbit integer identity `master_vec_eq`.
  4. Every computational identity is verified purely in the Lean 4 kernel (`rfl` / `decide +kernel`,
     pure kernel reduction, zero external trust, strictly `[propext, Classical.choice, Quot.sound]`).
-/

import DualSmaleLp.Degree6UnweightedL2.Core
import DualSmaleLp.Degree6UnweightedL2.Sec51Q0
import DualSmaleLp.Degree6UnweightedL2.Sec42Q0A
import DualSmaleLp.Degree6UnweightedL2.Sec42Q0B
import DualSmaleLp.Degree6UnweightedL2.Sec42Q0C
import DualSmaleLp.Degree6UnweightedL2.Sec33Q0A
import DualSmaleLp.Degree6UnweightedL2.Sec33Q0B
import DualSmaleLp.Degree6UnweightedL2.Sec33Q0C

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

open U6L2

private def masterQ0Vecs : List (List ℤ) := [q0Vec_51, q0Vec_42A, q0Vec_42B, q0Vec_42C, q0Vec_33A, q0Vec_33B, q0Vec_33C]
private def masterDelVecs : List (List ℤ) := [delVec_51_41, delVec_51_32, delVec_42_41_a, delVec_42_41_b, delVec_42_32_a, delVec_42_32_b, delVec_42_311, delVec_33_41_a, delVec_33_41_b, delVec_33_32_a, delVec_33_32_b, delVec_33_311]

private lemma master_vec_eq :
    checkMasterVecEqList certD certMlcm lhsVec masterQ0Vecs masterDelVecs = true := by
  decide +kernel

private lemma rhs_total_re_nonneg (ζ : Fin 5 → ℂ) :
    0 ≤ ((certMlcm : ℂ) * (masterQ0Vecs.map (fun v => evalOrbVec orbReps9 v ζ)).sum +
      (24 : ℂ) * (masterDelVecs.map (fun v => evalOrbVec orbReps9 v ζ)).sum).re := by
  have h1 := sec51q0_rhs_nonneg ζ
  have h2 := sec42q0a_rhs_nonneg ζ
  have h3 := sec42q0b_rhs_nonneg ζ
  have h4 := sec42q0c_rhs_nonneg ζ
  have h5 := sec33q0a_rhs_nonneg ζ
  have h6 := sec33q0b_rhs_nonneg ζ
  have h7 := sec33q0c_rhs_nonneg ζ
  have hsum :
      (certMlcm : ℂ) * (masterQ0Vecs.map (fun v => evalOrbVec orbReps9 v ζ)).sum +
      (24 : ℂ) * (masterDelVecs.map (fun v => evalOrbVec orbReps9 v ζ)).sum =
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_51 ζ + (24 : ℂ) * (evalOrbVec orbReps9 delVec_51_41 ζ + evalOrbVec orbReps9 delVec_51_32 ζ)) +
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_42A ζ + (24 : ℂ) * ((evalOrbVec orbReps9 delVec_42_41_a ζ + evalOrbVec orbReps9 delVec_42_41_b ζ))) +
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_42B ζ + (24 : ℂ) * ((evalOrbVec orbReps9 delVec_42_32_a ζ + evalOrbVec orbReps9 delVec_42_32_b ζ))) +
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_42C ζ + (24 : ℂ) * (evalOrbVec orbReps9 delVec_42_311 ζ)) +
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_33A ζ + (24 : ℂ) * ((evalOrbVec orbReps9 delVec_33_41_a ζ + evalOrbVec orbReps9 delVec_33_41_b ζ))) +
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_33B ζ + (24 : ℂ) * ((evalOrbVec orbReps9 delVec_33_32_a ζ + evalOrbVec orbReps9 delVec_33_32_b ζ))) +
      ((certMlcm : ℂ) * evalOrbVec orbReps9 q0Vec_33C ζ + (24 : ℂ) * (evalOrbVec orbReps9 delVec_33_311 ζ)) := by
    simp only [masterQ0Vecs, masterDelVecs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [hsum]
  simp only [Complex.add_re] at h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith

private theorem master_unweighted_u6_ineq (ζ : Fin 5 → ℂ) :
    WuniqZeta ζ ≤ 2400 * p11Zeta ζ * U6Zeta ζ :=
  master_ineq_of_vec_eq_list orbReps9 certD certMlcm certD_pos certMlcm_pos lhsVec
    masterQ0Vecs masterDelVecs master_vec_eq
    (eval_checkLHSKron orbOracle9 orbReps9 lhsVec lhsVec_ok) rhs_total_re_nonneg ζ

/-- **Global Unweighted `L^2` Dual Smale Theorem in Degree 6 (inverse critical points)**:
    For every `w : Fin 5 → ℂ` with all `w j ≠ 0`, `1 ≤ Φ_{6,2}(w)`, with equality
    if and only if all five critical points coincide (`w i = w j`). -/
theorem degree6_unweighted_L2_global (w : Fin 5 → ℂ) (hw : ∀ j : Fin 5, w j ≠ 0) :
    1 ≤ phiL2 6 w ∧ (phiL2 6 w = 1 ↔ ∀ i j : Fin 5, w i = w j) :=
  degree6_unweighted_L2_global_of_master master_unweighted_u6_ineq w hw

/-- **Global Unweighted `L^2` Dual Smale Theorem in Degree 6 (literal `P : ℂ[X]`)**:
    For every degree-6 polynomial `P : ℂ[X]` with `P(0) = 0` and `P'(0) = 1`,
    `1 ≤ polyPhiLp 6 2 P`, with equality if and only if `P` is a nonzero scaling of
    the extremal polynomial `P_6(z) = (1 - (1 - z)^6) / 6`. -/
theorem degree6_unweighted_L2_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 6) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 6 2 P ∧
      (polyPhiLp 6 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)) :=
  degree6_unweighted_L2_global_poly_of_master master_unweighted_u6_ineq P hdeg hP0 hP'0

end DualSmaleLp
