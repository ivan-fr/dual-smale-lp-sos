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
     identity (across 12 `S_5`-isotypic blocks in sectors `(5,1), (4,2), (3,3)` and irreps
     `(5), (4,1), (3,2), (3,1,1)`), with an explicit uniqueness floor `WuniqZeta ζ`:
       `2400 * D * p11Zeta ζ * U6Zeta ζ = D * WuniqZeta ζ + ∑_{b=0}^{11} blockForm (Q0_b + Δ_b) v_b ζ ≥ 0`.
  3. Each of the 12 Gram matrices `Q0_b + Δ_b` is certified strictly positive definite by an
     exact integer Cholesky remainder `E_b = S_b^2 * Q0_b - L_b * L_b^T` satisfying strict
     Gershgorin diagonal dominance absorbing the exact rational pivot bounds `|Δ_b| ≤ Bnd_b`.
  4. Every computational identity is verified purely in the Lean 4 kernel (`rfl` / `decide`,
     pure kernel reduction, zero external trust, strictly `[propext, Classical.choice, Quot.sound]`).
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Critical-Point Coordinates (`ζ_j = (w_j)⁻¹`) and Unweighted `L^2` Bridge -/

/-- Degree-5 homogeneous cleared sextic numerator `R6Zeta ζ j = 10 * e_5(ζ) * (6 * Q_j(ζ⁻¹))`. -/
noncomputable def R6Zeta (ζ : Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  50 * elemSym 5 ζ 5 - 20 * elemSym 5 ζ 4 * ζ j + 10 * elemSym 5 ζ 3 * ζ j ^ 2 -
    5 * elemSym 5 ζ 2 * ζ j ^ 3 + 2 * elemSym 5 ζ 1 * ζ j ^ 4

/-- Unweighted cleared sextic excess `U6Zeta ζ = ∑_j ‖R6Zeta ζ j‖^2 - 500 ‖e_5(ζ)‖^2`. -/
noncomputable def U6Zeta (ζ : Fin 5 → ℂ) : ℝ :=
  (∑ j : Fin 5, ‖R6Zeta ζ j‖ ^ 2) - 500 * ‖elemSym 5 ζ 5‖ ^ 2

/-- Quillen-Reznick multiplier `p11Zeta ζ = ∑_j ‖ζ_j‖^2`. -/
noncomputable def p11Zeta (ζ : Fin 5 → ℂ) : ℝ :=
  ∑ j : Fin 5, ‖ζ j‖ ^ 2

namespace U6L2

/-- Explicit `S_5`-invariant uniqueness floor of bidegree `(6,6)` vanishing iff `ζ_0 = ... = ζ_4`
    (for nonzero `ζ`). -/
noncomputable def WuniqZeta (ζ : Fin 5 → ℂ) : ℝ :=
  ∑ π : Equiv.Perm (Fin 5),
    (‖(ζ (π 0) - ζ (π 1)) * ζ (π 0) ^ 2 * (starRingEnd ℂ (ζ (π 0))) ^ 2 * starRingEnd ℂ (ζ (π 1))‖ ^ 2 +
     ‖(starRingEnd ℂ (ζ (π 0)) - starRingEnd ℂ (ζ (π 1))) * (starRingEnd ℂ (ζ (π 0))) ^ 2 *
        ζ (π 0) ^ 2 * ζ (π 1)‖ ^ 2)

set_option maxHeartbeats 800000 in
/-- Exact cleared identity `10 * e_5(w⁻¹) * (6 * Q_j(w)) = R6Zeta (w⁻¹) j`. -/
theorem ten_mul_e5_mul_six_quotient (w : Fin 5 → ℂ) (hw : ∀ k : Fin 5, w k ≠ 0) (j : Fin 5) :
    10 * elemSym 5 (fun k => (w k)⁻¹) 5 * ((6 : ℂ) * dualSmaleQuotient 6 w j) =
      R6Zeta (fun k => (w k)⁻¹) j := by
  have h0 : w 0 ≠ 0 := hw 0
  have h1 : w 1 ≠ 0 := hw 1
  have h2 : w 2 ≠ 0 := hw 2
  have h3 : w 3 ≠ 0 := hw 3
  have h4 : w 4 ≠ 0 := hw 4
  unfold dualSmaleQuotient R6Zeta
  fin_cases j
  · simp [Finset.sum_range_succ, elemSym]; field_simp [h0, h1, h2, h3, h4]; ring
  · simp [Finset.sum_range_succ, elemSym]; field_simp [h0, h1, h2, h3, h4]; ring
  · simp [Finset.sum_range_succ, elemSym]; field_simp [h0, h1, h2, h3, h4]; ring
  · simp [Finset.sum_range_succ, elemSym]; field_simp [h0, h1, h2, h3, h4]; ring
  · simp [Finset.sum_range_succ, elemSym]; field_simp [h0, h1, h2, h3, h4]; ring

lemma elemSym5_five_eq_prod (ζ : Fin 5 → ℂ) :
    elemSym 5 ζ 5 = ζ 0 * ζ 1 * ζ 2 * ζ 3 * ζ 4 := by
  simp [elemSym]; ring

lemma phiL2_deg6_mul_cleared (w : Fin 5 → ℂ) (hw : ∀ k : Fin 5, w k ≠ 0) :
    500 * p11Zeta (fun k => (w k)⁻¹) * ‖elemSym 5 (fun k => (w k)⁻¹) 5‖ ^ 2 * (phiL2 6 w - 1) =
      p11Zeta (fun k => (w k)⁻¹) * U6Zeta (fun k => (w k)⁻¹) := by
  set ζ : Fin 5 → ℂ := fun k => (w k)⁻¹
  have hsum : ∑ j : Fin 5, ‖R6Zeta ζ j‖ ^ 2 =
      100 * ‖elemSym 5 ζ 5‖ ^ 2 * ∑ j : Fin 5, ‖((6 : ℕ) : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ten_mul_e5_mul_six_quotient w hw j]
    have h6 : ((6 : ℕ) : ℂ) = (6 : ℂ) := by norm_num
    rw [h6, norm_mul, norm_mul, mul_pow, mul_pow]
    dsimp only [ζ]; norm_num
  unfold U6Zeta phiL2
  rw [hsum]
  norm_num; ring

lemma WuniqZeta_nonneg (ζ : Fin 5 → ℂ) : 0 ≤ WuniqZeta ζ := by
  unfold WuniqZeta
  apply Finset.sum_nonneg
  intro π _
  positivity

lemma WuniqZeta_eq_zero_implies_const (ζ : Fin 5 → ℂ) (hζ : ∀ k : Fin 5, ζ k ≠ 0)
    (h0 : WuniqZeta ζ = 0) : ∀ i j : Fin 5, ζ i = ζ j := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · -- Pick a permutation π with π 0 = i and π 1 = j
    have hterm_zero : ∀ π : Equiv.Perm (Fin 5),
        ‖(ζ (π 0) - ζ (π 1)) * ζ (π 0) ^ 2 * (starRingEnd ℂ (ζ (π 0))) ^ 2 * starRingEnd ℂ (ζ (π 1))‖ ^ 2 +
        ‖(starRingEnd ℂ (ζ (π 0)) - starRingEnd ℂ (ζ (π 1))) * (starRingEnd ℂ (ζ (π 0))) ^ 2 *
          ζ (π 0) ^ 2 * ζ (π 1)‖ ^ 2 = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun π _ => by positivity)).mp h0
      intro π; exact hall π (Finset.mem_univ π)
    -- Construct π : Equiv.Perm (Fin 5) sending 0 ↦ i and 1 ↦ j
    have hex : ∃ π : Equiv.Perm (Fin 5), π 0 = i ∧ π 1 = j := by
      let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 i
      have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
      have hσ1_ne : σ 1 ≠ i := by
        intro heq
        have : (1 : Fin 5) = 0 := σ.injective (heq.trans hσ0.symm)
        exact absurd this (by decide)
      let τ : Equiv.Perm (Fin 5) := Equiv.swap (σ 1) j
      refine ⟨σ.trans τ, ?_, ?_⟩
      · simp only [Equiv.trans_apply, hσ0]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hσ1_ne) hij
      · simp only [Equiv.trans_apply]
        exact Equiv.swap_apply_left (σ 1) j
    obtain ⟨π, hπ0, hπ1⟩ := hex
    have hπ := hterm_zero π
    have hsq1 : ‖(ζ (π 0) - ζ (π 1)) * ζ (π 0) ^ 2 * (starRingEnd ℂ (ζ (π 0))) ^ 2 *
        starRingEnd ℂ (ζ (π 1))‖ ^ 2 = 0 := by
      have h2 : 0 ≤ ‖(starRingEnd ℂ (ζ (π 0)) - starRingEnd ℂ (ζ (π 1))) *
          (starRingEnd ℂ (ζ (π 0))) ^ 2 * ζ (π 0) ^ 2 * ζ (π 1)‖ ^ 2 := sq_nonneg _
      have h1 : 0 ≤ ‖(ζ (π 0) - ζ (π 1)) * ζ (π 0) ^ 2 * (starRingEnd ℂ (ζ (π 0))) ^ 2 *
          starRingEnd ℂ (ζ (π 1))‖ ^ 2 := sq_nonneg _
      linarith
    rw [hπ0, hπ1] at hsq1
    have hmul0 : (ζ i - ζ j) * ζ i ^ 2 * (starRingEnd ℂ (ζ i)) ^ 2 * starRingEnd ℂ (ζ j) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
    have hzi : ζ i ≠ 0 := hζ i
    have hzj : ζ j ≠ 0 := hζ j
    have hci : starRingEnd ℂ (ζ i) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hzi
    have hcj : starRingEnd ℂ (ζ j) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hzj
    have hdiff : ζ i - ζ j = 0 := by
      rcases mul_eq_zero.mp hmul0 with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · rcases mul_eq_zero.mp h2 with hsub | hsq
          · exact hsub
          · exact absurd (eq_zero_of_pow_eq_zero hsq) hzi
        · exact absurd (eq_zero_of_pow_eq_zero h3) hci
      · exact absurd h4 hcj
    exact sub_eq_zero.mp hdiff

/-! ### Part 2: Pure Computable Monomials, Permutations, Orbit Sums, and Bit-Path Trees -/

/-- Monomial `∏_{k=0}^4 ζ_k^{a_k} * conj(ζ_k)^{b_k}` encoded by 10 small exponents. -/
structure Mon5 where
  a0 : ℕ
  b0 : ℕ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  a3 : ℕ
  b3 : ℕ
  a4 : ℕ
  b4 : ℕ
deriving DecidableEq

def Mon5.conj (m : Mon5) : Mon5 :=
  ⟨m.b0, m.a0, m.b1, m.a1, m.b2, m.a2, m.b3, m.a3, m.b4, m.a4⟩

def Mon5.prod (m1 m2 : Mon5) : Mon5 :=
  ⟨m1.a0 + m2.b0, m1.b0 + m2.a0,
   m1.a1 + m2.b1, m1.b1 + m2.a1,
   m1.a2 + m2.b2, m1.b2 + m2.a2,
   m1.a3 + m2.b3, m1.b3 + m2.a3,
   m1.a4 + m2.b4, m1.b4 + m2.a4⟩

noncomputable def evalMon5 (m : Mon5) (ζ : Fin 5 → ℂ) : ℂ :=
  (ζ 0 ^ m.a0 * starRingEnd ℂ (ζ 0) ^ m.b0) *
  (ζ 1 ^ m.a1 * starRingEnd ℂ (ζ 1) ^ m.b1) *
  (ζ 2 ^ m.a2 * starRingEnd ℂ (ζ 2) ^ m.b2) *
  (ζ 3 ^ m.a3 * starRingEnd ℂ (ζ 3) ^ m.b3) *
  (ζ 4 ^ m.a4 * starRingEnd ℂ (ζ 4) ^ m.b4)

lemma evalMon5_conj_arg (m : Mon5) (ζ : Fin 5 → ℂ) :
    evalMon5 m (fun k => starRingEnd ℂ (ζ k)) = evalMon5 m.conj ζ := by
  unfold evalMon5 Mon5.conj
  simp only [starRingEnd_self_apply]
  ring

lemma starRingEnd_evalMon5 (m : Mon5) (ζ : Fin 5 → ℂ) :
    starRingEnd ℂ (evalMon5 m ζ) = evalMon5 m.conj ζ := by
  unfold evalMon5 Mon5.conj
  simp only [map_mul, map_pow, starRingEnd_self_apply]
  ring

lemma evalMon5_mul_conj (m1 m2 : Mon5) (ζ : Fin 5 → ℂ) :
    evalMon5 m1 ζ * starRingEnd ℂ (evalMon5 m2 ζ) = evalMon5 (Mon5.prod m1 m2) ζ := by
  rw [starRingEnd_evalMon5]
  unfold evalMon5 Mon5.prod Mon5.conj
  simp only [pow_add]
  ring

noncomputable def orbSum (m : Mon5) (ζ : Fin 5 → ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin 5), evalMon5 m (fun k => ζ (π k))

noncomputable def orbPairSum (m : Mon5) (ζ : Fin 5 → ℂ) : ℂ :=
  orbSum m ζ + orbSum m.conj ζ

lemma orbPairSum_conj (m : Mon5) (ζ : Fin 5 → ℂ) :
    orbPairSum m.conj ζ = orbPairSum m ζ := by
  unfold orbPairSum
  have hcc : m.conj.conj = m := by cases m; rfl
  rw [hcc, add_comm]

/-- Computable permutation of `Fin 5` given by its images of `0, 1, 2, 3, 4`. -/
structure Perm5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
deriving DecidableEq

def Perm5.fn (p : Perm5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3
  | ⟨4, _⟩ => p.p4

def Perm5.isValid (p : Perm5) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p0 != p.p3 && p.p0 != p.p4 &&
  p.p1 != p.p2 && p.p1 != p.p3 && p.p1 != p.p4 &&
  p.p2 != p.p3 && p.p2 != p.p4 && p.p3 != p.p4

lemma Perm5.fn_injective (p : Perm5) (hp : p.isValid = true) : Function.Injective p.fn := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [Perm5.fn] at hij ⊢ <;>
    (simp [Perm5.isValid, Bool.and_eq_true, bne_iff_ne] at hp; tauto)

noncomputable def Perm5.toEquiv (p : Perm5) (hp : p.isValid = true) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective p.fn ((Finite.injective_iff_bijective).mp (p.fn_injective hp))

def Mon5.slot (m : Mon5) : Fin 5 → ℕ × ℕ
  | ⟨0, _⟩ => (m.a0, m.b0)
  | ⟨1, _⟩ => (m.a1, m.b1)
  | ⟨2, _⟩ => (m.a2, m.b2)
  | ⟨3, _⟩ => (m.a3, m.b3)
  | ⟨4, _⟩ => (m.a4, m.b4)

/-- Right-pulled permutation action `(permMon p m)` has slot `k` equal to slot `p.fn k` of `m`. -/
def permMon (p : Perm5) : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    let m : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    let s0 := m.slot p.p0
    let s1 := m.slot p.p1
    let s2 := m.slot p.p2
    let s3 := m.slot p.p3
    let s4 := m.slot p.p4
    ⟨s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2⟩

lemma evalMon5_eq_prod (m : Mon5) (ζ : Fin 5 → ℂ) :
    evalMon5 m ζ = ∏ k : Fin 5, (ζ k ^ (m.slot k).1 * starRingEnd ℂ (ζ k) ^ (m.slot k).2) := by
  rw [Fin.prod_univ_five]
  unfold evalMon5 Mon5.slot
  ring

lemma permMon_slot (p : Perm5) (m : Mon5) (k : Fin 5) :
    (permMon p m).slot k = m.slot (p.fn k) := by
  fin_cases k <;> rfl

lemma conj_slot (m : Mon5) (k : Fin 5) :
    m.conj.slot k = ((m.slot k).2, (m.slot k).1) := by
  fin_cases k <;> rfl

lemma evalMon5_permMon (p : Perm5) (hp : p.isValid = true) (m : Mon5) (ζ : Fin 5 → ℂ) :
    evalMon5 (permMon p m) ζ = evalMon5 m (fun k => ζ ((p.toEquiv hp).symm k)) := by
  rw [evalMon5_eq_prod, evalMon5_eq_prod]
  let e := p.toEquiv hp
  have hcomp : (∏ k : Fin 5, ζ (e.symm (e k)) ^ (m.slot (e k)).1 *
      starRingEnd ℂ (ζ (e.symm (e k))) ^ (m.slot (e k)).2) =
      ∏ k : Fin 5, ζ (e.symm k) ^ (m.slot k).1 *
        starRingEnd ℂ (ζ (e.symm k)) ^ (m.slot k).2 :=
    Equiv.prod_comp e (fun k => ζ (e.symm k) ^ (m.slot k).1 *
      starRingEnd ℂ (ζ (e.symm k)) ^ (m.slot k).2)
  rw [← hcomp]
  apply Finset.prod_congr rfl
  intro k _
  have hek : e k = p.fn k := Equiv.ofBijective_apply _ _ k
  have hsym : e.symm (e k) = k := e.symm_apply_apply k
  rw [hsym, hek, permMon_slot]

lemma orbSum_permMon (p : Perm5) (hp : p.isValid = true) (m : Mon5) (ζ : Fin 5 → ℂ) :
    orbSum (permMon p m) ζ = orbSum m ζ := by
  unfold orbSum
  let e := p.toEquiv hp
  have hstep : ∀ π : Equiv.Perm (Fin 5),
      evalMon5 (permMon p m) (fun k => ζ (π k)) = evalMon5 m (fun k => ζ ((π * e.symm) k)) := by
    intro π
    rw [evalMon5_permMon p hp m (fun k => ζ (π k))]
    rfl
  simp_rw [hstep]
  exact Equiv.sum_comp (Equiv.mulRight e.symm) (fun π => evalMon5 m (fun k => ζ (π k)))

lemma permMon_conj (p : Perm5) (m : Mon5) :
    (permMon p m).conj = permMon p m.conj := by
  unfold permMon
  dsimp only
  rw [conj_slot, conj_slot, conj_slot, conj_slot, conj_slot]
  rfl

lemma orbPairSum_permMon (p : Perm5) (hp : p.isValid = true) (m : Mon5) (ζ : Fin 5 → ℂ) :
    orbPairSum (permMon p m) ζ = orbPairSum m ζ := by
  unfold orbPairSum
  rw [permMon_conj, orbSum_permMon p hp m ζ, orbSum_permMon p hp m.conj ζ]

/-! ### Part 3: 9-Comparator Sorting Network & Canonical Orbit Key -/

def slotLe (a1 b1 a2 b2 : ℕ) : Bool :=
  a1 < a2 || (a1 == a2 && b1 ≤ b2)

def swap01 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a0 b0 a1 b1 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a1, b1, a0, b0, a2, b2, a3, b3, a4, b4⟩
def swap34 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a3 b3 a4 b4 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a0, b0, a1, b1, a2, b2, a4, b4, a3, b3⟩
def swap24 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a2 b2 a4 b4 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a0, b0, a1, b1, a4, b4, a3, b3, a2, b2⟩
def swap23 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a2 b2 a3 b3 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a0, b0, a1, b1, a3, b3, a2, b2, a4, b4⟩
def swap03 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a0 b0 a3 b3 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a3, b3, a1, b1, a2, b2, a0, b0, a4, b4⟩
def swap02 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a0 b0 a2 b2 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a2, b2, a1, b1, a0, b0, a3, b3, a4, b4⟩
def swap14 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a1 b1 a4 b4 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a0, b0, a4, b4, a2, b2, a3, b3, a1, b1⟩
def swap13 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a1 b1 a3 b3 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a0, b0, a3, b3, a2, b2, a1, b1, a4, b4⟩
def swap12 : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    if slotLe a1 b1 a2 b2 then ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
    else ⟨a0, b0, a2, b2, a1, b1, a3, b3, a4, b4⟩

def sort5Mon (m : Mon5) : Mon5 :=
  swap12 (swap13 (swap14 (swap02 (swap03 (swap23 (swap24 (swap34 (swap01 m))))))))

def monLe : Mon5 → Mon5 → Bool
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩, ⟨c0, d0, c1, d1, c2, d2, c3, d3, c4, d4⟩ =>
    if a0 != c0 then a0 < c0 else
    if b0 != d0 then b0 < d0 else
    if a1 != c1 then a1 < c1 else
    if b1 != d1 then b1 < d1 else
    if a2 != c2 then a2 < c2 else
    if b2 != d2 then b2 < d2 else
    if a3 != c3 then a3 < c3 else
    if b3 != d3 then b3 < d3 else
    if a4 != c4 then a4 < c4 else
    b4 ≤ d4

def canonPair : Mon5 → Mon5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    match sort5Mon ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩,
          sort5Mon ⟨b0, a0, b1, a1, b2, a2, b3, a3, b4, a4⟩ with
    | ⟨x0, y0, x1, y1, x2, y2, x3, y3, x4, y4⟩, ⟨u0, v0, u1, v1, u2, v2, u3, v3, u4, v4⟩ =>
      if monLe ⟨x0, y0, x1, y1, x2, y2, x3, y3, x4, y4⟩ ⟨u0, v0, u1, v1, u2, v2, u3, v3, u4, v4⟩
      then ⟨x0, y0, x1, y1, x2, y2, x3, y3, x4, y4⟩
      else ⟨u0, v0, u1, v1, u2, v2, u3, v3, u4, v4⟩

lemma orbPairSum_swap01 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap01 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap01; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨1, 0, 2, 3, 4⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap34 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap34 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap34; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨0, 1, 2, 4, 3⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap24 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap24 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap24; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨0, 1, 4, 3, 2⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap23 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap23 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap23; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨0, 1, 3, 2, 4⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap03 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap03 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap03; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨3, 1, 2, 0, 4⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap02 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap02 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap02; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨2, 1, 0, 3, 4⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap14 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap14 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap14; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨0, 4, 2, 3, 1⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap13 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap13 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap13; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨0, 3, 2, 1, 4⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ
lemma orbPairSum_swap12 (m : Mon5) (ζ : Fin 5 → ℂ) : orbPairSum (swap12 m) ζ = orbPairSum m ζ := by
  cases m with | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
  unfold swap12; dsimp only; split_ifs
  · rfl
  · exact orbPairSum_permMon ⟨0, 2, 1, 3, 4⟩ rfl ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ

lemma orbPairSum_sort5Mon (m : Mon5) (ζ : Fin 5 → ℂ) :
    orbPairSum (sort5Mon m) ζ = orbPairSum m ζ := by
  unfold sort5Mon
  rw [orbPairSum_swap12, orbPairSum_swap13, orbPairSum_swap14, orbPairSum_swap02,
      orbPairSum_swap03, orbPairSum_swap23, orbPairSum_swap24, orbPairSum_swap34, orbPairSum_swap01]

lemma orbPairSum_canonPair (m : Mon5) (ζ : Fin 5 → ℂ) :
    orbPairSum (canonPair m) ζ = orbPairSum m ζ := by
  cases m with
  | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
    unfold canonPair
    dsimp only
    cases h1 : sort5Mon ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ with
    | mk x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 =>
      cases h2 : sort5Mon ⟨b0, a0, b1, a1, b2, a2, b3, a3, b4, a4⟩ with
      | mk u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 =>
        dsimp only
        split_ifs
        · rw [← h1, orbPairSum_sort5Mon]
        · rw [← h2, orbPairSum_sort5Mon]
          exact orbPairSum_conj ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ ζ

/-! ### Part 4: Sparse Polynomials, Young Adjointness, and Gershgorin PSD Soundness -/

abbrev SPoly := List (ℤ × Mon5)

noncomputable def evalSPoly (f : SPoly) (ζ : Fin 5 → ℂ) : ℂ :=
  (f.map (fun t => (t.1 : ℂ) * evalMon5 t.2 ζ)).sum

lemma evalSPoly_nil (ζ : Fin 5 → ℂ) : evalSPoly [] ζ = 0 := rfl

lemma evalSPoly_cons (c : ℤ) (m : Mon5) (f : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly ((c, m) :: f) ζ = (c : ℂ) * evalMon5 m ζ + evalSPoly f ζ := rfl

lemma evalSPoly_append (f g : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly (f ++ g) ζ = evalSPoly f ζ + evalSPoly g ζ := by
  unfold evalSPoly
  rw [List.map_append, List.sum_append]

noncomputable def pairInner (f g : SPoly) (ζ : Fin 5 → ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin 5),
    (evalSPoly f (fun k => ζ (π k)) * starRingEnd ℂ (evalSPoly g (fun k => ζ (π k))) +
     evalSPoly f (fun k => starRingEnd ℂ (ζ (π k))) *
       starRingEnd ℂ (evalSPoly g (fun k => starRingEnd ℂ (ζ (π k)))))

/-- Gershgorin diagonal dominance + integer Cholesky PSD soundness theorem for any dimension `d`. -/
theorem hermitian_form_nonneg_of_cholesky_dd {d : ℕ}
    (Q0 L : Fin d → Fin d → ℤ) (Delta : Fin d → Fin d → ℚ) (Bnd : Fin d → Fin d → ℕ)
    (S : ℕ) (hS : 0 < S)
    (hQ0_sym : ∀ i j, Q0 i j = Q0 j i)
    (hDelta_sym : ∀ i j, Delta i j = Delta j i)
    (hDelta_bnd : ∀ i j, |(Delta i j : ℝ)| ≤ (Bnd i j : ℝ))
    (hDD : ∀ i : Fin d,
      ((S : ℤ) ^ 2 * Q0 i i - ∑ k : Fin d, L i k * L i k) -
        ∑ j ∈ Finset.univ.erase i,
          |((S : ℤ) ^ 2 * Q0 i j - ∑ k : Fin d, L i k * L j k)| ≥
        (S : ℤ) ^ 2 * ∑ j : Fin d, (Bnd i j : ℤ))
    (v : Fin d → ℂ) :
    0 ≤ (∑ i : Fin d, ∑ j : Fin d,
      (((Q0 i j : ℚ) + Delta i j : ℚ) : ℂ) * v i * starRingEnd ℂ (v j)).re := by
  set S2 : ℝ := ((S : ℝ) ^ 2)
  have hS2_pos : 0 < S2 := by dsimp [S2]; positivity
  -- Define real symmetric remainder M i j = S^2 * (Q0 i j + Delta i j) - ∑_k L i k * L j k
  let E : Fin d → Fin d → ℤ := fun i j => (S : ℤ) ^ 2 * Q0 i j - ∑ k : Fin d, L i k * L j k
  let M : Fin d → Fin d → ℝ := fun i j => (E i j : ℝ) + S2 * (Delta i j : ℝ)
  have hE_sym : ∀ i j, E i j = E j i := by
    intro i j; dsimp [E]; rw [hQ0_sym i j]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have hM_sym : ∀ i j, M i j = M j i := by
    intro i j; dsimp [M]; rw [hE_sym i j, hDelta_sym i j]
  have hM_dd : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i := by
    intro i
    have hDD_r : ((E i i : ℝ) - ∑ j ∈ Finset.univ.erase i, |(E i j : ℝ)|) ≥
        S2 * ∑ j : Fin d, (Bnd i j : ℝ) := by
      have h := hDD i
      have hcast : (((E i i - ∑ j ∈ Finset.univ.erase i, |E i j| : ℤ) : ℝ)) ≥
          ((((S : ℤ) ^ 2 * ∑ j : Fin d, (Bnd i j : ℤ) : ℤ) : ℝ)) := by exact_mod_cast h
      push_cast [E, S2] at hcast ⊢
      exact hcast
    have htri : ∑ j ∈ Finset.univ.erase i, |M i j| ≤
        ∑ j ∈ Finset.univ.erase i, (|(E i j : ℝ)| + S2 * (Bnd i j : ℝ)) := by
      apply Finset.sum_le_sum; intro j _
      dsimp [M]
      calc |(E i j : ℝ) + S2 * (Delta i j : ℝ)|
          ≤ |(E i j : ℝ)| + |S2 * (Delta i j : ℝ)| := abs_add_le _ _
        _ = |(E i j : ℝ)| + S2 * |(Delta i j : ℝ)| := by rw [abs_mul, abs_of_pos hS2_pos]
        _ ≤ |(E i j : ℝ)| + S2 * (Bnd i j : ℝ) := by nlinarith [hDelta_bnd i j]
    have hdiag : (E i i : ℝ) - S2 * (Bnd i i : ℝ) ≤ M i i := by
      dsimp [M]
      have hbi := neg_le_of_abs_le (hDelta_bnd i i)
      nlinarith
    have hsum_bnd : (∑ j ∈ Finset.univ.erase i, (Bnd i j : ℝ)) + (Bnd i i : ℝ) =
        ∑ j : Fin d, (Bnd i j : ℝ) := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htri
    nlinarith
  -- Real part of M-form is nonnegative by Gershgorin SOS decomposition!
  have hM_form_nn : 0 ≤ (∑ i : Fin d, ∑ j : Fin d, (M i j : ℂ) * v i * starRingEnd ℂ (v j)).re := by
    have hre : (∑ i : Fin d, ∑ j : Fin d, (M i j : ℂ) * v i * starRingEnd ℂ (v j)).re =
        ∑ i : Fin d, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * ‖v i‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          |M i j| * ‖v i + (if 0 ≤ M i j then (1 : ℂ) else -1) * v j‖ ^ 2 := by
      -- Expand both sides into sums of Re(v i * conj(v j)) and ‖v i‖^2
      have hterm_re : ∀ (r : ℝ) (a b : ℂ),
          ((r : ℂ) * a * starRingEnd ℂ b).re = r * (a * starRingEnd ℂ b).re := by
        intro r a b; rw [mul_assoc, Complex.re_ofReal_mul]
      have hnorm_sq : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
        intro z; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hconj_re : ∀ a b : ℂ, (b * starRingEnd ℂ a).re = (a * starRingEnd ℂ b).re := by
        intro a b
        have h := Complex.conj_re (a * starRingEnd ℂ b)
        simp only [map_mul, starRingEnd_self_apply] at h
        rw [mul_comm] at h; exact h
      have hpair : ∀ i j : Fin d,
          |M i j| * ‖v i + (if 0 ≤ M i j then (1 : ℂ) else -1) * v j‖ ^ 2 =
            |M i j| * ‖v i‖ ^ 2 + |M i j| * ‖v j‖ ^ 2 + 2 * M i j * (v i * starRingEnd ℂ (v j)).re := by
        intro i j
        have hsq : ∀ (s : ℝ) (a b : ℂ), s = 1 ∨ s = -1 →
            ‖a + (s : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * s * (a * starRingEnd ℂ b).re := by
          intro s a b hs
          rw [← hnorm_sq]
          have hexp : (a + (s : ℂ) * b) * starRingEnd ℂ (a + (s : ℂ) * b) =
              a * starRingEnd ℂ a + ((s ^ 2 : ℝ) : ℂ) * (b * starRingEnd ℂ b) +
              (s : ℂ) * (a * starRingEnd ℂ b) + (s : ℂ) * (b * starRingEnd ℂ a) := by
            simp only [map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]; ring
          rw [hexp]
          simp only [Complex.add_re, Complex.re_ofReal_mul, hnorm_sq, hconj_re]
          rcases hs with rfl | rfl <;> ring
        split_ifs with hge
        · have hs := hsq 1 (v i) (v j) (Or.inl rfl)
          simp only [Complex.ofReal_one] at hs
          rw [hs, abs_of_nonneg hge]; ring
        · have hs := hsq (-1) (v i) (v j) (Or.inr rfl)
          simp only [Complex.ofReal_neg, Complex.ofReal_one] at hs
          rw [hs, abs_of_neg (lt_of_not_ge hge)]; ring
      -- Split LHS into diagonal + off-diagonal
      have hlhs : (∑ i : Fin d, ∑ j : Fin d, (M i j : ℂ) * v i * starRingEnd ℂ (v j)).re =
          ∑ i : Fin d, M i i * ‖v i‖ ^ 2 +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, M i j * (v i * starRingEnd ℂ (v j)).re := by
        simp only [Complex.re_sum, hterm_re]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hnorm_sq]
      rw [hlhs]
      -- Expand RHS using hpair
      have hrhs_pair : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          |M i j| * ‖v i + (if 0 ≤ M i j then (1 : ℂ) else -1) * v j‖ ^ 2 =
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |M i j| * ‖v i‖ ^ 2) +
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |M i j| * ‖v j‖ ^ 2) +
          2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, M i j * (v i * starRingEnd ℂ (v j)).re := by
        simp_rw [hpair, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hrhs_pair]
      -- By symmetry M i j = M j i, the two off-diagonal norm sums are equal!
      have hswap_sum : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |M i j| * ‖v j‖ ^ 2) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |M i j| * ‖v i‖ ^ 2 := by
        have h1 : ∀ f : Fin d → Fin d → ℝ,
            ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else f i j := by
          intro f; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [ite_true, zero_add]
          apply Finset.sum_congr rfl; intro j hj
          have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
          simp [hne]
        rw [h1, h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        by_cases hij : j = i
        · subst hij; simp
        · have hji : i ≠ j := Ne.symm hij
          simp [hij, hji, hM_sym j i]
      rw [hswap_sum]
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      ring
    rw [hre]
    apply add_nonneg
    · apply Finset.sum_nonneg; intro i _
      exact mul_nonneg (sub_nonneg.mpr (hM_dd i)) (sq_nonneg _)
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  -- Now relate S^2 * Q-form = ∑_k ‖∑_i L i k v i‖^2 + M-form ≥ 0
  have hdecomp : S2 * (∑ i : Fin d, ∑ j : Fin d,
      (((Q0 i j : ℚ) + Delta i j : ℚ) : ℂ) * v i * starRingEnd ℂ (v j)).re =
      (∑ k : Fin d, ‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2) +
      (∑ i : Fin d, ∑ j : Fin d, (M i j : ℂ) * v i * starRingEnd ℂ (v j)).re := by
    have hL_sq : ((∑ k : Fin d, ‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin d, ∑ j : Fin d, ((∑ k : Fin d, L i k * L j k : ℤ) : ℂ) * v i * starRingEnd ℂ (v j) := by
      have h1 : ∀ k : Fin d, ((‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin d, ∑ j : Fin d, ((L i k : ℂ) * (L j k : ℂ)) * v i * starRingEnd ℂ (v j) := by
        intro k
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [map_sum, map_mul, map_intCast, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring
      have hcast_sum : ((∑ k : Fin d, ‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2 : ℝ) : ℂ) =
          ∑ k : Fin d, ((‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
    have hL_re : (∑ k : Fin d, ‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2) =
        (∑ i : Fin d, ∑ j : Fin d, ((∑ k : Fin d, L i k * L j k : ℤ) : ℂ) * v i * starRingEnd ℂ (v j)).re := by
      have hre := Complex.ofReal_re (∑ k : Fin d, ‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2)
      rw [← hre, hL_sq]
    rw [hL_re, ← Complex.add_re, ← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hcoeff : (S2 : ℂ) * (((Q0 i j : ℚ) + Delta i j : ℚ) : ℂ) =
        ((∑ k : Fin d, L i k * L j k : ℤ) : ℂ) + (M i j : ℂ) := by
      dsimp [M, E, S2]
      push_cast
      ring
    calc (S2 : ℂ) * ((((Q0 i j : ℚ) + Delta i j : ℚ) : ℂ) * v i * starRingEnd ℂ (v j))
        = ((S2 : ℂ) * (((Q0 i j : ℚ) + Delta i j : ℚ) : ℂ)) * v i * starRingEnd ℂ (v j) := by ring
      _ = (((∑ k : Fin d, L i k * L j k : ℤ) : ℂ) + (M i j : ℂ)) * v i * starRingEnd ℂ (v j) := by rw [hcoeff]
      _ = ((∑ k : Fin d, L i k * L j k : ℤ) : ℂ) * v i * starRingEnd ℂ (v j) +
          (M i j : ℂ) * v i * starRingEnd ℂ (v j) := by ring
  have hL_nn : 0 ≤ ∑ k : Fin d, ‖∑ i : Fin d, (L i k : ℂ) * v i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith


/-! ### Part 5: Sparse Polynomial Algebra, Young Adjointness, and Indexed Binary Trees `FT α n` -/

lemma pairInner_comm (f g : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner f g ζ = pairInner g f ζ := by
  unfold pairInner
  apply Finset.sum_congr rfl
  intro π _
  have hconj : ∀ (h : SPoly) (ξ : Fin 5 → ℂ),
      evalSPoly h (fun k => starRingEnd ℂ (ξ k)) = starRingEnd ℂ (evalSPoly h ξ) := by
    intro h ξ
    induction h with
    | nil => simp [evalSPoly]
    | cons t ts ih =>
      rcases t with ⟨c, m⟩
      simp only [evalSPoly_cons, map_add, map_mul, map_intCast, evalMon5_conj_arg,
        starRingEnd_evalMon5, ih]
  rw [hconj f, hconj g, starRingEnd_self_apply, starRingEnd_self_apply]
  ring

lemma pairInner_add_left (f1 f2 g : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner (f1 ++ f2) g ζ = pairInner f1 g ζ + pairInner f2 g ζ := by
  unfold pairInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro π _
  simp only [evalSPoly_append]; ring

lemma pairInner_add_right (f g1 g2 : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner f (g1 ++ g2) ζ = pairInner f g1 ζ + pairInner f g2 ζ := by
  rw [pairInner_comm, pairInner_add_left, pairInner_comm g1, pairInner_comm g2]

lemma pairInner_mon_mon (c1 c2 : ℤ) (m1 m2 : Mon5) (ζ : Fin 5 → ℂ) :
    pairInner [(c1, m1)] [(c2, m2)] ζ = (c1 : ℂ) * (c2 : ℂ) * orbPairSum (Mon5.prod m1 m2) ζ := by
  unfold pairInner orbPairSum orbSum
  have hm2c : m2.conj.conj = m2 := by cases m2; rfl
  simp only [evalSPoly_cons, evalSPoly_nil, add_zero, map_mul, map_intCast,
    evalMon5_conj_arg, starRingEnd_evalMon5, hm2c]
  have hterm : ∀ π : Equiv.Perm (Fin 5),
      (c1 : ℂ) * evalMon5 m1 (fun k => ζ (π k)) * ((c2 : ℂ) * evalMon5 m2.conj (fun k => ζ (π k))) +
      (c1 : ℂ) * evalMon5 m1.conj (fun k => ζ (π k)) * ((c2 : ℂ) * evalMon5 m2 (fun k => ζ (π k))) =
      (c1 : ℂ) * (c2 : ℂ) * (evalMon5 (Mon5.prod m1 m2) (fun k => ζ (π k)) +
        evalMon5 (Mon5.prod m1 m2).conj (fun k => ζ (π k))) := by
    intro π
    have h1 : evalMon5 m1 (fun k => ζ (π k)) * evalMon5 m2.conj (fun k => ζ (π k)) =
        evalMon5 (Mon5.prod m1 m2) (fun k => ζ (π k)) := by
      rw [← starRingEnd_evalMon5]; exact evalMon5_mul_conj m1 m2 _
    have h2 : evalMon5 m1.conj (fun k => ζ (π k)) * evalMon5 m2 (fun k => ζ (π k)) =
        evalMon5 (Mon5.prod m1 m2).conj (fun k => ζ (π k)) := by
      rw [← starRingEnd_evalMon5 (Mon5.prod m1 m2), ← evalMon5_mul_conj m1 m2,
          map_mul, starRingEnd_evalMon5, starRingEnd_self_apply]
    linear_combination (c1 : ℂ) * (c2 : ℂ) * h1 + (c1 : ℂ) * (c2 : ℂ) * h2
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]

def scaleSPoly (s : ℤ) (f : SPoly) : SPoly :=
  f.map (fun t => (s * t.1, t.2))

lemma evalSPoly_scaleSPoly (s : ℤ) (f : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly (scaleSPoly s f) ζ = (s : ℂ) * evalSPoly f ζ := by
  induction f with
  | nil => simp [scaleSPoly, evalSPoly]
  | cons t ts ih =>
    rcases t with ⟨c, m⟩
    simp only [scaleSPoly, List.map_cons, evalSPoly_cons] at ih ⊢
    rw [ih]; push_cast; ring

def permSPoly (p : Perm5) (f : SPoly) : SPoly :=
  f.map (fun t => (t.1, permMon p t.2))

lemma evalSPoly_permSPoly (p : Perm5) (hp : p.isValid = true) (f : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly (permSPoly p f) ζ = evalSPoly f (fun k => ζ ((p.toEquiv hp).symm k)) := by
  induction f with
  | nil => simp [permSPoly, evalSPoly]
  | cons t ts ih =>
    rcases t with ⟨c, m⟩
    simp only [permSPoly, List.map_cons, evalSPoly_cons] at ih ⊢
    rw [evalMon5_permMon p hp, ih]

def Perm5.isInvPair (p q : Perm5) : Bool :=
  p.isValid && q.isValid &&
  (p.fn (q.fn 0) == 0) && (p.fn (q.fn 1) == 1) && (p.fn (q.fn 2) == 2) &&
  (p.fn (q.fn 3) == 3) && (p.fn (q.fn 4) == 4)

lemma Perm5.toEquiv_symm_eq (p q : Perm5) (h : Perm5.isInvPair p q = true) :
    (p.toEquiv (by simp [Perm5.isInvPair, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1)).symm =
    q.toEquiv (by simp [Perm5.isInvPair, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2) := by
  have hp : p.isValid = true := by simp [Perm5.isInvPair, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1
  have hq : q.isValid = true := by simp [Perm5.isInvPair, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2
  apply Equiv.ext; intro k
  apply (p.toEquiv hp).injective
  rw [(p.toEquiv hp).apply_symm_apply]
  symm
  simp only [Perm5.toEquiv, Equiv.ofBijective_apply]
  simp [Perm5.isInvPair, Bool.and_eq_true] at h
  fin_cases k
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

lemma pairInner_permSPoly_adj (p q : Perm5) (hpq : Perm5.isInvPair p q = true)
    (f g : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner (permSPoly p f) g ζ = pairInner f (permSPoly q g) ζ := by
  have hp : p.isValid = true := by simp [Perm5.isInvPair, Bool.and_eq_true] at hpq; exact hpq.1.1.1.1.1.1
  have hq : q.isValid = true := by simp [Perm5.isInvPair, Bool.and_eq_true] at hpq; exact hpq.1.1.1.1.1.2
  have hsym := Perm5.toEquiv_symm_eq p q hpq
  let ep := p.toEquiv hp
  let eqv := q.toEquiv hq
  have hsym_eq : ep.symm = eqv := hsym
  unfold pairInner
  have hL : ∀ π : Equiv.Perm (Fin 5),
      evalSPoly (permSPoly p f) (fun k => ζ (π k)) * starRingEnd ℂ (evalSPoly g (fun k => ζ (π k))) +
      evalSPoly (permSPoly p f) (fun k => starRingEnd ℂ (ζ (π k))) *
        starRingEnd ℂ (evalSPoly g (fun k => starRingEnd ℂ (ζ (π k)))) =
      evalSPoly f (fun k => ζ ((π * eqv) k)) * starRingEnd ℂ (evalSPoly (permSPoly q g) (fun k => ζ ((π * eqv) k))) +
      evalSPoly f (fun k => starRingEnd ℂ (ζ ((π * eqv) k))) *
        starRingEnd ℂ (evalSPoly (permSPoly q g) (fun k => starRingEnd ℂ (ζ ((π * eqv) k)))) := by
    intro π
    rw [evalSPoly_permSPoly p hp, evalSPoly_permSPoly p hp,
        evalSPoly_permSPoly q hq, evalSPoly_permSPoly q hq]
    have hf1 : (fun k => ζ (π (ep.symm k))) = (fun k => ζ ((π * eqv) k)) := by
      ext k; simp [hsym_eq]
    have hf2 : (fun k => starRingEnd ℂ (ζ (π (ep.symm k)))) = (fun k => starRingEnd ℂ (ζ ((π * eqv) k))) := by
      ext k; simp [hsym_eq]
    have hg1 : (fun k => ζ ((π * eqv) (eqv.symm k))) = (fun k => ζ (π k)) := by
      ext k; simp
    have hg2 : (fun k => starRingEnd ℂ (ζ ((π * eqv) (eqv.symm k)))) = (fun k => starRingEnd ℂ (ζ (π k))) := by
      ext k; simp
    rw [hf1, hf2, hg1, hg2]
  simp_rw [hL]
  exact Equiv.sum_comp (Equiv.mulRight eqv) (fun π =>
    evalSPoly f (fun k => ζ (π k)) * starRingEnd ℂ (evalSPoly (permSPoly q g) (fun k => ζ (π k))) +
    evalSPoly f (fun k => starRingEnd ℂ (ζ (π k))) *
      starRingEnd ℂ (evalSPoly (permSPoly q g) (fun k => starRingEnd ℂ (ζ (π k)))))

/-- Young operator element: list of `(coeff, p, pInv)` triples. -/
abbrev YoungOp := List (ℤ × Perm5 × Perm5)

def YoungOp.isValid (op : YoungOp) : Bool :=
  op.all (fun t => Perm5.isInvPair t.2.1 t.2.2)

def applyYoungL (op : YoungOp) (f : SPoly) : SPoly :=
  op.flatMap (fun t => scaleSPoly t.1 (permSPoly t.2.1 f))

def applyYoungR (op : YoungOp) (g : SPoly) : SPoly :=
  op.flatMap (fun t => scaleSPoly t.1 (permSPoly t.2.2 g))

lemma pairInner_scale_left (s : ℤ) (f g : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner (scaleSPoly s f) g ζ = (s : ℂ) * pairInner f g ζ := by
  unfold pairInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro π _
  simp only [evalSPoly_scaleSPoly]; ring

lemma pairInner_scale_right (s : ℤ) (f g : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner f (scaleSPoly s g) ζ = (s : ℂ) * pairInner f g ζ := by
  rw [pairInner_comm, pairInner_scale_left, pairInner_comm]

lemma pairInner_applyYoung_adj (op : YoungOp) (hop : op.isValid = true)
    (f g : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner (applyYoungL op f) g ζ = pairInner f (applyYoungR op g) ζ := by
  induction op with
  | nil =>
    simp [applyYoungL, applyYoungR, pairInner, evalSPoly]
  | cons t ts ih =>
    simp only [YoungOp.isValid, List.all_cons, Bool.and_eq_true] at hop
    simp only [applyYoungL, applyYoungR, List.flatMap_cons]
    rw [pairInner_add_left, pairInner_add_right]
    change pairInner (scaleSPoly t.1 (permSPoly t.2.1 f)) g ζ + pairInner (applyYoungL ts f) g ζ =
      pairInner f (scaleSPoly t.1 (permSPoly t.2.2 g)) ζ + pairInner f (applyYoungR ts g) ζ
    rw [ih hop.2, pairInner_scale_left, pairInner_scale_right,
        pairInner_permSPoly_adj t.2.1 t.2.2 hop.1]

lemma pairInner_congr_left {f1 f2 : SPoly} (g : SPoly) (ζ : Fin 5 → ℂ)
    (h : ∀ ξ : Fin 5 → ℂ, evalSPoly f1 ξ = evalSPoly f2 ξ) :
    pairInner f1 g ζ = pairInner f2 g ζ := by
  unfold pairInner
  apply Finset.sum_congr rfl; intro π _
  rw [h, h]

lemma pairInner_congr_right (f : SPoly) {g1 g2 : SPoly} (ζ : Fin 5 → ℂ)
    (h : ∀ ξ : Fin 5 → ℂ, evalSPoly g1 ξ = evalSPoly g2 ξ) :
    pairInner f g1 ζ = pairInner f g2 ζ := by
  rw [pairInner_comm, pairInner_congr_left f ζ h, pairInner_comm]

/-! ### Part 6: Indexed Full Binary Trees `FT α n` (O(1) Type Size, Zero Overhead) -/

/-- Full binary tree of exact depth `n` (`2^n` leaves) with O(1) type size. -/
inductive FT (α : Type) : ℕ → Type
  | leaf (v : α) : FT α 0
  | node {n : ℕ} (l r : FT α n) : FT α (n + 1)

inductive BitPath : ℕ → Type
  | nil : BitPath 0
  | cons {n : ℕ} (b : Bool) (rest : BitPath n) : BitPath (n + 1)

def FT.zero : (n : ℕ) → FT ℤ n
  | 0 => .leaf 0
  | n + 1 => let t := FT.zero n; .node t t

def FT.merge : {n : ℕ} → FT ℤ n → FT ℤ n → FT ℤ n
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (FT.merge l1 l2) (FT.merge r1 r2)

def FT.scale (s : ℤ) : {n : ℕ} → FT ℤ n → FT ℤ n
  | 0, .leaf a => .leaf (s * a)
  | _ + 1, .node l r => .node (FT.scale s l) (FT.scale s r)

def FT.sub {n : ℕ} (a b : FT ℤ n) : FT ℤ n :=
  FT.merge a (FT.scale (-1) b)

def FT.get {α : Type} : {n : ℕ} → BitPath n → FT α n → α
  | 0, .nil, .leaf v => v
  | _ + 1, .cons b rest, .node l r => if b then FT.get rest r else FT.get rest l

def FT.add : {n : ℕ} → BitPath n → ℤ → FT ℤ n → FT ℤ n
  | 0, .nil, v, .leaf c => .leaf (c + v)
  | _ + 1, .cons b rest, v, .node l r =>
    if b then .node l (FT.add rest v r) else .node (FT.add rest v l) r

def FT.beq : {n : ℕ} → FT ℤ n → FT ℤ n → Bool
  | 0, .leaf a, .leaf b => a == b
  | _ + 1, .node l1 r1, .node l2 r2 => FT.beq l1 l2 && FT.beq r1 r2

lemma FT.eq_of_beq : {n : ℕ} → {a b : FT ℤ n} → FT.beq a b = true → a = b
  | 0, .leaf a, .leaf b, h => by simp [FT.beq] at h; rw [h]
  | _ + 1, .node l1 r1, .node l2 r2, h => by
    simp [FT.beq, Bool.and_eq_true] at h
    rw [FT.eq_of_beq h.1, FT.eq_of_beq h.2]

noncomputable def FT.eval {α : Type} (f : α → ℂ) : {n : ℕ} → FT ℤ n → FT α n → ℂ
  | 0, .leaf c, .leaf x => (c : ℂ) * f x
  | _ + 1, .node cl cr, .node xl xr => FT.eval f cl xl + FT.eval f cr xr

lemma FT.eval_eq_of_beq {α : Type} {n : ℕ} (f : α → ℂ) (a b : FT ℤ n) (r : FT α n)
    (h : FT.beq a b = true) : FT.eval f a r = FT.eval f b r :=
  congrArg (fun x => FT.eval f x r) (FT.eq_of_beq h)

lemma FT.eval_zero {α : Type} (f : α → ℂ) :
    ∀ {n : ℕ} (r : FT α n), FT.eval f (FT.zero n) r = 0
  | 0, .leaf x => by simp [FT.eval, FT.zero]
  | n + 1, .node rl rr => by
    simp only [FT.zero, FT.eval, FT.eval_zero f rl, FT.eval_zero f rr, add_zero]

lemma FT.eval_merge {α : Type} (f : α → ℂ) :
    ∀ {n : ℕ} (a b : FT ℤ n) (r : FT α n),
      FT.eval f (FT.merge a b) r = FT.eval f a r + FT.eval f b r
  | 0, .leaf a, .leaf b, .leaf x => by simp [FT.eval, FT.merge]; ring
  | _ + 1, .node al ar, .node bl br, .node rl rr => by
    simp only [FT.merge, FT.eval, FT.eval_merge f al bl rl, FT.eval_merge f ar br rr]; ring

lemma FT.eval_scale {α : Type} (f : α → ℂ) (s : ℤ) :
    ∀ {n : ℕ} (a : FT ℤ n) (r : FT α n),
      FT.eval f (FT.scale s a) r = (s : ℂ) * FT.eval f a r
  | 0, .leaf a, .leaf x => by simp [FT.eval, FT.scale]; ring
  | _ + 1, .node al ar, .node rl rr => by
    simp only [FT.scale, FT.eval, FT.eval_scale f s al rl, FT.eval_scale f s ar rr]; ring

lemma FT.eval_sub {α : Type} (f : α → ℂ) {n : ℕ} (a b : FT ℤ n) (r : FT α n) :
    FT.eval f (FT.sub a b) r = FT.eval f a r - FT.eval f b r := by
  unfold FT.sub; rw [FT.eval_merge, FT.eval_scale]; push_cast; ring

lemma FT.eval_add {α : Type} (f : α → ℂ) :
    ∀ {n : ℕ} (p : BitPath n) (v : ℤ) (a : FT ℤ n) (r : FT α n),
      FT.eval f (FT.add p v a) r = FT.eval f a r + (v : ℂ) * f (FT.get p r)
  | 0, .nil, v, .leaf c, .leaf x => by simp [FT.add, FT.get, FT.eval]; ring
  | _ + 1, .cons b rest, v, .node al ar, .node rl rr => by
    cases b
    · simp only [FT.add, FT.get, Bool.false_eq_true, ↓reduceIte, FT.eval, FT.eval_add f rest v al rl]; ring
    · simp only [FT.add, FT.get, ↓reduceIte, FT.eval, FT.eval_add f rest v ar rr]; ring

/-- Single-pass strict verified tree insertion along a `BitPath n`. -/
def FT.addCheckedAt : {n : ℕ} → BitPath n → Mon5 → ℤ → FT ℤ n → FT Mon5 n → Option (FT ℤ n)
  | 0, .nil, m, v, .leaf c, .leaf r =>
    if r == m then
      match c + v with
      | .ofNat k => some (.leaf (.ofNat k))
      | .negSucc k => some (.leaf (.negSucc k))
    else none
  | _ + 1, .cons b rest, m, v, .node l r, .node rl rr =>
    if b then
      match FT.addCheckedAt rest m v r rr with
      | none => none
      | some r' => some (.node l r')
    else
      match FT.addCheckedAt rest m v l rl with
      | none => none
      | some l' => some (.node l' r)

lemma FT.eval_addCheckedAt (f : Mon5 → ℂ) :
    ∀ {n : ℕ} (p : BitPath n) (m : Mon5) (v : ℤ) (t t' : FT ℤ n) (reps : FT Mon5 n),
      FT.addCheckedAt p m v t reps = some t' →
      FT.eval f t' reps = FT.eval f t reps + (v : ℂ) * f m
  | 0, .nil, m, v, .leaf c, t', .leaf r, h => by
    simp only [FT.addCheckedAt] at h
    split_ifs at h with hrm
    · have hm : r = m := beq_iff_eq.mp hrm
      cases hcv : c + v with
      | ofNat k =>
        rw [hcv] at h; dsimp only at h
        have ht : t' = .leaf (.ofNat k) := Option.some.inj h.symm
        have hcv' : (Int.ofNat k : ℤ) = c + v := hcv.symm
        rw [ht, hm]; simp only [FT.eval, hcv']; push_cast; ring
      | negSucc k =>
        rw [hcv] at h; dsimp only at h
        have ht : t' = .leaf (.negSucc k) := Option.some.inj h.symm
        have hcv' : (Int.negSucc k : ℤ) = c + v := hcv.symm
        rw [ht, hm]; simp only [FT.eval, hcv']; push_cast; ring
  | _ + 1, .cons b rest, m, v, .node l r, t', .node rl rr, h => by
    simp only [FT.addCheckedAt] at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hl : FT.addCheckedAt rest m v l rl with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h; dsimp only at h
        have ht : t' = .node l' r := Option.some.inj h.symm
        rw [ht]; simp only [FT.eval, FT.eval_addCheckedAt f rest m v l l' rl hl]; ring
    · simp only [↓reduceIte] at h
      cases hr : FT.addCheckedAt rest m v r rr with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h; dsimp only at h
        have ht : t' = .node l r' := Option.some.inj h.symm
        rw [ht]; simp only [FT.eval, FT.eval_addCheckedAt f rest m v r r' rr hr]; ring

/-- On-the-fly verified tree insertion using an untrusted path oracle `oracle : Mon5 → BitPath n`. -/
def FT.addChecked {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (m : Mon5) (v : ℤ) (acc : Option (FT ℤ n)) : Option (FT ℤ n) :=
  match acc with
  | none => none
  | some t =>
    if v == 0 then some t
    else
      match m with
      | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
        let m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        FT.addCheckedAt (oracle m') m' v t reps

lemma FT.eval_addChecked {n : ℕ} (f : Mon5 → ℂ) (oracle : Mon5 → BitPath n)
    (reps : FT Mon5 n) (m : Mon5) (v : ℤ) (t t' : FT ℤ n)
    (h : FT.addChecked oracle reps m v (some t) = some t') :
    FT.eval f t' reps = FT.eval f t reps + (v : ℂ) * f m := by
  unfold FT.addChecked at h
  dsimp only at h
  split_ifs at h with hv
  · have hv0 : v = 0 := beq_iff_eq.mp hv
    have ht : t' = t := Option.some.inj h.symm
    rw [ht, hv0]; simp
  · cases m with
    | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
      exact FT.eval_addCheckedAt f (oracle ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩)
        ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ v t t' reps h

/-- Strict verified conversion of a sparse polynomial `SPoly` into an `FT ℤ n` tree. -/
def spolyToFTAux {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) :
    SPoly → FT ℤ n → Option (FT ℤ n)
  | [], t => some t
  | (c, m) :: rest, t =>
    match FT.addChecked oracle reps m c (some t) with
    | none => none
    | some t' => spolyToFTAux oracle reps rest t'

def spolyToFT {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (f : SPoly) : Option (FT ℤ n) :=
  spolyToFTAux oracle reps f (FT.zero n)

lemma eval_spolyToFT_aux {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (f : SPoly) (ζ : Fin 5 → ℂ) :
    ∀ (t t' : FT ℤ n),
      spolyToFTAux oracle reps f t = some t' →
      FT.eval (fun m => evalMon5 m ζ) t' reps = FT.eval (fun m => evalMon5 m ζ) t reps + evalSPoly f ζ := by
  induction f with
  | nil =>
    intro t t' h
    simp only [spolyToFTAux, Option.some.injEq] at h
    rw [← h, evalSPoly_nil, add_zero]
  | cons term rest ih =>
    intro t t' h
    rcases term with ⟨c, m⟩
    simp only [spolyToFTAux] at h
    cases hstep : FT.addChecked oracle reps m c (some t) with
    | none => rw [hstep] at h; cases h
    | some t1 =>
      rw [hstep] at h; dsimp only at h
      have h1 := FT.eval_addChecked (fun m => evalMon5 m ζ) oracle reps m c t t1 hstep
      have h2 := ih t1 t' h
      rw [h2, h1, evalSPoly_cons]; ring

lemma eval_spolyToFT {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (f : SPoly) (t : FT ℤ n) (h : spolyToFT oracle reps f = some t) (ζ : Fin 5 → ℂ) :
    FT.eval (fun m => evalMon5 m ζ) t reps = evalSPoly f ζ := by
  have h1 := eval_spolyToFT_aux oracle reps f ζ (FT.zero n) t h
  rw [FT.eval_zero, zero_add] at h1
  exact h1

/-- Strict verified permutation + scaling of a monomial tree `u : FT ℤ n` into a monomial tree `acc : FT ℤ n`. -/
def permScaleFT {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (s : ℤ) (p : Perm5) :
    {k : ℕ} → FT ℤ k → FT Mon5 k → Option (FT ℤ n) → Option (FT ℤ n)
  | 0, .leaf v, .leaf m, acc =>
    if v == 0 then acc else FT.addChecked oracle reps (permMon p m) (s * v) acc
  | _ + 1, .node vl vr, .node ml mr, acc =>
    match permScaleFT oracle reps s p vl ml acc with
    | none => none
    | some acc' => permScaleFT oracle reps s p vr mr (some acc')

lemma permScaleFT_none {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (s : ℤ) (p : Perm5) :
    ∀ {k : ℕ} (u : FT ℤ k) (ms : FT Mon5 k),
      permScaleFT oracle reps s p u ms none = none
  | 0, .leaf v, .leaf m => by simp only [permScaleFT]; split_ifs <;> rfl
  | _ + 1, .node vl vr, .node ml mr => by
    simp only [permScaleFT, permScaleFT_none oracle reps s p vl ml]

lemma eval_permScaleFT {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (s : ℤ) (p : Perm5) (hp : p.isValid = true) (ζ : Fin 5 → ℂ) :
    ∀ {k : ℕ} (u : FT ℤ k) (ms : FT Mon5 k) (t t' : FT ℤ n),
      permScaleFT oracle reps s p u ms (some t) = some t' →
      FT.eval (fun m => evalMon5 m ζ) t' reps =
        FT.eval (fun m => evalMon5 m ζ) t reps +
          (s : ℂ) * FT.eval (fun m => evalMon5 m (fun j => ζ ((p.toEquiv hp).symm j))) u ms
  | 0, .leaf v, .leaf m, t, t', h => by
    simp only [permScaleFT] at h
    split_ifs at h with hv
    · have hv0 : v = 0 := beq_iff_eq.mp hv
      have ht : t' = t := Option.some.inj h.symm
      rw [ht, hv0]; simp [FT.eval]
    · have h1 := FT.eval_addChecked (fun m => evalMon5 m ζ) oracle reps (permMon p m) (s * v) t t' h
      rw [h1, evalMon5_permMon p hp m ζ]; simp only [FT.eval]; push_cast; ring
  | _ + 1, .node vl vr, .node ml mr, t, t', h => by
    simp only [permScaleFT] at h
    cases h1 : permScaleFT oracle reps s p vl ml (some t) with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h; dsimp only at h
      have ih1 := eval_permScaleFT oracle reps s p hp ζ vl ml t t1 h1
      have ih2 := eval_permScaleFT oracle reps s p hp ζ vr mr t1 t' h
      simp only [FT.eval]; rw [ih2, ih1]; ring

/-- Strict verified projection of `pairInner [(1, m0)] (W)` into the canonical orbit tree `FT ℤ 9`. -/
def projectPairFT (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (m0 : Mon5) :
    {k : ℕ} → FT ℤ k → FT Mon5 k → Option (FT ℤ 9) → Option (FT ℤ 9)
  | 0, .leaf v, .leaf m, acc =>
    if v == 0 then acc else FT.addChecked orbOracle orbReps (canonPair (Mon5.prod m0 m)) v acc
  | _ + 1, .node vl vr, .node ml mr, acc =>
    match projectPairFT orbOracle orbReps m0 vl ml acc with
    | none => none
    | some acc' => projectPairFT orbOracle orbReps m0 vr mr (some acc')

lemma projectPairFT_none (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (m0 : Mon5) :
    ∀ {k : ℕ} (u : FT ℤ k) (ms : FT Mon5 k),
      projectPairFT orbOracle orbReps m0 u ms none = none
  | 0, .leaf v, .leaf m => by simp only [projectPairFT]; split_ifs <;> rfl
  | _ + 1, .node vl vr, .node ml mr => by
    simp only [projectPairFT, projectPairFT_none orbOracle orbReps m0 vl ml]

lemma eval_projectPairFT (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (m0 : Mon5) (ζ : Fin 5 → ℂ) :
    ∀ {k : ℕ} (u : FT ℤ k) (ms : FT Mon5 k) (t t' : FT ℤ 9),
      projectPairFT orbOracle orbReps m0 u ms (some t) = some t' →
      FT.eval (fun m => orbPairSum m ζ) t' orbReps =
        FT.eval (fun m => orbPairSum m ζ) t orbReps +
          ∑ π : Equiv.Perm (Fin 5),
            (evalMon5 m0 (fun j => ζ (π j)) *
                starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => ζ (π j))) u ms) +
             evalMon5 m0 (fun j => starRingEnd ℂ (ζ (π j))) *
                starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => starRingEnd ℂ (ζ (π j)))) u ms))
  | 0, .leaf v, .leaf m, t, t', h => by
    simp only [projectPairFT] at h
    split_ifs at h with hv
    · have hv0 : v = 0 := beq_iff_eq.mp hv
      have ht : t' = t := Option.some.inj h.symm
      rw [ht, hv0]; simp [FT.eval]
    · have h1 := FT.eval_addChecked (fun r => orbPairSum r ζ) orbOracle orbReps
        (canonPair (Mon5.prod m0 m)) v t t' h
      rw [h1, orbPairSum_canonPair]
      have hp := pairInner_mon_mon 1 v m0 m ζ
      simp only [Int.cast_one, one_mul] at hp
      rw [← hp]
      unfold pairInner
      apply congrArg (FT.eval (fun r => orbPairSum r ζ) t orbReps + ·)
      apply Finset.sum_congr rfl; intro π _
      simp only [evalSPoly_cons, evalSPoly_nil, add_zero, Int.cast_one, one_mul, FT.eval]
  | _ + 1, .node vl vr, .node ml mr, t, t', h => by
    simp only [projectPairFT] at h
    cases h1 : projectPairFT orbOracle orbReps m0 vl ml (some t) with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h; dsimp only at h
      have ih1 := eval_projectPairFT orbOracle orbReps m0 ζ vl ml t t1 h1
      have ih2 := eval_projectPairFT orbOracle orbReps m0 ζ vr mr t1 t' h
      rw [ih2, ih1]
      have hsum : (∑ π : Equiv.Perm (Fin 5),
          (evalMon5 m0 (fun j => ζ (π j)) *
              starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => ζ (π j))) vl ml +
                FT.eval (fun m => evalMon5 m (fun j => ζ (π j))) vr mr) +
           evalMon5 m0 (fun j => starRingEnd ℂ (ζ (π j))) *
              starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => starRingEnd ℂ (ζ (π j)))) vl ml +
                FT.eval (fun m => evalMon5 m (fun j => starRingEnd ℂ (ζ (π j)))) vr mr))) =
          (∑ π : Equiv.Perm (Fin 5),
            (evalMon5 m0 (fun j => ζ (π j)) *
                starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => ζ (π j))) vl ml) +
             evalMon5 m0 (fun j => starRingEnd ℂ (ζ (π j))) *
                starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => starRingEnd ℂ (ζ (π j)))) vl ml))) +
          (∑ π : Equiv.Perm (Fin 5),
            (evalMon5 m0 (fun j => ζ (π j)) *
                starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => ζ (π j))) vr mr) +
             evalMon5 m0 (fun j => starRingEnd ℂ (ζ (π j))) *
                starRingEnd ℂ (FT.eval (fun m => evalMon5 m (fun j => starRingEnd ℂ (ζ (π j)))) vr mr))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro π _
        simp only [map_add]; ring
      simp only [FT.eval]
      rw [hsum]; ring

/-! ### Part 7: Final Global Theorem Wrappers (`w : Fin 5 → ℂ` and Literal `P : ℂ[X]`) -/

/-- Master Unweighted `L^2` Degree-6 Theorem on inverse critical points `w : Fin 5 → ℂ`. -/
theorem degree6_unweighted_L2_global_of_master
    (hMaster : ∀ ζ : Fin 5 → ℂ, WuniqZeta ζ ≤ 2400 * p11Zeta ζ * U6Zeta ζ)
    (w : Fin 5 → ℂ) (hw : ∀ j : Fin 5, w j ≠ 0) :
    1 ≤ phiL2 6 w ∧ (phiL2 6 w = 1 ↔ ∀ i j : Fin 5, w i = w j) := by
  set ζ : Fin 5 → ℂ := fun k => (w k)⁻¹
  have hζ : ∀ k : Fin 5, ζ k ≠ 0 := fun k => inv_ne_zero (hw k)
  have hp11_pos : 0 < p11Zeta ζ := by
    unfold p11Zeta
    rw [Fin.sum_univ_five]
    have h0 : 0 < ‖ζ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hζ 0))
    have h1 : 0 ≤ ‖ζ 1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖ζ 2‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖ζ 3‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖ζ 4‖ ^ 2 := sq_nonneg _
    linarith
  have he5_ne : elemSym 5 ζ 5 ≠ 0 := by
    rw [elemSym5_five_eq_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hζ 0) (hζ 1)) (hζ 2)) (hζ 3)) (hζ 4)
  have he5_pos : 0 < ‖elemSym 5 ζ 5‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he5_ne)
  have hfac_pos : 0 < 500 * p11Zeta ζ * ‖elemSym 5 ζ 5‖ ^ 2 := by positivity
  have hclear := phiL2_deg6_mul_cleared w hw
  have hM := hMaster ζ
  have hW_nn := WuniqZeta_nonneg ζ
  have hU_nn : 0 ≤ p11Zeta ζ * U6Zeta ζ := by nlinarith
  have hge1 : 1 ≤ phiL2 6 w := by nlinarith
  refine ⟨hge1, ?_⟩
  constructor
  · intro heq1
    have hPU0 : p11Zeta ζ * U6Zeta ζ = 0 := by rw [← hclear, heq1]; ring
    have hW0 : WuniqZeta ζ = 0 := by nlinarith
    have hζ_eq := WuniqZeta_eq_zero_implies_const ζ hζ hW0
    intro i j
    have hij := hζ_eq i j
    dsimp [ζ] at hij
    exact inv_injective hij
  · intro hconst
    have hw_eq : w = fun _ => w 0 := by ext k; exact hconst k 0
    rw [hw_eq]
    have hsc := phiL2_scale (n := 6) (fun _ : Fin 5 => (1 : ℂ)) (hw 0)
    have hmul : (fun k : Fin 5 => w 0 * (1 : ℂ)) = (fun _ : Fin 5 => w 0) := by ext k; simp
    rw [hmul] at hsc
    rw [hsc]
    unfold phiL2 dualSmaleQuotient
    simp [Finset.sum_range_succ, elemSym]
    norm_num

/-- Literal `P : ℂ[X]` wrapper for the Global Unweighted `L^2` Dual Smale Conjecture in Degree 6. -/
theorem degree6_unweighted_L2_global_poly_of_master
    (hMaster : ∀ ζ : Fin 5 → ℂ, WuniqZeta ζ ≤ 2400 * p11Zeta ζ * U6Zeta ζ)
    (P : ℂ[X]) (hdeg : P.natDegree = 6) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 6 2 P ∧
      (polyPhiLp 6 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)) := by
  obtain ⟨w, hw, hP, hroots⟩ := exists_invCrits_representation (n := 6) (by omega) P hdeg hP0 hP'0
  rw [polyPhiLp_eq_phiLp (n := 6) 2 P w hw hP hroots, phiLp_two_eq_phiL2]
  have hmain := degree6_unweighted_L2_global_of_master hMaster w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · intro hconst
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_eq : w = fun _ => w 0 := by ext k; exact hconst k 0
    rw [hP, hw_eq]
    simpa using polyFromInvCrits_const_eval (n := 6) (by omega) (w 0) (hw 0) z
  · rintro ⟨c, hc, heval⟩
    have hP_eq : P = polyFromInvCrits 6 (fun _ => c) := by
      apply Polynomial.funext; intro z
      rw [heval z]
      simpa using (polyFromInvCrits_const_eval (n := 6) (by omega) c hc z).symm
    have hderiv_eq : derivative P = derivative (polyFromInvCrits 6 (fun _ => c)) :=
      congrArg derivative hP_eq
    have hroots_c : (derivative (polyFromInvCrits 6 (fun _ => c))).roots =
        (List.ofFn (fun _ : Fin 5 => c⁻¹) : Multiset ℂ) := by
      have hfac : derivative (polyFromInvCrits 6 (fun _ => c)) = C ((-c) ^ 5) * (X - C c⁻¹) ^ 5 := by
        apply Polynomial.funext; intro t
        rw [derivative_polyFromInvCrits]
        have hev : (∑ m ∈ Finset.range 6, C ((-1 : ℂ) ^ m * elemSym 5 (fun _ => c) m) * X ^ m).eval t =
            ∑ m ∈ Finset.range 6, (-1 : ℂ) ^ m * elemSym 5 (fun _ => c) m * t ^ m := by
          change (Polynomial.evalRingHom t) _ = _
          rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp
        rw [hev, ← prod_one_sub_eq_sum_elemSym]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          eval_mul, eval_C, eval_pow, eval_sub, eval_X]
        rw [← mul_pow]; congr 1; field_simp [hc]; ring
      rw [hfac, Polynomial.roots_C_mul _ (pow_ne_zero 5 (neg_ne_zero.mpr hc)),
          Polynomial.roots_pow, Polynomial.roots_X_sub_C]
      change (5 : ℕ) • ({c⁻¹} : Multiset ℂ) = (List.ofFn (fun _ : Fin 5 => c⁻¹) : Multiset ℂ)
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp only [succ_nsmul, zero_nsmul, zero_add, Multiset.singleton_add, Multiset.cons_add]
      rfl
    have hms : (List.ofFn (fun k : Fin 5 => (w k)⁻¹) : Multiset ℂ) =
        (List.ofFn (fun _ : Fin 5 => c⁻¹) : Multiset ℂ) := by
      rw [← hroots, hderiv_eq, hroots_c]
    have hmem : ∀ k : Fin 5, (w k)⁻¹ = c⁻¹ := by
      intro k
      have hk : (w k)⁻¹ ∈ (List.ofFn (fun j : Fin 5 => (w j)⁻¹) : Multiset ℂ) := by
        rw [Multiset.mem_coe, List.mem_ofFn]; exact ⟨k, rfl⟩
      rw [hms, Multiset.mem_coe, List.mem_ofFn] at hk
      obtain ⟨_, hk'⟩ := hk
      exact hk'.symm
    intro i j
    exact inv_injective ((hmem i).trans (hmem j).symm)


/-! ### Part 8: Computable Bridge Lemmas (DD Check, Block Orbit Reduction, and 4-Term LHS Identity) -/

/-- Dot product of two lower-triangular integer rows (stops at shorter row). -/
def dotLT : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotLT as bs
  | _, _ => 0

lemma dotLT_eq_fin_sum {d : ℕ} (r1 r2 : List ℤ) (h1 : r1.length ≤ d) (h2 : r2.length ≤ d) :
    dotLT r1 r2 = ∑ k : Fin d, r1.getD k.val 0 * r2.getD k.val 0 := by
  induction d generalizing r1 r2 with
  | zero =>
    have h1' : r1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
    have h2' : r2 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
    subst h1'; subst h2'; simp [dotLT]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases r1 with
    | nil =>
      simp only [dotLT, List.getD_nil, zero_mul, zero_add]
      symm; apply Finset.sum_eq_zero; intro k _; simp
    | cons a as =>
      cases r2 with
      | nil =>
        simp only [dotLT, List.getD_nil, mul_zero, zero_add]
        symm; apply Finset.sum_eq_zero; intro k _; simp
      | cons b bs =>
        simp only [dotLT, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [ih as bs (by simp at h1; omega) (by simp at h2; omega)]

def absOrNeg (isDiag : Bool) : ℤ → ℤ
  | .ofNat n => if isDiag then -(.ofNat n) else .ofNat n
  | .negSucc n => Int.ofNat (n + 1)

lemma absOrNeg_eq (isDiag : Bool) (z : ℤ) :
    absOrNeg isDiag z = if isDiag then -z else |z| := by
  cases z with
  | ofNat n =>
    cases isDiag <;> simp [absOrNeg]
  | negSucc n =>
    have hneg : -(n + 1 : ℤ) < 0 := by omega
    cases isDiag
    · simp only [absOrNeg, Bool.false_eq_true, ↓reduceIte, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      rw [abs_of_neg hneg]; ring
    · simp only [absOrNeg, ↓reduceIte, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
      ring

/-- Sum of `(-E i i)` and `|E i j|` (`j ≠ i`) across row `i` (strict in `eij`). -/
def rowDDSum (s2 : ℤ) (i : ℕ) (lRow : List ℤ) : ℕ → List ℤ → List (List ℤ) → ℤ
  | _, [], _ => 0
  | _, _, [] => 0
  | j, q :: qs, lj :: ljs =>
    absOrNeg (i == j) (s2 * q - dotLT lRow lj) + rowDDSum s2 i lRow (j + 1) qs ljs

lemma rowDDSum_eq_fin {d : ℕ} (s2 : ℤ) (i : Fin d) (lRow : List ℤ)
    (qRow : List ℤ) (L : List (List ℤ))
    (hq : qRow.length = d) (hL : L.length = d)
    (hlRow : lRow.length ≤ d) (hL_rows : ∀ r ∈ L, r.length ≤ d) :
    rowDDSum s2 i.val lRow 0 qRow L =
      -(s2 * qRow.getD i.val 0 - ∑ k : Fin d, lRow.getD k.val 0 * (L.getD i.val []).getD k.val 0) +
      ∑ j ∈ Finset.univ.erase i,
        |s2 * qRow.getD j.val 0 - ∑ k : Fin d, lRow.getD k.val 0 * (L.getD j.val []).getD k.val 0| := by
  -- Prove general index-shifted version by induction on lists
  have hgen : ∀ (m : ℕ) (start : ℕ) (qs : List ℤ) (ls : List (List ℤ)),
      qs.length = m → ls.length = m → (∀ r ∈ ls, r.length ≤ d) →
      rowDDSum s2 i.val lRow start qs ls =
        ∑ t : Fin m,
          let eij := s2 * qs.getD t.val 0 - ∑ k : Fin d, lRow.getD k.val 0 * (ls.getD t.val []).getD k.val 0
          if i.val = start + t.val then -eij else |eij| := by
    intro m
    induction m with
    | zero =>
      intro start qs ls hqs hls _
      have hq0 : qs = [] := List.eq_nil_of_length_eq_zero hqs
      subst hq0; simp [rowDDSum]
    | succ m ih =>
      intro start qs ls hqs hls hlr
      cases qs with
      | nil => simp at hqs
      | cons q qrs =>
        cases ls with
        | nil => simp at hls
        | cons lj ljs =>
          simp only [rowDDSum, absOrNeg_eq]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
          have hdot := dotLT_eq_fin_sum lRow lj hlRow (hlr lj (by simp))
          rw [hdot]
          have hih := ih (start + 1) qrs ljs (by simp at hqs; omega) (by simp at hls; omega)
            (fun r hr => hlr r (by simp [hr]))
          rw [hih]
          congr 1
          · simp only [beq_iff_eq]
          · apply Finset.sum_congr rfl; intro t _
            have hadd : start + 1 + t.val = start + (t.val + 1) := by omega
            rw [hadd]
  have h0 := hgen d 0 qRow L hq hL hL_rows
  rw [h0]
  simp only [zero_add]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  apply Finset.sum_congr rfl; intro j hj
  have hne : i.val ≠ j.val := fun heq => Finset.ne_of_mem_erase hj (Fin.ext heq.symm)
  simp [hne]

/-- Check symmetry + row lengths + Gershgorin DD of `(Q0, L, rowMargins)` at scale `S`. -/
def checkRowsDD (s2 : ℤ) (L : List (List ℤ)) : ℕ → List (List ℤ) → List (List ℤ) → List ℕ → Bool
  | _, [], [], [] => true
  | i, lRow :: ls, qRow :: qs, m :: ms =>
    (rowDDSum s2 i lRow 0 qRow L + s2 * (m : ℤ) ≤ 0) && checkRowsDD s2 L (i + 1) ls qs ms
  | _, _, _, _ => false

def checkQ0Sym (d : ℕ) (Q0 : List (List ℤ)) : Bool :=
  (List.range d).all (fun i =>
    (List.range d).all (fun j => (Q0.getD i []).getD j 0 == (Q0.getD j []).getD i 0))

def checkBlockDD (d S : ℕ) (Q0 L : List (List ℤ)) (rowMargins : List ℕ) : Bool :=
  (0 < S) && (Q0.length == d) && (L.length == d) && (rowMargins.length == d) &&
  Q0.all (fun r => r.length == d) &&
  L.all (fun r => r.length ≤ d) &&
  checkQ0Sym d Q0 &&
  checkRowsDD ((S : ℤ) ^ 2) L 0 L Q0 rowMargins

/-- Sparse rational delta matrix entry `(i, j, num, bnd)` representing `Delta i j = num / M_lcm`
    with `|num| ≤ bnd * M_lcm`. -/
abbrev DeltaEntry := ℕ × ℕ × ℤ × ℕ

def deltaFn (M_lcm : ℕ) (deltas : List DeltaEntry) {d : ℕ} (i j : Fin d) : ℚ :=
  ((deltas.filter (fun t => (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val))).map
    (fun t => (t.2.2.1 : ℚ) / (M_lcm : ℚ))).sum

def bndFn (deltas : List DeltaEntry) {d : ℕ} (i j : Fin d) : ℕ :=
  ((deltas.filter (fun t => (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val))).map
    (fun t => t.2.2.2)).sum

def checkBlockDeltas (d M_lcm : ℕ) (deltas : List DeltaEntry) (rowMargins : List ℕ) : Bool :=
  (0 < M_lcm) &&
  deltas.all (fun t => t.1 ≤ t.2.1 && t.2.1 < d && t.2.2.1.natAbs ≤ t.2.2.2 * M_lcm) &&
  (List.range d).all (fun i =>
    ((deltas.filter (fun t => t.1 == i || t.2.1 == i)).map (fun t => t.2.2.2)).sum ≤ rowMargins.getD i 0)

noncomputable def blockFormFull (d M_lcm : ℕ) (Q0 : List (List ℤ))
    (deltas : List DeltaEntry) (v : List SPoly) (ζ : Fin 5 → ℂ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d,
    ((((Q0.getD i.val []).getD j.val 0 : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
      pairInner (v.getD i.val []) (v.getD j.val []) ζ

lemma checkBlockDD_implies_rows {d : ℕ} (s2 : ℤ) (L Q0 : List (List ℤ)) (ms : List ℕ)
    (hL : L.length = d) (hQ : Q0.length = d) (hm : ms.length = d)
    (hchk : checkRowsDD s2 L 0 L Q0 ms = true) :
    ∀ i : Fin d, rowDDSum s2 i.val (L.getD i.val []) 0 (Q0.getD i.val []) L + s2 * (ms.getD i.val 0 : ℤ) ≤ 0 := by
  have hgen : ∀ (m start : ℕ) (ls qs : List (List ℤ)) (rs : List ℕ),
      ls.length = m → qs.length = m → rs.length = m →
      checkRowsDD s2 L start ls qs rs = true →
      ∀ t : Fin m, rowDDSum s2 (start + t.val) (ls.getD t.val []) 0 (qs.getD t.val []) L +
        s2 * (rs.getD t.val 0 : ℤ) ≤ 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _ _ t; exact Fin.elim0 t
    | succ m ih =>
      intro start ls qs rs hls hqs hrs hck t
      cases ls with | nil => simp at hls | cons lRow lrest =>
      cases qs with | nil => simp at hqs | cons qRow qrest =>
      cases rs with | nil => simp at hrs | cons mv mrest =>
      simp only [checkRowsDD, Bool.and_eq_true, decide_eq_true_eq] at hck
      refine Fin.cases ?_ ?_ t
      · simpa using hck.1
      · intro t'
        have hstep := ih (start + 1) lrest qrest mrest (by simp at hls; omega)
          (by simp at hqs; omega) (by simp at hrs; omega) hck.2 t'
        have hadd : start + 1 + t'.val = start + (t'.val + 1) := by omega
        simpa [hadd] using hstep
  intro i
  simpa using hgen d 0 L Q0 ms hL hQ hm hchk i

/-- **Block PSD Soundness Theorem**:
    If `checkBlockDD` and `checkBlockDeltas` both evaluate to `true` (checked by `rfl`),
    then `0 ≤ (blockFormFull d M_lcm Q0 deltas v ζ).re` for EVERY `ζ : Fin 5 → ℂ`! -/
theorem blockFormFull_re_nonneg (d S M_lcm : ℕ) (Q0 L : List (List ℤ))
    (deltas : List DeltaEntry) (rowMargins : List ℕ) (v : List SPoly)
    (hDD_chk : checkBlockDD d S Q0 L rowMargins = true)
    (hDel_chk : checkBlockDeltas d M_lcm deltas rowMargins = true)
    (ζ : Fin 5 → ℂ) :
    0 ≤ (blockFormFull d M_lcm Q0 deltas v ζ).re := by
  simp only [checkBlockDD, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hDD_chk
  rcases hDD_chk with ⟨⟨⟨⟨⟨⟨⟨hS, hQlen⟩, hLlen⟩, hmlen⟩, hQrows⟩, hLrows⟩, hQsym⟩, hRowsDD⟩
  simp only [checkBlockDeltas, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hDel_chk
  rcases hDel_chk with ⟨⟨hMpos, hDelAll⟩, hDelMargins⟩
  let q0Fn : Fin d → Fin d → ℤ := fun i j => (Q0.getD i.val []).getD j.val 0
  let lFn : Fin d → Fin d → ℤ := fun i j => (L.getD i.val []).getD j.val 0
  have hQ0_sym : ∀ i j : Fin d, q0Fn i j = q0Fn j i := by
    intro i j
    simp only [checkQ0Sym, List.all_eq_true, List.mem_range, beq_iff_eq] at hQsym
    exact hQsym i.val i.isLt j.val j.isLt
  have hDelta_sym : ∀ i j : Fin d, deltaFn M_lcm deltas i j = deltaFn M_lcm deltas j i := by
    intro i j; unfold deltaFn; congr 2; apply List.filter_congr; intro t _
    exact Bool.or_comm _ _
  have hDelta_bnd : ∀ i j : Fin d, |(deltaFn M_lcm deltas i j : ℝ)| ≤ (bndFn deltas i j : ℝ) := by
    intro i j
    unfold deltaFn bndFn
    have hMposR : (0 : ℝ) < (M_lcm : ℝ) := Nat.cast_pos.mpr hMpos
    have hlist : ∀ (l : List DeltaEntry),
        (∀ t ∈ l, t.2.2.1.natAbs ≤ t.2.2.2 * M_lcm) →
        |(((l.map (fun t => (t.2.2.1 : ℚ) / (M_lcm : ℚ))).sum : ℚ) : ℝ)| ≤
          (((l.map (fun t => t.2.2.2)).sum : ℕ) : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_div, Rat.cast_intCast,
          Rat.cast_natCast, Nat.cast_add]
        have ht := hl t (by simp)
        have ht_r : |(t.2.2.1 : ℝ) / (M_lcm : ℝ)| ≤ (t.2.2.2 : ℝ) := by
          rw [abs_div, abs_of_pos hMposR, div_le_iff₀ hMposR]
          have habs : (|t.2.2.1| : ℤ) = (t.2.2.1.natAbs : ℤ) := Int.abs_eq_natAbs _
          have hle_z : (|t.2.2.1| : ℤ) ≤ ((t.2.2.2 * M_lcm : ℕ) : ℤ) := by
            rw [habs]; exact_mod_cast ht
          have hcast : ((|t.2.2.1| : ℤ) : ℝ) ≤ (((t.2.2.2 * M_lcm : ℕ) : ℤ) : ℝ) := by exact_mod_cast hle_z
          simpa [Int.cast_abs] using hcast
        have hts := ih (fun x hx => hl x (by simp [hx]))
        exact (abs_add_le _ _).trans (add_le_add ht_r hts)
    exact hlist (deltas.filter (fun t => (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)))
      (fun t ht => (hDelAll t (List.mem_filter.mp ht).1).2)
  have hBnd_row : ∀ i : Fin d, ∑ j : Fin d, (bndFn deltas i j : ℤ) ≤ (rowMargins.getD i.val 0 : ℤ) := by
    intro i
    have hmarg : ((deltas.filter (fun t => t.1 == i.val || t.2.1 == i.val)).map (fun t => t.2.2.2)).sum ≤
        rowMargins.getD i.val 0 := by
      have hm := hDelMargins i.val (List.mem_range.mpr i.isLt)
      simpa using hm
    -- Prove ∑ j : Fin d, bndFn deltas i j ≤ sum of bnd over filtered deltas
    have hsum_le : ∑ j : Fin d, bndFn deltas i j ≤
        ((deltas.filter (fun t => t.1 == i.val || t.2.1 == i.val)).map (fun t => t.2.2.2)).sum := by
      have hgen : ∀ (l : List DeltaEntry),
          (∀ t ∈ l, t.1 ≤ t.2.1 ∧ t.2.1 < d) →
          ∑ j : Fin d, ((l.filter (fun t => (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val))).map
              (fun t => t.2.2.2)).sum ≤
            ((l.filter (fun t => t.1 == i.val || t.2.1 == i.val)).map (fun t => t.2.2.2)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons t ts ih =>
          have hts := ih (fun x hx => hl x (by simp [hx]))
          have ht := hl t (by simp)
          have hstep : ∑ j : Fin d,
              ((((t :: ts).filter (fun x => (x.1 == i.val && x.2.1 == j.val) || (x.1 == j.val && x.2.1 == i.val))).map
                (fun x => x.2.2.2)).sum) =
              (∑ j : Fin d, if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val) then t.2.2.2 else 0) +
              ∑ j : Fin d,
                (((ts.filter (fun x => (x.1 == i.val && x.2.1 == j.val) || (x.1 == j.val && x.2.1 == i.val))).map
                  (fun x => x.2.2.2)).sum) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            simp only [List.filter_cons]
            split_ifs <;> simp
          rw [hstep]
          simp only [List.filter_cons]
          by_cases hhit : (t.1 == i.val || t.2.1 == i.val) = true
          · simp only [hhit, ↓reduceIte, List.map_cons, List.sum_cons]
            have hsingle : (∑ j : Fin d,
                if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val) then t.2.2.2 else 0) ≤ t.2.2.2 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hhit
              rcases hhit with ht1 | ht2
              · have hle : ∑ j : Fin d,
                    (if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val) then t.2.2.2 else 0) ≤
                    ∑ j : Fin d, (if j = ⟨t.2.1, ht.2⟩ then t.2.2.2 else 0) := by
                  apply Finset.sum_le_sum; intro j _
                  split_ifs with h1 h2
                  · exact le_rfl
                  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
                    rcases h1 with ⟨_, h2j⟩ | ⟨h1j, h2i⟩
                    · exact absurd (Fin.ext h2j.symm) h2
                    · have : j.val = t.2.1 := by omega
                      exact absurd (Fin.ext this) h2
                  · exact Nat.zero_le _
                  · exact le_rfl
                exact hle.trans (by simp)
              · have hle : ∑ j : Fin d,
                    (if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val) then t.2.2.2 else 0) ≤
                    ∑ j : Fin d, (if j = ⟨t.1, by omega⟩ then t.2.2.2 else 0) := by
                  apply Finset.sum_le_sum; intro j _
                  split_ifs with h1 h2
                  · exact le_rfl
                  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
                    rcases h1 with ⟨h1i, h2j⟩ | ⟨h1j, _⟩
                    · have : j.val = t.1 := by omega
                      exact absurd (Fin.ext this) h2
                    · exact absurd (Fin.ext h1j.symm) h2
                  · exact Nat.zero_le _
                  · exact le_rfl
                exact hle.trans (by simp)
            omega
          · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
            have hzero : (∑ j : Fin d,
                if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val) then t.2.2.2 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              have hff : ((t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)) = false := by
                cases h1 : (t.1 == i.val) <;> cases h2 : (t.2.1 == i.val) <;> simp_all
              simp [hff]
            rw [hzero, zero_add]; exact hts
      exact hgen deltas (fun t ht => (hDelAll t ht).1)
    exact_mod_cast hsum_le.trans hmarg
  have hDD : ∀ i : Fin d,
      ((S : ℤ) ^ 2 * q0Fn i i - ∑ k : Fin d, lFn i k * lFn i k) -
        ∑ j ∈ Finset.univ.erase i,
          |((S : ℤ) ^ 2 * q0Fn i j - ∑ k : Fin d, lFn i k * lFn j k)| ≥
        (S : ℤ) ^ 2 * ∑ j : Fin d, (bndFn deltas i j : ℤ) := by
    intro i
    have hrow := checkBlockDD_implies_rows ((S : ℤ) ^ 2) L Q0 rowMargins hLlen hQlen hmlen hRowsDD i
    have hQi_mem : Q0.getD i.val [] ∈ Q0 := by
      have hi : i.val < Q0.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hLi_mem : L.getD i.val [] ∈ L := by
      have hi : i.val < L.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hrew := rowDDSum_eq_fin ((S : ℤ) ^ 2) i (L.getD i.val []) (Q0.getD i.val []) L
      (hQrows _ hQi_mem) hLlen (hLrows _ hLi_mem) hLrows
    rw [hrew] at hrow
    have hb := hBnd_row i
    have hS2_nn : (0 : ℤ) ≤ (S : ℤ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hb hS2_nn
    dsimp [q0Fn, lFn]
    linarith
  -- Swap sums over (i, j) and π ∈ S_5, then apply hermitian_form_nonneg_of_cholesky_dd at each π!
  unfold blockFormFull pairInner
  have hswap : (∑ i : Fin d, ∑ j : Fin d,
      (((q0Fn i j : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
        ∑ π : Equiv.Perm (Fin 5),
          (evalSPoly (v.getD i.val []) (fun k => ζ (π k)) *
              starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => ζ (π k))) +
           evalSPoly (v.getD i.val []) (fun k => starRingEnd ℂ (ζ (π k))) *
              starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => starRingEnd ℂ (ζ (π k)))))) =
      ∑ π : Equiv.Perm (Fin 5),
        ((∑ i : Fin d, ∑ j : Fin d,
            (((q0Fn i j : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
              evalSPoly (v.getD i.val []) (fun k => ζ (π k)) *
              starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => ζ (π k)))) +
         (∑ i : Fin d, ∑ j : Fin d,
            (((q0Fn i j : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
              evalSPoly (v.getD i.val []) (fun k => starRingEnd ℂ (ζ (π k))) *
              starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => starRingEnd ℂ (ζ (π k)))))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin d,
        (∑ j : Fin d, ∑ π : Equiv.Perm (Fin 5),
          (((q0Fn i j : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
            (evalSPoly (v.getD i.val []) (fun k => ζ (π k)) *
                starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => ζ (π k))) +
             evalSPoly (v.getD i.val []) (fun k => starRingEnd ℂ (ζ (π k))) *
                starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => starRingEnd ℂ (ζ (π k)))))) =
        ∑ π : Equiv.Perm (Fin 5), ∑ j : Fin d,
          (((q0Fn i j : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
            (evalSPoly (v.getD i.val []) (fun k => ζ (π k)) *
                starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => ζ (π k))) +
             evalSPoly (v.getD i.val []) (fun k => starRingEnd ℂ (ζ (π k))) *
                starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => starRingEnd ℂ (ζ (π k))))) :=
      fun _ => Finset.sum_comm
    -- Do it cleanly: swap j and π first, then i and π
    rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro π _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  change 0 ≤ (∑ i : Fin d, ∑ j : Fin d,
      (((q0Fn i j : ℚ) + deltaFn M_lcm deltas i j : ℚ) : ℂ) *
        ∑ π : Equiv.Perm (Fin 5),
          (evalSPoly (v.getD i.val []) (fun k => ζ (π k)) *
              starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => ζ (π k))) +
           evalSPoly (v.getD i.val []) (fun k => starRingEnd ℂ (ζ (π k))) *
              starRingEnd ℂ (evalSPoly (v.getD j.val []) (fun k => starRingEnd ℂ (ζ (π k)))))).re
  rw [hswap, Complex.re_sum]
  apply Finset.sum_nonneg; intro π _
  rw [Complex.add_re]
  exact add_nonneg
    (hermitian_form_nonneg_of_cholesky_dd q0Fn lFn (deltaFn M_lcm deltas) (bndFn deltas) S hS
      hQ0_sym hDelta_sym hDelta_bnd hDD (fun i => evalSPoly (v.getD i.val []) (fun k => ζ (π k))))
    (hermitian_form_nonneg_of_cholesky_dd q0Fn lFn (deltaFn M_lcm deltas) (bndFn deltas) S hS
      hQ0_sym hDelta_sym hDelta_bnd hDD (fun i => evalSPoly (v.getD i.val []) (fun k => starRingEnd ℂ (ζ (π k)))))

/-- Exact 4-Term LHS Identity:
    `2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ` expressed purely as 4 `pairInner` calls on tiny `SPoly`s! -/
def r0SPoly : SPoly :=
  [(50, ⟨1,0,1,0,1,0,1,0,1,0⟩),
   (-20, ⟨2,0,1,0,1,0,1,0,0,0⟩), (-20, ⟨2,0,1,0,1,0,0,0,1,0⟩),
   (-20, ⟨2,0,1,0,0,0,1,0,1,0⟩), (-20, ⟨2,0,0,0,1,0,1,0,1,0⟩), (-20, ⟨1,0,1,0,1,0,1,0,1,0⟩),
   (10, ⟨3,0,1,0,1,0,0,0,0,0⟩), (10, ⟨3,0,1,0,0,0,1,0,0,0⟩), (10, ⟨3,0,1,0,0,0,0,0,1,0⟩),
   (10, ⟨3,0,0,0,1,0,1,0,0,0⟩), (10, ⟨3,0,0,0,1,0,0,0,1,0⟩), (10, ⟨3,0,0,0,0,0,1,0,1,0⟩),
   (10, ⟨2,0,1,0,1,0,1,0,0,0⟩), (10, ⟨2,0,1,0,1,0,0,0,1,0⟩),
   (10, ⟨2,0,1,0,0,0,1,0,1,0⟩), (10, ⟨2,0,0,0,1,0,1,0,1,0⟩),
   (-5, ⟨4,0,1,0,0,0,0,0,0,0⟩), (-5, ⟨4,0,0,0,1,0,0,0,0,0⟩),
   (-5, ⟨4,0,0,0,0,0,1,0,0,0⟩), (-5, ⟨4,0,0,0,0,0,0,0,1,0⟩),
   (-5, ⟨3,0,1,0,1,0,0,0,0,0⟩), (-5, ⟨3,0,1,0,0,0,1,0,0,0⟩), (-5, ⟨3,0,1,0,0,0,0,0,1,0⟩),
   (-5, ⟨3,0,0,0,1,0,1,0,0,0⟩), (-5, ⟨3,0,0,0,1,0,0,0,1,0⟩), (-5, ⟨3,0,0,0,0,0,1,0,1,0⟩),
   (2, ⟨5,0,0,0,0,0,0,0,0,0⟩), (2, ⟨4,0,1,0,0,0,0,0,0,0⟩),
   (2, ⟨4,0,0,0,1,0,0,0,0,0⟩), (2, ⟨4,0,0,0,0,0,1,0,0,0⟩), (2, ⟨4,0,0,0,0,0,0,0,1,0⟩)]

def mulZ0SPoly (f : SPoly) : SPoly :=
  f.map (fun t => (t.1, ⟨t.2.a0 + 1, t.2.b0, t.2.a1, t.2.b1, t.2.a2, t.2.b2, t.2.a3, t.2.b3, t.2.a4, t.2.b4⟩))

def mulZ1SPoly (f : SPoly) : SPoly :=
  f.map (fun t => (t.1, ⟨t.2.a0, t.2.b0, t.2.a1 + 1, t.2.b1, t.2.a2, t.2.b2, t.2.a3, t.2.b3, t.2.a4, t.2.b4⟩))

def e5Z0SPoly : SPoly := [(1, ⟨2,0,1,0,1,0,1,0,1,0⟩)]

def wuniqSPoly : SPoly := [(1, ⟨3,2,0,1,0,0,0,0,0,0⟩), (-1, ⟨2,2,1,1,0,0,0,0,0,0⟩)]

lemma evalSPoly_r0SPoly (ζ : Fin 5 → ℂ) :
    evalSPoly r0SPoly ζ = R6Zeta ζ 0 := by
  simp [r0SPoly, R6Zeta, elemSym, evalSPoly, evalMon5]
  ring

lemma evalSPoly_mulZ0 (f : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly (mulZ0SPoly f) ζ = ζ 0 * evalSPoly f ζ := by
  induction f with
  | nil => simp [mulZ0SPoly, evalSPoly]
  | cons t ts ih =>
    rcases t with ⟨c, m⟩
    simp only [mulZ0SPoly, List.map_cons, evalSPoly_cons] at ih ⊢
    rw [ih]; unfold evalMon5; simp only [pow_succ]; ring

lemma evalSPoly_mulZ1 (f : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly (mulZ1SPoly f) ζ = ζ 1 * evalSPoly f ζ := by
  induction f with
  | nil => simp [mulZ1SPoly, evalSPoly]
  | cons t ts ih =>
    rcases t with ⟨c, m⟩
    simp only [mulZ1SPoly, List.map_cons, evalSPoly_cons] at ih ⊢
    rw [ih]; unfold evalMon5; simp only [pow_succ]; ring

lemma R6Zeta_comp_perm (ζ : Fin 5 → ℂ) (π : Equiv.Perm (Fin 5)) (j : Fin 5) :
    R6Zeta (fun k => ζ (π k)) j = R6Zeta ζ (π j) := by
  unfold R6Zeta
  rw [elemSym_comp_equiv 5 ζ π 5, elemSym_comp_equiv 5 ζ π 4, elemSym_comp_equiv 5 ζ π 3,
      elemSym_comp_equiv 5 ζ π 2, elemSym_comp_equiv 5 ζ π 1]

lemma sum_perm_apply0 (f : Fin 5 → ℝ) :
    ∑ π : Equiv.Perm (Fin 5), f (π 0) = 24 * ∑ j : Fin 5, f j := by
  have hbij : ∀ j : Fin 5,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0)).card := by
    intro j
    apply Finset.card_bij (fun π _ => Equiv.swap 0 j * π)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [Equiv.Perm.mul_apply, hπ]
    · intro π1 _ π2 _ h; exact mul_left_cancel h
    · intro σ hσ
      refine ⟨Equiv.swap 0 j * σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · simp [← mul_assoc]
  have hcard0 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0)).card = 24 := by
    have htot : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card =
        ∑ j : Fin 5, (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j)).card := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin 5))))
        (t := (Finset.univ : Finset (Fin 5))) (g := fun π => π 0) (fun _ _ => Finset.mem_univ _)
        (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1.symm
    have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    have hsum5 : ∑ j : Fin 5, (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j)).card =
        5 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0)).card := by
      simp_rw [hbij]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h120, hsum5] at htot
    omega
  have hfiber : ∀ j : Fin 5,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j)).card = 24 := fun j =>
    (hbij j).trans hcard0
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin 5) => π 0)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hc : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j), f (π 0) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j), f j := by
    apply Finset.sum_congr rfl; intro π hπ
    rw [(Finset.mem_filter.mp hπ).2]
  rw [hc, Finset.sum_const, hfiber j, nsmul_eq_mul]; norm_num

lemma sum_perm_apply01 (f : Fin 5 → Fin 5 → ℝ) :
    ∑ π : Equiv.Perm (Fin 5), f (π 0) (π 1) =
      6 * ∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j, f j k := by
  have hbij : ∀ j : Fin 5, ∀ k ∈ Finset.univ.erase j,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0 ∧ π 1 = 1)).card := by
    intro j k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hex : ∃ σ : Equiv.Perm (Fin 5), σ 0 = j ∧ σ 1 = k := by
      let s1 : Equiv.Perm (Fin 5) := Equiv.swap 0 j
      have hs1_1 : s1 1 ≠ j := by
        intro h; have := s1.injective (h.trans (Equiv.swap_apply_left 0 j).symm); exact absurd this (by decide)
      refine ⟨s1.trans (Equiv.swap (s1 1) k), ?_, ?_⟩
      · simp only [Equiv.trans_apply, s1, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hs1_1) hkj.symm
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    obtain ⟨σ, hσ0, hσ1⟩ := hex
    apply Finset.card_bij (fun π _ => σ⁻¹ * π)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact ⟨by simp [Equiv.Perm.mul_apply, hπ.1, ← hσ0], by simp [Equiv.Perm.mul_apply, hπ.2, ← hσ1]⟩
    · intro π1 _ π2 _ h; exact mul_left_cancel h
    · intro τ hτ
      refine ⟨σ * τ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact ⟨by simp [Equiv.Perm.mul_apply, hτ.1, hσ0], by simp [Equiv.Perm.mul_apply, hτ.2, hσ1]⟩
  have hmaps : ∀ j : Fin 5, ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j),
      π 1 ∈ Finset.univ.erase j := by
    intro j π hπ
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h1
    have h0 := (Finset.mem_filter.mp hπ).2
    have := π.injective (h1.trans h0.symm)
    exact absurd this (by decide)
  have hfilt : ∀ j k : Fin 5,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j)).filter
        (fun π : Equiv.Perm (Fin 5) => π 1 = k) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k) := by
    intro j k; ext π; simp
  have hcard01 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0 ∧ π 1 = 1)).card = 6 := by
    have htot : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card =
        ∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k)).card := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin 5))))
        (t := (Finset.univ : Finset (Fin 5))) (g := fun π => π 0) (fun _ _ => Finset.mem_univ _)
        (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      rw [← h1]
      apply Finset.sum_congr rfl; intro j _
      have h2 := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j))
        (t := Finset.univ.erase j) (g := fun π => π 1) (hmaps j) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hfilt] at h2
      exact h2.symm
    have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    have hsum20 : ∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k)).card =
        20 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0 ∧ π 1 = 1)).card := by
      calc ∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j,
              (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k)).card
          = ∑ j : Fin 5, ∑ _k ∈ Finset.univ.erase j,
              (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0 ∧ π 1 = 1)).card := by
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k hk
            exact hbij j k hk
        _ = ∑ _j : Fin 5, 4 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0 ∧ π 1 = 1)).card := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
        _ = 20 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = 0 ∧ π 1 = 1)).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    rw [h120, hsum20] at htot
    omega
  have hfiber : ∀ j : Fin 5, ∀ k ∈ Finset.univ.erase j,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k)).card = 6 := fun j k hk =>
    (hbij j k hk).trans hcard01
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin 5) => π 0)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin 5) => π 1) (hmaps j), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  rw [hfilt j k]
  have hc : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k), f (π 0) (π 1) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = j ∧ π 1 = k), f j k := by
    apply Finset.sum_congr rfl; intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨h0, h1⟩
    rw [h0, h1]
  rw [hc, Finset.sum_const, hfiber j k hk, nsmul_eq_mul]; norm_num

lemma pairInner_self_eq_two_mul_sum_norm_sq (f : SPoly) (ζ : Fin 5 → ℂ) :
    pairInner f f ζ = ((2 * ∑ π : Equiv.Perm (Fin 5), ‖evalSPoly f (fun k => ζ (π k))‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : ∀ (ξ : Fin 5 → ℂ),
      evalSPoly f (fun k => starRingEnd ℂ (ξ k)) = starRingEnd ℂ (evalSPoly f ξ) := by
    intro ξ
    induction f with
    | nil => simp [evalSPoly]
    | cons t ts ih =>
      rcases t with ⟨c, m⟩
      simp only [evalSPoly_cons, map_add, map_mul, map_intCast, evalMon5_conj_arg,
        starRingEnd_evalMon5, ih]
  unfold pairInner
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro π _
  rw [hconj, starRingEnd_self_apply]
  have hsq : evalSPoly f (fun k => ζ (π k)) * starRingEnd ℂ (evalSPoly f (fun k => ζ (π k))) =
      ((‖evalSPoly f (fun k => ζ (π k))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  have hsq2 : starRingEnd ℂ (evalSPoly f (fun k => ζ (π k))) * evalSPoly f (fun k => ζ (π k)) =
      ((‖evalSPoly f (fun k => ζ (π k))‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hsq]
  rw [hsq2]; push_cast; ring

/-- **4-Term Exact LHS Identity**:
    `2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ` equals an explicit integer linear combination
    of 4 `pairInner` evaluations on `mulZ0SPoly r0SPoly`, `mulZ1SPoly r0SPoly`, `e5Z0SPoly`, `wuniqSPoly`. -/
theorem lhs_eq_four_pairInners (ζ : Fin 5 → ℂ) :
    ((2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ : ℝ) : ℂ) =
      50 * pairInner (mulZ0SPoly r0SPoly) (mulZ0SPoly r0SPoly) ζ +
      200 * pairInner (mulZ1SPoly r0SPoly) (mulZ1SPoly r0SPoly) ζ -
      25000 * pairInner e5Z0SPoly e5Z0SPoly ζ -
      pairInner wuniqSPoly wuniqSPoly ζ := by
  have h1 : pairInner (mulZ0SPoly r0SPoly) (mulZ0SPoly r0SPoly) ζ =
      ((48 * ∑ j : Fin 5, ‖ζ j * R6Zeta ζ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [pairInner_self_eq_two_mul_sum_norm_sq]
    apply congrArg Complex.ofReal
    have hstep : ∀ π : Equiv.Perm (Fin 5),
        ‖evalSPoly (mulZ0SPoly r0SPoly) (fun k => ζ (π k))‖ ^ 2 = ‖ζ (π 0) * R6Zeta ζ (π 0)‖ ^ 2 := by
      intro π; rw [evalSPoly_mulZ0, evalSPoly_r0SPoly, R6Zeta_comp_perm]
    simp_rw [hstep]
    rw [sum_perm_apply0 (fun j => ‖ζ j * R6Zeta ζ j‖ ^ 2)]; ring
  have h2 : pairInner (mulZ1SPoly r0SPoly) (mulZ1SPoly r0SPoly) ζ =
      ((12 * ∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j, ‖ζ k * R6Zeta ζ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [pairInner_self_eq_two_mul_sum_norm_sq]
    apply congrArg Complex.ofReal
    have hstep : ∀ π : Equiv.Perm (Fin 5),
        ‖evalSPoly (mulZ1SPoly r0SPoly) (fun k => ζ (π k))‖ ^ 2 = ‖ζ (π 1) * R6Zeta ζ (π 0)‖ ^ 2 := by
      intro π; rw [evalSPoly_mulZ1, evalSPoly_r0SPoly, R6Zeta_comp_perm]
    simp_rw [hstep]
    rw [sum_perm_apply01 (fun j k => ‖ζ k * R6Zeta ζ j‖ ^ 2)]; ring
  have h3 : pairInner e5Z0SPoly e5Z0SPoly ζ =
      ((48 * ∑ j : Fin 5, ‖ζ j * elemSym 5 ζ 5‖ ^ 2 : ℝ) : ℂ) := by
    rw [pairInner_self_eq_two_mul_sum_norm_sq]
    apply congrArg Complex.ofReal
    have hstep : ∀ π : Equiv.Perm (Fin 5),
        ‖evalSPoly e5Z0SPoly (fun k => ζ (π k))‖ ^ 2 = ‖ζ (π 0) * elemSym 5 ζ 5‖ ^ 2 := by
      intro π
      have he5 : elemSym 5 (fun k => ζ (π k)) 5 = elemSym 5 ζ 5 := elemSym_comp_equiv 5 ζ π 5
      rw [← he5, elemSym5_five_eq_prod]
      congr 1
      simp only [e5Z0SPoly, evalSPoly, evalMon5, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      norm_num; ring
    simp_rw [hstep]
    rw [sum_perm_apply0 (fun j => ‖ζ j * elemSym 5 ζ 5‖ ^ 2)]; ring
  have h4 : pairInner wuniqSPoly wuniqSPoly ζ = ((WuniqZeta ζ : ℝ) : ℂ) := by
    unfold pairInner WuniqZeta
    push_cast
    apply Finset.sum_congr rfl; intro π _
    have hev : ∀ ξ : Fin 5 → ℂ, evalSPoly wuniqSPoly ξ =
        (ξ 0 - ξ 1) * ξ 0 ^ 2 * (starRingEnd ℂ (ξ 0)) ^ 2 * starRingEnd ℂ (ξ 1) := by
      intro ξ
      simp only [wuniqSPoly, evalSPoly, evalMon5, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      norm_num; ring
    rw [hev, hev]
    have hnorm : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, hnorm]
    simp only [starRingEnd_self_apply]
    push_cast; rfl
  rw [h1, h2, h3, h4]
  have hp11_U6 : p11Zeta ζ * U6Zeta ζ =
      (∑ j : Fin 5, ‖ζ j * R6Zeta ζ j‖ ^ 2) +
      (∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j, ‖ζ k * R6Zeta ζ j‖ ^ 2) -
      500 * ∑ j : Fin 5, ‖ζ j * elemSym 5 ζ 5‖ ^ 2 := by
    unfold p11Zeta U6Zeta
    have ha : (∑ k : Fin 5, ‖ζ k‖ ^ 2) * (∑ j : Fin 5, ‖R6Zeta ζ j‖ ^ 2) =
        (∑ j : Fin 5, ‖ζ j * R6Zeta ζ j‖ ^ 2) +
        (∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j, ‖ζ k * R6Zeta ζ j‖ ^ 2) := by
      rw [mul_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · rw [norm_mul, mul_pow]; ring
      · apply Finset.sum_congr rfl; intro k _; rw [norm_mul, mul_pow]; ring
    have hb : (∑ k : Fin 5, ‖ζ k‖ ^ 2) * (500 * ‖elemSym 5 ζ 5‖ ^ 2) =
        500 * ∑ j : Fin 5, ‖ζ j * elemSym 5 ζ 5‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; rw [norm_mul, mul_pow]; ring
    linarith
  rw [mul_assoc, hp11_U6]
  push_cast
  ring



/-! ### Part 9: Kronecker Big-Int Packing Verification (Zero Tree Writes, Pure Kernel Arithmetic) -/

def zeroMon : Mon5 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def idPerm5 : Perm5 := ⟨0, 1, 2, 3, 4⟩

/-- Force both an `Int` (including its inner `Nat`) and a `Nat` to raw kernel GMP literals
    before invoking continuation `k`, eliminating call-by-name thunk graphs. -/
def strictIntNat {α : Type} (z : ℤ) (n : ℕ) (k : ℤ → ℕ → α) : α :=
  match z, n with
  | .ofNat 0, 0 => k (.ofNat 0) 0
  | .ofNat 0, m + 1 => k (.ofNat 0) (m + 1)
  | .ofNat (a + 1), 0 => k (.ofNat (a + 1)) 0
  | .ofNat (a + 1), m + 1 => k (.ofNat (a + 1)) (m + 1)
  | .negSucc 0, 0 => k (.negSucc 0) 0
  | .negSucc 0, m + 1 => k (.negSucc 0) (m + 1)
  | .negSucc (a + 1), 0 => k (.negSucc (a + 1)) 0
  | .negSucc (a + 1), m + 1 => k (.negSucc (a + 1)) (m + 1)

lemma strictIntNat_eq {α : Type} (z : ℤ) (n : ℕ) (k : ℤ → ℕ → α) :
    strictIntNat z n k = k z n := by
  cases z with
  | ofNat a => cases a <;> cases n <;> rfl
  | negSucc a => cases a <;> cases n <;> rfl

def monBeq : Mon5 → Mon5 → Bool
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩, ⟨c0, d0, c1, d1, c2, d2, c3, d3, c4, d4⟩ =>
    Nat.beq a0 c0 && Nat.beq b0 d0 && Nat.beq a1 c1 && Nat.beq b1 d1 &&
    Nat.beq a2 c2 && Nat.beq b2 d2 && Nat.beq a3 c3 && Nat.beq b3 d3 &&
    Nat.beq a4 c4 && Nat.beq b4 d4

lemma monBeq_eq_true_iff (m1 m2 : Mon5) : monBeq m1 m2 = true ↔ m1 = m2 := by
  cases m1; cases m2; simp only [monBeq, Bool.and_eq_true, Nat.beq_eq, Mon5.mk.injEq]; tauto

lemma getD_eq_getElem_self {α : Type} :
    ∀ (l : List α) (d : α) (i : ℕ) (hi : i < l.length), l.getD i d = l[i]
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, d, i + 1, hi => getD_eq_getElem_self xs d i (Nat.lt_of_succ_lt_succ hi)

/-- Binary path value (MSB first) matching `FT.get` traversal order. -/
def BitPath.toNatAux : {n : ℕ} → BitPath n → ℕ → ℕ
  | 0, .nil, acc => acc
  | _ + 1, .cons b rest, acc =>
    match b with
    | false => BitPath.toNatAux rest (2 * acc)
    | true  => BitPath.toNatAux rest (2 * acc + 1)

def BitPath.toNat {n : ℕ} (p : BitPath n) : ℕ := BitPath.toNatAux p 0

lemma BitPath.toNatAux_shift :
    ∀ {n : ℕ} (p : BitPath n) (acc : ℕ),
      BitPath.toNatAux p acc = acc * 2 ^ n + BitPath.toNatAux p 0
  | 0, .nil, acc => by simp [BitPath.toNatAux]
  | n + 1, .cons b rest, acc => by
    cases b
    · simp only [BitPath.toNatAux]
      rw [BitPath.toNatAux_shift rest (2 * acc), BitPath.toNatAux_shift rest 0]; ring
    · simp only [BitPath.toNatAux]
      rw [BitPath.toNatAux_shift rest (2 * acc + 1), BitPath.toNatAux_shift rest 1]; ring

lemma BitPath.toNat_lt : ∀ {n : ℕ} (p : BitPath n), p.toNat < 2 ^ n
  | 0, .nil => by simp [BitPath.toNat, BitPath.toNatAux]
  | n + 1, .cons b rest => by
    have hlt : BitPath.toNatAux rest 0 < 2 ^ n := BitPath.toNat_lt rest
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    cases b
    · simp only [BitPath.toNat, BitPath.toNatAux]
      rw [BitPath.toNatAux_shift rest 0, zero_mul, zero_add]; omega
    · simp only [BitPath.toNat, BitPath.toNatAux]
      rw [BitPath.toNatAux_shift rest 1, one_mul]; omega

/-- Single-pass read-only tree lookup returning `(leaf, flatIndex)`. -/
def FT.getWithIdx {α : Type} : {n : ℕ} → BitPath n → FT α n → ℕ → α × ℕ
  | 0, .nil, .leaf v, acc => (v, acc)
  | _ + 1, .cons b rest, .node l r, acc =>
    match b with
    | false => FT.getWithIdx rest l (2 * acc)
    | true  => FT.getWithIdx rest r (2 * acc + 1)

lemma FT.getWithIdx_eq {α : Type} :
    ∀ {n : ℕ} (p : BitPath n) (t : FT α n) (acc : ℕ),
      FT.getWithIdx p t acc = (FT.get p t, BitPath.toNatAux p acc)
  | 0, .nil, .leaf _, _ => rfl
  | _ + 1, .cons b rest, .node l r, acc => by
    cases b
    · simp only [FT.getWithIdx, FT.get, Bool.false_eq_true, ↓reduceIte, BitPath.toNatAux]
      exact FT.getWithIdx_eq rest l (2 * acc)
    · simp only [FT.getWithIdx, FT.get, ↓reduceIte, BitPath.toNatAux]
      exact FT.getWithIdx_eq rest r (2 * acc + 1)

lemma FT.getWithIdx_zero {α : Type} {n : ℕ} (p : BitPath n) (t : FT α n) :
    FT.getWithIdx p t 0 = (FT.get p t, p.toNat) := FT.getWithIdx_eq p t 0

def FT.toList {α : Type} : {n : ℕ} → FT α n → List α
  | 0, .leaf v => [v]
  | _ + 1, .node l r => FT.toList l ++ FT.toList r

lemma FT.toList_length {α : Type} : ∀ {n : ℕ} (t : FT α n), (FT.toList t).length = 2 ^ n
  | 0, .leaf _ => rfl
  | n + 1, .node l r => by
    simp only [FT.toList, List.length_append, FT.toList_length l, FT.toList_length r]; ring

lemma list_getD_append_left {α : Type} (l1 l2 : List α) (d : α) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  rw [getD_eq_getElem_self (l1 ++ l2) d i (by simp; omega),
      getD_eq_getElem_self l1 d i hi, List.getElem_append_left hi]

lemma list_getD_append_right {α : Type} (l1 l2 : List α) (d : α) (i : ℕ)
    (hi : l1.length ≤ i) (hi2 : i - l1.length < l2.length) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  rw [getD_eq_getElem_self (l1 ++ l2) d i (by simp; omega),
      getD_eq_getElem_self l2 d (i - l1.length) hi2, List.getElem_append_right hi]

lemma FT.get_eq_toList_getD {α : Type} (d : α) :
    ∀ {n : ℕ} (p : BitPath n) (t : FT α n), FT.get p t = (FT.toList t).getD p.toNat d
  | 0, .nil, .leaf _ => rfl
  | n + 1, .cons b rest, .node l r => by
    have hlt : BitPath.toNatAux rest 0 < 2 ^ n := BitPath.toNat_lt rest
    have hl : (FT.toList l).length = 2 ^ n := FT.toList_length l
    have hr : (FT.toList r).length = 2 ^ n := FT.toList_length r
    cases b
    · simp only [FT.get, Bool.false_eq_true, ↓reduceIte, FT.toList, BitPath.toNat, BitPath.toNatAux]
      rw [BitPath.toNatAux_shift rest 0, zero_mul, zero_add,
          list_getD_append_left _ _ d _ (by rw [hl]; exact hlt)]
      exact FT.get_eq_toList_getD d rest l
    · simp only [FT.get, ↓reduceIte, FT.toList, BitPath.toNat, BitPath.toNatAux]
      rw [BitPath.toNatAux_shift rest 1, one_mul,
          list_getD_append_right _ _ d _ (by rw [hl]; omega) (by rw [hl, hr]; omega)]
      have hsub : 2 ^ n + BitPath.toNatAux rest 0 - (FT.toList l).length = rest.toNat := by
        rw [hl]; dsimp [BitPath.toNat]; omega
      rw [hsub]
      exact FT.get_eq_toList_getD d rest r

/-! #### Base-`2^w` Kronecker Packing & Unpacking Soundness -/

/-- Fast GMP bit-shifted multiplication `c * (2^w)^k`. -/
def shiftMul (w k : ℕ) : ℤ → ℤ
  | .ofNat n => Int.ofNat (Nat.shiftLeft n (w * k))
  | .negSucc n => -Int.ofNat (Nat.shiftLeft (n + 1) (w * k))

lemma nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

lemma shiftMul_eq (w k : ℕ) (c : ℤ) : shiftMul w k c = c * ((2 : ℤ) ^ w) ^ k := by
  cases c with
  | ofNat n =>
    simp only [shiftMul, nat_shiftLeft_eq, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_mul]
  | negSucc n =>
    simp only [shiftMul, nat_shiftLeft_eq, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, pow_mul]
    ring

def kronPack (w : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + Int.ofNat (Nat.shiftLeft 1 w) * kronPack w cs

lemma kronPack_eq_fin_sum (w : ℕ) (cs : List ℤ) :
    kronPack w cs = ∑ k : Fin cs.length, cs.getD k.val 0 * ((2 : ℤ) ^ w) ^ k.val := by
  induction cs with
  | nil => simp [kronPack]
  | cons c rest ih =>
    simp only [kronPack, nat_shiftLeft_eq, one_mul, Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih, List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _; ring

/-- **Fundamental Kronecker Uniqueness**: if `∑ c_k * (2^w)^k = 0` and every `|c_k| < 2^w`, then every `c_k = 0`. -/
lemma eq_zero_of_kronPack_eq_zero (w : ℕ) :
    ∀ (cs : List ℤ), (∀ c ∈ cs, |c| < (2 : ℤ) ^ w) → kronPack w cs = 0 → ∀ c ∈ cs, c = 0
  | [], _, _, _, h => nomatch h
  | c :: rest, hb, h0, x, hx => by
    have hBpos : (0 : ℤ) < (2 : ℤ) ^ w := by positivity
    simp only [kronPack, nat_shiftLeft_eq, one_mul, Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_ofNat] at h0
    have hc_lt : |c| < (2 : ℤ) ^ w := hb c (by simp)
    have hdvd : (2 : ℤ) ^ w ∣ c := ⟨-kronPack w rest, by linarith⟩
    have hc0 : c = 0 := by
      rcases hdvd with ⟨q, hq⟩
      by_cases hq0 : q = 0
      · rw [hq, hq0, mul_zero]
      · have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
        have habs : |c| = (2 : ℤ) ^ w * |q| := by
          rw [hq, abs_mul, abs_of_pos hBpos]
        nlinarith
    have hrest0 : kronPack w rest = 0 := by
      rw [hc0, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hBpos)
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hc0
    · exact eq_zero_of_kronPack_eq_zero w rest (fun y hy => hb y (by simp [hy])) hrest0 x hmem

lemma fin_eq_of_kron_eq {N : ℕ} (w : ℕ) (a b : Fin N → ℤ)
    (hb : ∀ k : Fin N, |a k - b k| < (2 : ℤ) ^ w)
    (heq : ∑ k : Fin N, a k * ((2 : ℤ) ^ w) ^ k.val = ∑ k : Fin N, b k * ((2 : ℤ) ^ w) ^ k.val) :
    ∀ k : Fin N, a k = b k := by
  let cs : List ℤ := List.ofFn (fun k : Fin N => a k - b k)
  have hlen : cs.length = N := List.length_ofFn
  have hmem : ∀ c ∈ cs, |c| < (2 : ℤ) ^ w := by
    intro c hc
    rw [List.mem_ofFn] at hc
    rcases hc with ⟨k, rfl⟩
    exact hb k
  have hpack0 : kronPack w cs = 0 := by
    rw [kronPack_eq_fin_sum]
    have hsum : ∑ k : Fin cs.length, cs.getD k.val 0 * ((2 : ℤ) ^ w) ^ k.val =
        ∑ k : Fin N, (a k - b k) * ((2 : ℤ) ^ w) ^ k.val := by
      refine Finset.sum_bij (fun k _ => ⟨k.val, hlen ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin N => x.val) h)
      · intro k _; exact ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        rw [getD_eq_getElem_self cs 0 k.val k.isLt]
        simp only [cs, List.getElem_ofFn]
    rw [hsum]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, heq, sub_self]
  intro k
  have hk_mem : a k - b k ∈ cs := by rw [List.mem_ofFn]; exact ⟨k, rfl⟩
  have h0 := eq_zero_of_kronPack_eq_zero w cs hmem hpack0 (a k - b k) hk_mem
  omega

/-- Fast checked signed base-`2^w` unpacking via `Nat.land` and `Nat.shiftRight`. -/
def unpackSignedChecked (w mask : ℕ) (halfB : ℤ) : ℕ → ℕ → Option (List ℤ)
  | 0, y => if y == 0 then some [] else none
  | n + 1, y =>
    match unpackSignedChecked w mask halfB n (Nat.shiftRight y w) with
    | none => none
    | some rest => some ((Int.ofNat (Nat.land y mask) - halfB) :: rest)

def kronOffset (w : ℕ) (halfB : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => halfB + Int.ofNat (Nat.shiftLeft 1 w) * kronOffset w halfB n

lemma kronOffset_eq_sum (w : ℕ) (halfB : ℤ) (n : ℕ) :
    kronOffset w halfB n = ∑ k : Fin n, halfB * ((2 : ℤ) ^ w) ^ k.val := by
  induction n with
  | zero => simp [kronOffset]
  | succ m ih =>
    simp only [kronOffset, nat_shiftLeft_eq, one_mul, Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring

lemma unpackSignedChecked_sound (w : ℕ) (hw : 1 ≤ w) :
    ∀ (n y : ℕ) (cs : List ℤ),
      unpackSignedChecked w (Nat.shiftLeft 1 w - 1) ((2 : ℤ) ^ (w - 1)) n y = some cs →
      cs.length = n ∧
      (∀ c ∈ cs, -((2 : ℤ) ^ (w - 1)) ≤ c ∧ c < (2 : ℤ) ^ (w - 1)) ∧
      kronPack w cs + kronOffset w ((2 : ℤ) ^ (w - 1)) n = (y : ℤ)
  | 0, y, cs, h => by
    simp only [unpackSignedChecked] at h
    by_cases hy : (y == 0) = true
    · simp only [hy, ↓reduceIte] at h
      simp only [Option.some.injEq] at h
      have hy0 : y = 0 := beq_iff_eq.mp hy
      subst hy0; subst h
      exact ⟨rfl, (fun _ hm => nomatch hm), by simp [kronPack, kronOffset]⟩
    · simp only [Bool.eq_false_iff.mpr hy, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | n + 1, y, cs, h => by
    simp only [unpackSignedChecked] at h
    cases hr : unpackSignedChecked w (Nat.shiftLeft 1 w - 1) ((2 : ℤ) ^ (w - 1)) n (Nat.shiftRight y w) with
    | none => rw [hr] at h; cases h
    | some rest =>
      rw [hr] at h; dsimp only at h
      have hcs : cs = (Int.ofNat (Nat.land y (Nat.shiftLeft 1 w - 1)) - (2 : ℤ) ^ (w - 1)) :: rest :=
        Option.some.inj h.symm
      subst hcs
      have ih := unpackSignedChecked_sound w hw n (Nat.shiftRight y w) rest hr
      have hland : Nat.land y (Nat.shiftLeft 1 w - 1) = y % 2 ^ w := by
        change y &&& (1 <<< w - 1) = y % 2 ^ w
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have hshr : Nat.shiftRight y w = y / 2 ^ w := Nat.shiftRight_eq_div_pow y w
      have h2w : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
        have : w = (w - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hmod_lt : ((y % 2 ^ w : ℕ) : ℤ) < (2 : ℤ) ^ w := by
        exact_mod_cast Nat.mod_lt y (by positivity : 0 < 2 ^ w)
      refine ⟨by simp [ih.1], ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · rw [hland, Int.ofNat_eq_natCast]
          have hnn : (0 : ℤ) ≤ ((y % 2 ^ w : ℕ) : ℤ) := Nat.cast_nonneg _
          constructor <;> linarith
        · exact ih.2.1 c hmem
      · rw [hland]
        simp only [kronPack, kronOffset, nat_shiftLeft_eq, one_mul, Int.ofNat_eq_natCast,
          Nat.cast_pow, Nat.cast_ofNat]
        have hdiv : ((y % 2 ^ w : ℕ) : ℤ) + (2 : ℤ) ^ w * ((Nat.shiftRight y w : ℕ) : ℤ) = (y : ℤ) := by
          rw [hshr]
          have hdm : y % 2 ^ w + 2 ^ w * (y / 2 ^ w) = y := Nat.mod_add_div y (2 ^ w)
          exact_mod_cast hdm
        linear_combination (2 : ℤ) ^ w * ih.2.2 + hdiv

/-- Unpack a signed Kronecker integer `pk` with bound `|a_k| < 2^(w-1)` directly into `List ℤ`. -/
def unpackSignedInt (w : ℕ) (n : ℕ) (pk : ℤ) : Option (List ℤ) :=
  let halfB : ℤ := (2 : ℤ) ^ (w - 1)
  match pk + kronOffset w halfB n with
  | .ofNat y => unpackSignedChecked w (Nat.shiftLeft 1 w - 1) halfB n y
  | .negSucc _ => none

lemma unpackSignedInt_eq_fin {n : ℕ} (w : ℕ) (hw : 1 ≤ w)
    (a : Fin n → ℤ) (pk : ℤ) (cs : List ℤ)
    (ha_bnd : ∀ k : Fin n, |a k| < (2 : ℤ) ^ (w - 1))
    (ha_pack : ∑ k : Fin n, a k * ((2 : ℤ) ^ w) ^ k.val = pk)
    (hunp : unpackSignedInt w n pk = some cs) :
    cs.length = n ∧ ∀ k : Fin n, cs.getD k.val 0 = a k := by
  unfold unpackSignedInt at hunp
  dsimp only at hunp
  cases hsum : pk + kronOffset w ((2 : ℤ) ^ (w - 1)) n with
  | negSucc _ => rw [hsum] at hunp; cases hunp
  | ofNat y =>
    rw [hsum] at hunp; dsimp only at hunp
    have hsd := unpackSignedChecked_sound w hw n y cs hunp
    refine ⟨hsd.1, ?_⟩
    have hpack_eq : kronPack w cs = pk := by
      have h1 : kronPack w cs + kronOffset w ((2 : ℤ) ^ (w - 1)) n = (y : ℤ) := hsd.2.2
      have h2 : pk + kronOffset w ((2 : ℤ) ^ (w - 1)) n = (y : ℤ) := hsum
      linarith
    have hsum_cs : ∑ k : Fin n, cs.getD k.val 0 * ((2 : ℤ) ^ w) ^ k.val = pk := by
      rw [← hpack_eq, kronPack_eq_fin_sum]
      refine Finset.sum_bij (fun k _ => ⟨k.val, hsd.1.symm ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin cs.length => x.val) h)
      · intro k _; exact ⟨⟨k.val, hsd.1 ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _; rfl
    have h2w : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
      have : w = (w - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hdiff_bnd : ∀ k : Fin n, |cs.getD k.val 0 - a k| < (2 : ℤ) ^ w := by
      intro k
      have hck_mem : cs.getD k.val 0 ∈ cs := by
        rw [getD_eq_getElem_self cs 0 k.val (hsd.1.symm ▸ k.isLt)]
        exact List.getElem_mem _
      have hck := hsd.2.1 _ hck_mem
      have hak := abs_lt.mp (ha_bnd k)
      rw [abs_lt]
      constructor <;> linarith
    exact fin_eq_of_kron_eq w (fun k => cs.getD k.val 0) a hdiff_bnd (hsum_cs.trans ha_pack.symm)

/-! #### Zero-Write Kronecker SPoly / Young / PairInner Packers -/

def listAbsSum : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + listAbsSum cs

lemma abs_le_listAbsSum : ∀ (l : List ℤ) (c : ℤ), c ∈ l → |c| ≤ (listAbsSum l : ℤ)
  | [], _, h => nomatch h
  | x :: xs, c, hc => by
    simp only [listAbsSum, Nat.cast_add]
    rcases List.mem_cons.mp hc with rfl | hmem
    · have : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
      omega
    · have := abs_le_listAbsSum xs c hmem
      omega

def packSPolyAux {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    SPoly → ℤ → ℕ → Option (ℤ × ℕ)
  | [], acc, ab => some (acc, ab)
  | (c, m) :: rest, acc, ab =>
    if c == 0 then packSPolyAux oracle reps w rest acc ab
    else
      match m with
      | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
        let m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        match FT.getWithIdx (oracle m') reps 0 with
        | (rep, idx) =>
          if monBeq rep m' then
            strictIntNat (Int.add acc (shiftMul w idx c)) (ab + c.natAbs)
              (packSPolyAux oracle reps w rest)
          else none

lemma packSPolyAux_sound {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    ∀ (f : SPoly) (acc pk : ℤ) (ab ab' : ℕ),
      packSPolyAux oracle reps w f acc ab = some (pk, ab') →
      ∃ cs : Fin (2 ^ n) → ℤ,
        (∀ k : Fin (2 ^ n), |cs k| ≤ ((ab' - ab : ℕ) : ℤ)) ∧
        ab ≤ ab' ∧
        acc + ∑ k : Fin (2 ^ n), cs k * ((2 : ℤ) ^ w) ^ k.val = pk ∧
        (∀ eval : Mon5 → ℂ,
          (f.map (fun t => (t.1 : ℂ) * eval t.2)).sum =
            ∑ k : Fin (2 ^ n), (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon))
  | [], acc, pk, ab, ab', h => by
    simp only [packSPolyAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨fun _ => 0, fun _ => by simp, le_rfl, by simp, fun _ => by simp⟩
  | (c, m) :: rest, acc, pk, ab, ab', h => by
    simp only [packSPolyAux] at h
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at h
      have hc : c = 0 := beq_iff_eq.mp hc0
      obtain ⟨cs, hb, hle, hpk, hev⟩ := packSPolyAux_sound oracle reps w rest acc pk ab ab' h
      refine ⟨cs, hb, hle, hpk, fun eval => ?_⟩
      simp only [List.map_cons, List.sum_cons, hc, Int.cast_zero, zero_mul, zero_add]
      exact hev eval
    · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h
      cases m with
      | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
        dsimp only at h
        set m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        set p := oracle m'
        rw [FT.getWithIdx_eq] at h; dsimp only at h
        by_cases hbeq : monBeq (FT.get p reps) m' = true
        · simp only [hbeq, ↓reduceIte] at h
          have hm_eq : FT.get p reps = m' := (monBeq_eq_true_iff _ _).mp hbeq
          rw [strictIntNat_eq] at h
          obtain ⟨cs', hb', hle', hpk', hev'⟩ :=
            packSPolyAux_sound oracle reps w rest (Int.add acc (shiftMul w p.toNat c)) pk (ab + c.natAbs) ab' h
          let idx : Fin (2 ^ n) := ⟨p.toNat, BitPath.toNat_lt p⟩
          let cs : Fin (2 ^ n) → ℤ := fun k => if k = idx then cs' k + c else cs' k
          refine ⟨cs, ?_, by omega, ?_, ?_⟩
          · intro k
            dsimp only [cs]
            split_ifs
            · have hk' := hb' k
              have hc_abs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
              have htri := abs_add_le (cs' k) c
              have hsub : ((ab' - ab : ℕ) : ℤ) = ((ab' - (ab + c.natAbs) : ℕ) : ℤ) + (c.natAbs : ℤ) := by omega
              linarith
            · have hk' := hb' k
              have hsub : ((ab' - (ab + c.natAbs) : ℕ) : ℤ) ≤ ((ab' - ab : ℕ) : ℤ) := by omega
              linarith
          · have hsum_cs : ∑ k : Fin (2 ^ n), cs k * ((2 : ℤ) ^ w) ^ k.val =
                (∑ k : Fin (2 ^ n), cs' k * ((2 : ℤ) ^ w) ^ k.val) + c * ((2 : ℤ) ^ w) ^ idx.val := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => cs k * ((2 : ℤ) ^ w) ^ k.val) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => cs' k * ((2 : ℤ) ^ w) ^ k.val) (Finset.mem_univ idx)]
              have hrest_eq : ∑ k ∈ Finset.univ.erase idx, cs k * ((2 : ℤ) ^ w) ^ k.val =
                  ∑ k ∈ Finset.univ.erase idx, cs' k * ((2 : ℤ) ^ w) ^ k.val := by
                apply Finset.sum_congr rfl; intro k hk
                simp [cs, Finset.ne_of_mem_erase hk]
              rw [hrest_eq]; simp [cs]; ring
            rw [hsum_cs, ← hpk']
            change acc + ((∑ k : Fin (2 ^ n), cs' k * ((2 : ℤ) ^ w) ^ k.val) + c * ((2 : ℤ) ^ w) ^ p.toNat) =
              (acc + shiftMul w p.toNat c) + ∑ k : Fin (2 ^ n), cs' k * ((2 : ℤ) ^ w) ^ k.val
            rw [shiftMul_eq]; ring
          · intro eval
            simp only [List.map_cons, List.sum_cons]
            rw [hev' eval]
            have hsum_ev : ∑ k : Fin (2 ^ n), (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon) =
                (∑ k : Fin (2 ^ n), (cs' k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon)) +
                (c : ℂ) * eval ((FT.toList reps).getD idx.val zeroMon) := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon)) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => (cs' k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon))
                    (Finset.mem_univ idx)]
              have hrest_eq : ∑ k ∈ Finset.univ.erase idx, (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon) =
                  ∑ k ∈ Finset.univ.erase idx, (cs' k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon) := by
                apply Finset.sum_congr rfl; intro k hk
                simp [cs, Finset.ne_of_mem_erase hk]
              rw [hrest_eq]; simp [cs]; ring
            rw [hsum_ev]
            have hget : (FT.toList reps).getD idx.val zeroMon = m' := by
              rw [← FT.get_eq_toList_getD zeroMon p reps, hm_eq]
            rw [hget]; ring
        · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Pack a pre-indexed `List (ℤ × BitPath n)` directly (zero oracle calls!). -/
def packIndexedAux {n : ℕ} (w : ℕ) : List (ℤ × BitPath n) → ℤ → ℕ → ℤ × ℕ
  | [], acc, ab => (acc, ab)
  | (c, p) :: rest, acc, ab =>
    strictIntNat (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs) (packIndexedAux w rest)

lemma packIndexedAux_sound {n : ℕ} (reps : FT Mon5 n) (w : ℕ) :
    ∀ (items : List (ℤ × BitPath n)) (acc : ℤ) (ab : ℕ),
      let res := packIndexedAux w items acc ab
      ∃ cs : Fin (2 ^ n) → ℤ,
        (∀ k : Fin (2 ^ n), |cs k| ≤ ((res.2 - ab : ℕ) : ℤ)) ∧
        ab ≤ res.2 ∧
        acc + ∑ k : Fin (2 ^ n), cs k * ((2 : ℤ) ^ w) ^ k.val = res.1 ∧
        (∀ eval : Mon5 → ℂ,
          (items.map (fun it => (it.1 : ℂ) * eval (FT.get it.2 reps))).sum =
            ∑ k : Fin (2 ^ n), (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon))
  | [], acc, ab =>
    ⟨fun _ => 0, fun _ => by simp [packIndexedAux], le_rfl, by simp [packIndexedAux], fun _ => by simp⟩
  | (c, p) :: rest, acc, ab => by
    have hres : packIndexedAux w ((c, p) :: rest) acc ab =
        packIndexedAux w rest (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs) := by
      simp only [packIndexedAux, strictIntNat_eq]
    obtain ⟨cs', hb', hle', hpk', hev'⟩ :=
      packIndexedAux_sound reps w rest (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs)
    let idx : Fin (2 ^ n) := ⟨p.toNat, BitPath.toNat_lt p⟩
    let cs : Fin (2 ^ n) → ℤ := fun k => if k = idx then cs' k + c else cs' k
    refine ⟨cs, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [hres]
      dsimp only [cs]
      split_ifs
      · have hk' := hb' k
        have hc_abs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
        have htri := abs_add_le (cs' k) c
        have hsub : (((packIndexedAux w rest (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs)).2 - ab : ℕ) : ℤ) =
            (((packIndexedAux w rest (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs)).2 - (ab + c.natAbs) : ℕ) : ℤ) +
            (c.natAbs : ℤ) := by omega
        linarith
      · have hk' := hb' k
        have hsub : (((packIndexedAux w rest (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs)).2 - (ab + c.natAbs) : ℕ) : ℤ) ≤
            (((packIndexedAux w rest (Int.add acc (shiftMul w p.toNat c)) (ab + c.natAbs)).2 - ab : ℕ) : ℤ) := by omega
        linarith
    · rw [hres]; omega
    · rw [hres, ← hpk']
      have hsum_cs : ∑ k : Fin (2 ^ n), cs k * ((2 : ℤ) ^ w) ^ k.val =
          (∑ k : Fin (2 ^ n), cs' k * ((2 : ℤ) ^ w) ^ k.val) + c * ((2 : ℤ) ^ w) ^ idx.val := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => cs k * ((2 : ℤ) ^ w) ^ k.val) (Finset.mem_univ idx),
            ← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => cs' k * ((2 : ℤ) ^ w) ^ k.val) (Finset.mem_univ idx)]
        have hrest_eq : ∑ k ∈ Finset.univ.erase idx, cs k * ((2 : ℤ) ^ w) ^ k.val =
            ∑ k ∈ Finset.univ.erase idx, cs' k * ((2 : ℤ) ^ w) ^ k.val := by
          apply Finset.sum_congr rfl; intro k hk
          simp [cs, Finset.ne_of_mem_erase hk]
        rw [hrest_eq]; simp [cs]; ring
      rw [hsum_cs]
      change acc + ((∑ k : Fin (2 ^ n), cs' k * ((2 : ℤ) ^ w) ^ k.val) + c * ((2 : ℤ) ^ w) ^ p.toNat) =
        (acc + shiftMul w p.toNat c) + ∑ k : Fin (2 ^ n), cs' k * ((2 : ℤ) ^ w) ^ k.val
      rw [shiftMul_eq]; ring
    · intro eval
      simp only [List.map_cons, List.sum_cons]
      rw [hev' eval]
      have hsum_ev : ∑ k : Fin (2 ^ n), (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon) =
          (∑ k : Fin (2 ^ n), (cs' k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon)) +
          (c : ℂ) * eval ((FT.toList reps).getD idx.val zeroMon) := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon)) (Finset.mem_univ idx),
            ← Finset.add_sum_erase Finset.univ (fun k : Fin (2 ^ n) => (cs' k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon))
              (Finset.mem_univ idx)]
        have hrest_eq : ∑ k ∈ Finset.univ.erase idx, (cs k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon) =
            ∑ k ∈ Finset.univ.erase idx, (cs' k : ℂ) * eval ((FT.toList reps).getD k.val zeroMon) := by
          apply Finset.sum_congr rfl; intro k hk
          simp [cs, Finset.ne_of_mem_erase hk]
        rw [hrest_eq]; simp [cs]; ring
      rw [hsum_ev, ← FT.get_eq_toList_getD zeroMon p reps]; ring

/-- Pack `scaleSPoly s (permSPoly p f)` directly without allocating an intermediate `SPoly`. -/
def packScaledPermAux {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ)
    (s : ℤ) (p : Perm5) : SPoly → ℤ → ℕ → Option (ℤ × ℕ)
  | [], acc, ab => some (acc, ab)
  | (c, m) :: rest, acc, ab =>
    let sc := s * c
    if sc == 0 then packScaledPermAux oracle reps w s p rest acc ab
    else
      match permMon p m with
      | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
        let m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        match FT.getWithIdx (oracle m') reps 0 with
        | (rep, idx) =>
          if monBeq rep m' then
            strictIntNat (Int.add acc (shiftMul w idx sc)) (ab + sc.natAbs)
              (packScaledPermAux oracle reps w s p rest)
          else none

lemma packScaledPermAux_eq_packSPoly {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n)
    (w : ℕ) (s : ℤ) (p : Perm5) :
    ∀ (f : SPoly) (acc : ℤ) (ab : ℕ),
      packScaledPermAux oracle reps w s p f acc ab =
        packSPolyAux oracle reps w (scaleSPoly s (permSPoly p f)) acc ab
  | [], _, _ => rfl
  | (c, m) :: rest, acc, ab => by
    simp only [packScaledPermAux, permSPoly, scaleSPoly, List.map_cons, packSPolyAux]
    by_cases hsc : (s * c == 0) = true
    · simp only [hsc, ↓reduceIte]
      exact packScaledPermAux_eq_packSPoly oracle reps w s p rest acc ab
    · simp only [Bool.eq_false_iff.mpr hsc, Bool.false_eq_true, ↓reduceIte]
      cases permMon p m with
      | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
        dsimp only
        cases FT.getWithIdx (oracle ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩) reps 0 with
        | mk rep idx =>
          dsimp only
          by_cases hmb : monBeq rep ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ = true
          · simp only [hmb, ↓reduceIte, strictIntNat_eq]
            exact packScaledPermAux_eq_packSPoly oracle reps w s p rest _ _
          · simp only [Bool.eq_false_iff.mpr hmb, Bool.false_eq_true, ↓reduceIte]

def packYoungLAux {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    YoungOp → SPoly → ℤ → ℕ → Option (ℤ × ℕ)
  | [], _, acc, ab => some (acc, ab)
  | (c, p, _) :: rest, f, acc, ab =>
    match packScaledPermAux oracle reps w c p f acc ab with
    | none => none
    | some (acc', ab') => packYoungLAux oracle reps w rest f acc' ab'

def packYoungRAux {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    YoungOp → SPoly → ℤ → ℕ → Option (ℤ × ℕ)
  | [], _, acc, ab => some (acc, ab)
  | (c, _, q) :: rest, f, acc, ab =>
    match packScaledPermAux oracle reps w c q f acc ab with
    | none => none
    | some (acc', ab') => packYoungRAux oracle reps w rest f acc' ab'

lemma packSPolyAux_append {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    ∀ (f1 f2 : SPoly) (acc : ℤ) (ab : ℕ),
      packSPolyAux oracle reps w (f1 ++ f2) acc ab =
        match packSPolyAux oracle reps w f1 acc ab with
        | none => none
        | some (acc', ab') => packSPolyAux oracle reps w f2 acc' ab'
  | [], f2, acc, ab => rfl
  | (c, m) :: rest, f2, acc, ab => by
    simp only [List.cons_append, packSPolyAux]
    by_cases hc : (c == 0) = true
    · simp only [hc, ↓reduceIte]
      exact packSPolyAux_append oracle reps w rest f2 acc ab
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      cases m with
      | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
        dsimp only
        cases FT.getWithIdx (oracle ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩) reps 0 with
        | mk rep idx =>
          dsimp only
          by_cases hmb : monBeq rep ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ = true
          · simp only [hmb, ↓reduceIte, strictIntNat_eq]
            exact packSPolyAux_append oracle reps w rest f2 _ _
          · simp only [Bool.eq_false_iff.mpr hmb, Bool.false_eq_true, ↓reduceIte]

lemma packYoungLAux_eq {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    ∀ (op : YoungOp) (f : SPoly) (acc : ℤ) (ab : ℕ),
      packYoungLAux oracle reps w op f acc ab =
        packSPolyAux oracle reps w (applyYoungL op f) acc ab
  | [], _, _, _ => rfl
  | (c, p, q) :: rest, f, acc, ab => by
    simp only [packYoungLAux, applyYoungL, List.flatMap_cons, packSPolyAux_append,
      packScaledPermAux_eq_packSPoly]
    cases packSPolyAux oracle reps w (scaleSPoly c (permSPoly p f)) acc ab with
    | none => rfl
    | some res => exact packYoungLAux_eq oracle reps w rest f res.1 res.2

lemma packYoungRAux_eq {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ) :
    ∀ (op : YoungOp) (f : SPoly) (acc : ℤ) (ab : ℕ),
      packYoungRAux oracle reps w op f acc ab =
        packSPolyAux oracle reps w (applyYoungR op f) acc ab
  | [], _, _, _ => rfl
  | (c, p, q) :: rest, f, acc, ab => by
    simp only [packYoungRAux, applyYoungR, List.flatMap_cons, packSPolyAux_append,
      packScaledPermAux_eq_packSPoly]
    cases packSPolyAux oracle reps w (scaleSPoly c (permSPoly q f)) acc ab with
    | none => rfl
    | some res => exact packYoungRAux_eq oracle reps w rest f res.1 res.2

/-! #### `S_5` Symmetrizer Invariance Shortcut & Basis Verification -/

def checkNodupPerm5 : List Perm5 → Bool
  | [] => true
  | p :: ps => ps.all (fun q => p != q) && checkNodupPerm5 ps

lemma nodup_of_checkNodupPerm5 (l : List Perm5) (h : checkNodupPerm5 l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    simp only [checkNodupPerm5, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hp => h.1 p hp rfl, ih h.2⟩

lemma Perm5.toEquiv_eq_iff (p q : Perm5) (hp : p.isValid = true) (hq : q.isValid = true) :
    p.toEquiv hp = q.toEquiv hq ↔ p = q := by
  constructor
  · intro heq
    have hfn : ∀ k : Fin 5, p.fn k = q.fn k := fun k => by
      have := congrArg (fun e : Equiv.Perm (Fin 5) => e k) heq
      simpa [Perm5.toEquiv] using this
    cases p; cases q
    have h0 := hfn 0; have h1 := hfn 1; have h2 := hfn 2; have h3 := hfn 3; have h4 := hfn 4
    simp only [Perm5.fn] at h0 h1 h2 h3 h4
    subst h0; subst h1; subst h2; subst h3; subst h4; rfl
  · intro h; subst h; rfl

def checkS5Op (op : YoungOp) : Bool :=
  op.isValid && (op.length == 120) && op.all (fun t => t.1 == 1) &&
    checkNodupPerm5 (op.map (fun t => t.2.1))

lemma evalSPoly_applyYoungL_of_S5 (op : YoungOp) (h5 : checkS5Op op = true)
    (f : SPoly) (ζ : Fin 5 → ℂ) :
    evalSPoly (applyYoungL op f) ζ = ∑ π : Equiv.Perm (Fin 5), evalSPoly f (fun k => ζ (π k)) := by
  simp only [checkS5Op, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h5
  rcases h5 with ⟨⟨⟨hopValid, hlen⟩, hall1⟩, hnodup_b⟩
  have hnodup : (op.map (fun t => t.2.1)).Nodup := nodup_of_checkNodupPerm5 _ hnodup_b
  have hval : ∀ t ∈ op, t.2.1.isValid = true := by
    intro t ht
    simp only [YoungOp.isValid, List.all_eq_true] at hopValid
    have hinv := hopValid t ht
    simp [Perm5.isInvPair, Bool.and_eq_true] at hinv
    exact hinv.1.1.1.1.1.1
  let toPerm : (t : ℤ × Perm5 × Perm5) → t ∈ op → Equiv.Perm (Fin 5) :=
    fun t ht => (t.2.1.toEquiv (hval t ht)).symm
  let permList : List (Equiv.Perm (Fin 5)) := op.attach.map (fun x => toPerm x.1 x.2)
  have hperm_len : permList.length = 120 := by simp [permList, hlen]
  have hperm_nodup : permList.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.val < op.length := by simpa [permList] using i.isLt
    have hj : j.val < op.length := by simpa [permList] using j.isLt
    have hget : toPerm op[i.val] (List.getElem_mem hi) = toPerm op[j.val] (List.getElem_mem hj) := by
      simpa [permList] using hij
    have heq_e : op[i.val].2.1.toEquiv (hval _ (List.getElem_mem hi)) =
        op[j.val].2.1.toEquiv (hval _ (List.getElem_mem hj)) := Equiv.symm_bijective.injective hget
    have heq_p : op[i.val].2.1 = op[j.val].2.1 := (Perm5.toEquiv_eq_iff _ _ _ _).mp heq_e
    have hnd := (List.nodup_iff_injective_get.mp hnodup)
    have hidx : (⟨i.val, by simpa using hi⟩ : Fin (op.map (fun t => t.2.1)).length) =
        ⟨j.val, by simpa using hj⟩ := hnd (by simpa using heq_p)
    have hval_eq : i.val = j.val := congrArg (fun x : Fin (op.map (fun t => t.2.1)).length => x.val) hidx
    exact Fin.ext hval_eq
  have hfinset_eq : permList.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hperm_nodup, hperm_len, Fintype.card_perm, Fintype.card_fin]
    decide
  have hsum_eq : evalSPoly (applyYoungL op f) ζ =
      (permList.map (fun π => evalSPoly f (fun k => ζ (π k)))).sum := by
    have hgen : ∀ (l : YoungOp) (hl : ∀ t ∈ l, t ∈ op),
        evalSPoly (applyYoungL l f) ζ =
          ((l.attach.map (fun x => toPerm x.1 (hl x.1 x.2))).map
            (fun π => evalSPoly f (fun k => ζ (π k)))).sum := by
      intro l hl
      induction l with
      | nil => simp [applyYoungL, evalSPoly]
      | cons t ts ih =>
        have ht : t ∈ op := hl t (by simp)
        have hc1 : t.1 = 1 := hall1 t ht
        simp only [applyYoungL, List.flatMap_cons, evalSPoly_append, List.attach_cons,
          List.map_cons, List.sum_cons]
        rw [evalSPoly_scaleSPoly, hc1, Int.cast_one, one_mul,
            evalSPoly_permSPoly t.2.1 (hval t ht)]
        change _ + evalSPoly (applyYoungL ts f) ζ = _
        rw [ih (fun x hx => hl x (by simp [hx]))]
        congr 1; simp only [List.map_map]; rfl
    exact hgen op (fun _ h => h)
  rw [hsum_eq, ← List.sum_toFinset _ hperm_nodup, hfinset_eq]

lemma evalSPoly_applyYoungR_of_S5_gen (op : YoungOp) (h5 : checkS5Op op = true)
    (v g : SPoly)
    (hgen : ∀ ζ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly v ζ = evalSPoly (applyYoungL op g) ζ)
    (ζ : Fin 5 → ℂ) :
    evalSPoly (applyYoungR op v) ζ = (120 : ℂ) * evalSPoly v ζ := by
  have hinv : ∀ (σ : Equiv.Perm (Fin 5)) (ξ : Fin 5 → ℂ),
      evalSPoly v (fun k => ξ (σ k)) = evalSPoly v ξ := by
    intro σ ξ
    have h1 := hgen (fun k => ξ (σ k))
    have h2 := hgen ξ
    rw [evalSPoly_applyYoungL_of_S5 op h5] at h1 h2
    have hsum : ∑ π : Equiv.Perm (Fin 5), evalSPoly g (fun k => ξ (σ (π k))) =
        ∑ π : Equiv.Perm (Fin 5), evalSPoly g (fun k => ξ (π k)) :=
      Equiv.sum_comp (Equiv.mulLeft σ) (fun π => evalSPoly g (fun k => ξ (π k)))
    have h24 : (24 : ℂ) * evalSPoly v (fun k => ξ (σ k)) = (24 : ℂ) * evalSPoly v ξ := by
      rw [h1, h2, hsum]
    exact mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0) h24
  simp only [checkS5Op, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h5
  rcases h5 with ⟨⟨⟨hopValid, hlen⟩, hall1⟩, _⟩
  have hvalR : ∀ t ∈ op, t.2.2.isValid = true := by
    intro t ht
    simp only [YoungOp.isValid, List.all_eq_true] at hopValid
    have hinvp := hopValid t ht
    simp [Perm5.isInvPair, Bool.and_eq_true] at hinvp
    exact hinvp.1.1.1.1.1.2
  have hgenR : ∀ (l : YoungOp),
      (∀ t ∈ l, t.1 = 1 ∧ t.2.2.isValid = true) →
      evalSPoly (applyYoungR l v) ζ = (l.length : ℂ) * evalSPoly v ζ := by
    intro l hl
    induction l with
    | nil => simp [applyYoungR, evalSPoly]
    | cons t ts ih =>
      have ht := hl t (by simp)
      simp only [applyYoungR, List.flatMap_cons, evalSPoly_append, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      change evalSPoly (scaleSPoly t.1 (permSPoly t.2.2 v)) ζ + evalSPoly (applyYoungR ts v) ζ = _
      rw [evalSPoly_scaleSPoly, ht.1, Int.cast_one, one_mul,
          evalSPoly_permSPoly t.2.2 ht.2, hinv (t.2.2.toEquiv ht.2).symm ζ,
          ih (fun x hx => hl x (by simp [hx]))]
      ring
  rw [hgenR op (fun t ht => ⟨hall1 t ht, hvalR t ht⟩), hlen]
  norm_num

/-- Generator term `(c, orbIdx, tau, tauInv, tauPos)` with `tauPos` indexing into block's `tauList`. -/
abbrev GenTerm := ℤ × ℕ × Perm5 × Perm5 × ℕ

def expandGen (M_orbs : List Mon5) (g : List GenTerm) : SPoly :=
  g.map (fun t => (t.1, permMon t.2.2.1 (M_orbs.getD t.2.1 zeroMon)))

def indexedToSPoly (secReps : FT Mon5 11) (items : List (ℤ × BitPath 11)) : SPoly :=
  items.map (fun it => (it.1, FT.get it.2 secReps))

/-- Kronecker basis checker (`w = 18`, `2^18 = 262144`) — ZERO tree writes! -/
def checkBasisRowKron (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5)
    (vi : SPoly) (gi : List GenTerm) (yi : List (ℤ × BitPath 11)) : Bool :=
  gi.all (fun t => Perm5.isInvPair t.2.2.1 t.2.2.2.1 && (t.2.1 < M_orbs.length) &&
      (tauList.getD t.2.2.2.2 idPerm5 == t.2.2.2.1) && (t.2.2.2.2 < tauList.length)) &&
  (match packSPolyAux secOracle secReps 18 (scaleSPoly 24 vi) 0 0,
         packYoungLAux secOracle secReps 18 op (expandGen M_orbs gi) 0 0 with
   | some (p1, a1), some (p2, a2) => (p1 == p2) && (a1 + a2 < 262144)
   | _, _ => false) &&
  (match packYoungRAux secOracle secReps 18 op vi 0 0 with
   | some (p3, a3) =>
     let res4 := packIndexedAux 18 yi 0 0
     (p3 == res4.1) && (a3 + res4.2 < 262144)
   | none => false)

def checkBasisRowKron5 (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5)
    (vi : SPoly) (gi : List GenTerm) (yi : List (ℤ × BitPath 11)) : Bool :=
  gi.all (fun t => Perm5.isInvPair t.2.2.1 t.2.2.2.1 && (t.2.1 < M_orbs.length) &&
      (tauList.getD t.2.2.2.2 idPerm5 == t.2.2.2.1) && (t.2.2.2.2 < tauList.length)) &&
  (match packSPolyAux secOracle secReps 18 (scaleSPoly 24 vi) 0 0,
         packYoungLAux secOracle secReps 18 op (expandGen M_orbs gi) 0 0 with
   | some (p1, a1), some (p2, a2) => (p1 == p2) && (a1 + a2 < 262144)
   | _, _ => false) &&
  (match packSPolyAux secOracle secReps 18 (scaleSPoly 120 vi) 0 0 with
   | some (p3, a3) =>
     let res4 := packIndexedAux 18 yi 0 0
     (p3 == res4.1) && (a3 + res4.2 < 262144)
   | none => false)

def checkBasisRowsKron (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5) :
    List SPoly → List (List GenTerm) → List (List (ℤ × BitPath 11)) → Bool
  | [], [], [] => true
  | vi :: vs, gi :: gs, yi :: ys =>
    checkBasisRowKron secOracle secReps M_orbs op tauList vi gi yi &&
      checkBasisRowsKron secOracle secReps M_orbs op tauList vs gs ys
  | _, _, _ => false

def checkBasisRowsKron5 (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5) :
    List SPoly → List (List GenTerm) → List (List (ℤ × BitPath 11)) → Bool
  | [], [], [] => true
  | vi :: vs, gi :: gs, yi :: ys =>
    checkBasisRowKron5 secOracle secReps M_orbs op tauList vi gi yi &&
      checkBasisRowsKron5 secOracle secReps M_orbs op tauList vs gs ys
  | _, _, _ => false

lemma evalSPoly_eq_of_pack_eq {n : ℕ} (oracle : Mon5 → BitPath n) (reps : FT Mon5 n) (w : ℕ)
    (f1 f2 : SPoly) (p1 p2 : ℤ) (a1 a2 : ℕ)
    (h1 : packSPolyAux oracle reps w f1 0 0 = some (p1, a1))
    (h2 : packSPolyAux oracle reps w f2 0 0 = some (p2, a2))
    (hp : p1 = p2) (hab : ((a1 + a2 : ℕ) : ℤ) < (2 : ℤ) ^ w) (ζ : Fin 5 → ℂ) :
    evalSPoly f1 ζ = evalSPoly f2 ζ := by
  obtain ⟨c1, hb1, _, hpk1, hev1⟩ := packSPolyAux_sound oracle reps w f1 0 p1 0 a1 h1
  obtain ⟨c2, hb2, _, hpk2, hev2⟩ := packSPolyAux_sound oracle reps w f2 0 p2 0 a2 h2
  simp only [Nat.sub_zero, zero_add] at hb1 hb2 hpk1 hpk2
  have hceq : ∀ k : Fin (2 ^ n), c1 k = c2 k :=
    fin_eq_of_kron_eq w c1 c2
      (fun k => by
        have htri : |c1 k - c2 k| ≤ |c1 k| + |c2 k| := abs_sub _ _
        have h1k := hb1 k; have h2k := hb2 k
        push_cast at hab; linarith)
      (by rw [hpk1, hpk2, hp])
  unfold evalSPoly
  rw [hev1 (fun m => evalMon5 m ζ), hev2 (fun m => evalMon5 m ζ)]
  apply Finset.sum_congr rfl; intro k _; rw [hceq k]

lemma evalSPoly_eq_indexed_of_pack_eq (oracle : Mon5 → BitPath 11) (reps : FT Mon5 11) (w : ℕ)
    (f1 : SPoly) (items : List (ℤ × BitPath 11)) (p1 : ℤ) (a1 : ℕ)
    (h1 : packSPolyAux oracle reps w f1 0 0 = some (p1, a1))
    (hp : p1 = (packIndexedAux w items 0 0).1)
    (hab : ((a1 + (packIndexedAux w items 0 0).2 : ℕ) : ℤ) < (2 : ℤ) ^ w) (ζ : Fin 5 → ℂ) :
    evalSPoly f1 ζ = evalSPoly (indexedToSPoly reps items) ζ := by
  obtain ⟨c1, hb1, _, hpk1, hev1⟩ := packSPolyAux_sound oracle reps w f1 0 p1 0 a1 h1
  obtain ⟨c2, hb2, _, hpk2, hev2⟩ := packIndexedAux_sound reps w items 0 0
  simp only [Nat.sub_zero, zero_add] at hb1 hb2 hpk1 hpk2
  have hceq : ∀ k : Fin (2 ^ 11), c1 k = c2 k :=
    fin_eq_of_kron_eq w c1 c2
      (fun k => by
        have htri : |c1 k - c2 k| ≤ |c1 k| + |c2 k| := abs_sub _ _
        have h1k := hb1 k; have h2k := hb2 k
        push_cast at hab; linarith)
      (by rw [hpk1, hpk2, hp])
  unfold evalSPoly indexedToSPoly
  rw [List.map_map]
  change (f1.map (fun t => (t.1 : ℂ) * evalMon5 t.2 ζ)).sum =
    (items.map (fun it => (it.1 : ℂ) * evalMon5 (FT.get it.2 reps) ζ)).sum
  rw [hev1 (fun m => evalMon5 m ζ), hev2 (fun m => evalMon5 m ζ)]
  apply Finset.sum_congr rfl; intro k _; rw [hceq k]

lemma checkBasisRowKron_sound (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5)
    (vi : SPoly) (gi : List GenTerm) (yi : List (ℤ × BitPath 11))
    (hchk : checkBasisRowKron secOracle secReps M_orbs op tauList vi gi yi = true) :
    (∀ t ∈ gi, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
        tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length) ∧
    (∀ ζ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly vi ζ = evalSPoly (applyYoungL op (expandGen M_orbs gi)) ζ) ∧
    (∀ ζ : Fin 5 → ℂ, evalSPoly (applyYoungR op vi) ζ = evalSPoly (indexedToSPoly secReps yi) ζ) := by
  simp only [checkBasisRowKron, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hinv, hL⟩, hR⟩
  refine ⟨fun t ht => ⟨(hinv t ht).1.1.1, (hinv t ht).1.1.2, (hinv t ht).1.2, (hinv t ht).2⟩, ?_, ?_⟩
  · intro ζ
    rw [packYoungLAux_eq] at hL
    cases h1 : packSPolyAux secOracle secReps 18 (scaleSPoly 24 vi) 0 0 with
    | none => rw [h1] at hL; simp at hL
    | some r1 =>
      rw [h1] at hL
      cases h2 : packSPolyAux secOracle secReps 18 (applyYoungL op (expandGen M_orbs gi)) 0 0 with
      | none => rw [h2] at hL; simp at hL
      | some r2 =>
        rw [h2] at hL; dsimp only at hL
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
        have heq := evalSPoly_eq_of_pack_eq secOracle secReps 18 _ _ r1.1 r2.1 r1.2 r2.2 h1 h2 hL.1
          (by exact_mod_cast hL.2) ζ
        rw [evalSPoly_scaleSPoly] at heq
        simpa using heq
  · intro ζ
    rw [packYoungRAux_eq] at hR
    cases h3 : packSPolyAux secOracle secReps 18 (applyYoungR op vi) 0 0 with
    | none => rw [h3] at hR; simp at hR
    | some r3 =>
      rw [h3] at hR; dsimp only at hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
      exact evalSPoly_eq_indexed_of_pack_eq secOracle secReps 18 _ yi r3.1 r3.2 h3 hR.1
        (by exact_mod_cast hR.2) ζ

lemma checkBasisRowKron5_sound (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (h5 : checkS5Op op = true) (tauList : List Perm5)
    (vi : SPoly) (gi : List GenTerm) (yi : List (ℤ × BitPath 11))
    (hchk : checkBasisRowKron5 secOracle secReps M_orbs op tauList vi gi yi = true) :
    (∀ t ∈ gi, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
        tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length) ∧
    (∀ ζ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly vi ζ = evalSPoly (applyYoungL op (expandGen M_orbs gi)) ζ) ∧
    (∀ ζ : Fin 5 → ℂ, evalSPoly (applyYoungR op vi) ζ = evalSPoly (indexedToSPoly secReps yi) ζ) := by
  simp only [checkBasisRowKron5, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hinv, hL⟩, hR⟩
  have hgen : ∀ ζ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly vi ζ = evalSPoly (applyYoungL op (expandGen M_orbs gi)) ζ := by
    intro ζ
    rw [packYoungLAux_eq] at hL
    cases h1 : packSPolyAux secOracle secReps 18 (scaleSPoly 24 vi) 0 0 with
    | none => rw [h1] at hL; simp at hL
    | some r1 =>
      rw [h1] at hL
      cases h2 : packSPolyAux secOracle secReps 18 (applyYoungL op (expandGen M_orbs gi)) 0 0 with
      | none => rw [h2] at hL; simp at hL
      | some r2 =>
        rw [h2] at hL; dsimp only at hL
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
        have heq := evalSPoly_eq_of_pack_eq secOracle secReps 18 _ _ r1.1 r2.1 r1.2 r2.2 h1 h2 hL.1
          (by exact_mod_cast hL.2) ζ
        rw [evalSPoly_scaleSPoly] at heq
        simpa using heq
  refine ⟨fun t ht => ⟨(hinv t ht).1.1.1, (hinv t ht).1.1.2, (hinv t ht).1.2, (hinv t ht).2⟩, hgen, ?_⟩
  intro ζ
  rw [evalSPoly_applyYoungR_of_S5_gen op h5 vi (expandGen M_orbs gi) hgen ζ]
  cases h3 : packSPolyAux secOracle secReps 18 (scaleSPoly 120 vi) 0 0 with
  | none => rw [h3] at hR; simp at hR
  | some r3 =>
    rw [h3] at hR; dsimp only at hR
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
    have heq := evalSPoly_eq_indexed_of_pack_eq secOracle secReps 18 _ yi r3.1 r3.2 h3 hR.1
      (by exact_mod_cast hR.2) ζ
    rw [evalSPoly_scaleSPoly] at heq
    simpa using heq

lemma checkBasisRowsKron_sound {d : ℕ} (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5)
    (v : List SPoly) (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11)))
    (hv : v.length = d) (hchk : checkBasisRowsKron secOracle secReps M_orbs op tauList v gens yList = true) :
    gens.length = d ∧ yList.length = d ∧
    (∀ i : Fin d, ∀ t ∈ gens.getD i.val [],
      Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
      tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length) ∧
    (∀ i : Fin d, ∀ ζ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v.getD i.val []) ζ =
      evalSPoly (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) ζ) ∧
    (∀ j : Fin d, ∀ ζ : Fin 5 → ℂ, evalSPoly (applyYoungR op (v.getD j.val [])) ζ =
      evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ζ) := by
  induction d generalizing v gens yList with
  | zero =>
    cases v with | cons _ _ => simp at hv | nil =>
    cases gens with | cons _ _ => simp [checkBasisRowsKron] at hchk | nil =>
    cases yList with | cons _ _ => simp [checkBasisRowsKron] at hchk | nil =>
    exact ⟨rfl, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | succ n ih =>
    cases v with | nil => simp at hv | cons vi vs =>
    cases gens with | nil => simp [checkBasisRowsKron] at hchk | cons gi gs =>
    cases yList with | nil => simp [checkBasisRowsKron] at hchk | cons yi ys =>
    simp only [checkBasisRowsKron, Bool.and_eq_true] at hchk
    have hrow := checkBasisRowKron_sound secOracle secReps M_orbs op tauList vi gi yi hchk.1
    have hrest := ih vs gs ys (by simp at hv; omega) hchk.2
    refine ⟨by simp [hrest.1], by simp [hrest.2.1], ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ ?_ i
      · simpa using hrow.1
      · intro i'; simpa using hrest.2.2.1 i'
    · intro i; refine Fin.cases ?_ ?_ i
      · simpa using hrow.2.1
      · intro i'; simpa using hrest.2.2.2.1 i'
    · intro j; refine Fin.cases ?_ ?_ j
      · simpa using hrow.2.2
      · intro j'; simpa using hrest.2.2.2.2 j'

lemma checkBasisRowsKron5_sound {d : ℕ} (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (h5 : checkS5Op op = true) (tauList : List Perm5)
    (v : List SPoly) (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11)))
    (hv : v.length = d) (hchk : checkBasisRowsKron5 secOracle secReps M_orbs op tauList v gens yList = true) :
    gens.length = d ∧ yList.length = d ∧
    (∀ i : Fin d, ∀ t ∈ gens.getD i.val [],
      Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
      tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length) ∧
    (∀ i : Fin d, ∀ ζ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v.getD i.val []) ζ =
      evalSPoly (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) ζ) ∧
    (∀ j : Fin d, ∀ ζ : Fin 5 → ℂ, evalSPoly (applyYoungR op (v.getD j.val [])) ζ =
      evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ζ) := by
  induction d generalizing v gens yList with
  | zero =>
    cases v with | cons _ _ => simp at hv | nil =>
    cases gens with | cons _ _ => simp [checkBasisRowsKron5] at hchk | nil =>
    cases yList with | cons _ _ => simp [checkBasisRowsKron5] at hchk | nil =>
    exact ⟨rfl, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | succ n ih =>
    cases v with | nil => simp at hv | cons vi vs =>
    cases gens with | nil => simp [checkBasisRowsKron5] at hchk | cons gi gs =>
    cases yList with | nil => simp [checkBasisRowsKron5] at hchk | cons yi ys =>
    simp only [checkBasisRowsKron5, Bool.and_eq_true] at hchk
    have hrow := checkBasisRowKron5_sound secOracle secReps M_orbs op h5 tauList vi gi yi hchk.1
    have hrest := ih vs gs ys (by simp at hv; omega) hchk.2
    refine ⟨by simp [hrest.1], by simp [hrest.2.1], ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ ?_ i
      · simpa using hrow.1
      · intro i'; simpa using hrest.2.2.1 i'
    · intro i; refine Fin.cases ?_ ?_ i
      · simpa using hrow.2.1
      · intro i'; simpa using hrest.2.2.2.1 i'
    · intro j; refine Fin.cases ?_ ?_ j
      · simpa using hrow.2.2
      · intro j'; simpa using hrest.2.2.2.2 j'

lemma checkBasisRowsKron_append (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5) :
    ∀ (v1 v2 : List SPoly) (g1 g2 : List (List GenTerm)) (y1 y2 : List (List (ℤ × BitPath 11))),
      checkBasisRowsKron secOracle secReps M_orbs op tauList v1 g1 y1 = true →
      checkBasisRowsKron secOracle secReps M_orbs op tauList v2 g2 y2 = true →
      checkBasisRowsKron secOracle secReps M_orbs op tauList (v1 ++ v2) (g1 ++ g2) (y1 ++ y2) = true
  | [], _, [], _, [], _, _, h2 => h2
  | vi :: vs, v2, gi :: gs, g2, yi :: ys, y2, h1, h2 => by
    simp only [List.cons_append, checkBasisRowsKron, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkBasisRowsKron_append secOracle secReps M_orbs op tauList vs v2 gs g2 ys y2 h1.2 h2⟩
  | _ :: _, _, [], _, _, _, h1, _ => by simp [checkBasisRowsKron] at h1
  | _ :: _, _, _ :: _, _, [], _, h1, _ => by simp [checkBasisRowsKron] at h1
  | [], _, _ :: _, _, _, _, h1, _ => by simp [checkBasisRowsKron] at h1
  | [], _, [], _, _ :: _, _, h1, _ => by simp [checkBasisRowsKron] at h1

lemma checkBasisRowsKron_append_eq (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11)
    (M_orbs : List Mon5) (op : YoungOp) (tauList : List Perm5)
    {v1 v2 v : List SPoly} {g1 g2 g : List (List GenTerm)} {y1 y2 y : List (List (ℤ × BitPath 11))}
    (hv : v1 ++ v2 = v) (hg : g1 ++ g2 = g) (hy : y1 ++ y2 = y)
    (h1 : checkBasisRowsKron secOracle secReps M_orbs op tauList v1 g1 y1 = true)
    (h2 : checkBasisRowsKron secOracle secReps M_orbs op tauList v2 g2 y2 = true) :
    checkBasisRowsKron secOracle secReps M_orbs op tauList v g y = true := by
  subst hv; subst hg; subst hy
  exact checkBasisRowsKron_append secOracle secReps M_orbs op tauList v1 v2 g1 g2 y1 y2 h1 h2

/-! #### Part 9B: `blockFormFull_split`, Sector `Q0` Kronecker Contraction, Deltas & LHS Packers, Master Assembly -/

noncomputable def blockQ0 (d : ℕ) (Q0 : List (List ℤ)) (v : List SPoly) (ζ : Fin 5 → ℂ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (((Q0.getD i.val []).getD j.val 0 : ℤ) : ℂ) * pairInner (v.getD i.val []) (v.getD j.val []) ζ

noncomputable def blockDeltaInt (deltas : List DeltaEntry) (v : List SPoly) (ζ : Fin 5 → ℂ) : ℂ :=
  (deltas.map (fun t =>
    ((if t.1 == t.2.1 then t.2.2.1 else 2 * t.2.2.1 : ℤ) : ℂ) *
      pairInner (v.getD t.1 []) (v.getD t.2.1 []) ζ)).sum

lemma blockFormFull_split (d M_lcm : ℕ) (hM : 0 < M_lcm)
    (Q0 : List (List ℤ)) (deltas : List DeltaEntry) (v : List SPoly)
    (hDel : ∀ t ∈ deltas, t.1 ≤ t.2.1 ∧ t.2.1 < d) (ζ : Fin 5 → ℂ) :
    (M_lcm : ℂ) * blockFormFull d M_lcm Q0 deltas v ζ =
      (M_lcm : ℂ) * blockQ0 d Q0 v ζ + blockDeltaInt deltas v ζ := by
  have hMne : (M_lcm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdelta_sum : (M_lcm : ℂ) * ∑ i : Fin d, ∑ j : Fin d,
      ((deltaFn M_lcm deltas i j : ℚ) : ℂ) * pairInner (v.getD i.val []) (v.getD j.val []) ζ =
      blockDeltaInt deltas v ζ := by
    induction deltas with
    | nil => simp [deltaFn, blockDeltaInt]
    | cons t ts ih =>
      have ht := hDel t (by simp)
      have hts := ih (fun x hx => hDel x (by simp [hx]))
      have hsplit : ∀ i j : Fin d,
          ((deltaFn M_lcm (t :: ts) i j : ℚ) : ℂ) =
            (if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)
              then (t.2.2.1 : ℂ) / (M_lcm : ℂ) else 0) +
            ((deltaFn M_lcm ts i j : ℚ) : ℂ) := by
        intro i j; unfold deltaFn; simp only [List.filter_cons]
        split_ifs <;> simp [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hts]
      simp only [blockDeltaInt, List.map_cons, List.sum_cons]
      apply congrArg (· + (List.map (fun t => ((if t.1 == t.2.1 then t.2.2.1 else 2 * t.2.2.1 : ℤ) : ℂ) *
        pairInner (v.getD t.1 []) (v.getD t.2.1 []) ζ) ts).sum)
      have ht1_lt : t.1 < d := by omega
      let i0 : Fin d := ⟨t.1, ht1_lt⟩
      let j0 : Fin d := ⟨t.2.1, ht.2⟩
      by_cases hij : t.1 = t.2.1
      · have hsingle : (∑ i : Fin d, ∑ j : Fin d,
            (if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)
              then (t.2.2.1 : ℂ) / (M_lcm : ℂ) else 0) *
              pairInner (v.getD i.val []) (v.getD j.val []) ζ) =
            ((t.2.2.1 : ℂ) / (M_lcm : ℂ)) * pairInner (v.getD t.1 []) (v.getD t.2.1 []) ζ := by
          rw [Finset.sum_eq_single i0]
          · rw [Finset.sum_eq_single j0]
            · simp [i0, j0, hij]
            · intro j _ hjne
              have hjval : j.val ≠ t.2.1 := fun h => hjne (Fin.ext h)
              have : ((t.1 == i0.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i0.val)) = false := by
                simp [i0, hij, Ne.symm hjval]
              simp [this]
            · intro h; exact absurd (Finset.mem_univ j0) h
          · intro i _ hine
            apply Finset.sum_eq_zero; intro j _
            have hival : i.val ≠ t.1 := fun h => hine (Fin.ext h)
            have hival2 : t.2.1 ≠ i.val := by rw [← hij]; exact Ne.symm hival
            have : ((t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)) = false := by
              simp [hij, hival2]
            simp [this]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hsingle]
        have hbeq : (t.1 == t.2.1) = true := beq_iff_eq.mpr hij
        rw [hbeq]; simp only [↓reduceIte]; field_simp [hMne]
      · have hne_ij : i0 ≠ j0 := fun h => hij (congrArg Fin.val h)
        have hdouble : (∑ i : Fin d, ∑ j : Fin d,
            (if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)
              then (t.2.2.1 : ℂ) / (M_lcm : ℂ) else 0) *
              pairInner (v.getD i.val []) (v.getD j.val []) ζ) =
            ((t.2.2.1 : ℂ) / (M_lcm : ℂ)) * pairInner (v.getD t.1 []) (v.getD t.2.1 []) ζ +
            ((t.2.2.1 : ℂ) / (M_lcm : ℂ)) * pairInner (v.getD t.2.1 []) (v.getD t.1 []) ζ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j0⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i0).erase j0, ∑ j : Fin d,
              (if (t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)
                then (t.2.2.1 : ℂ) / (M_lcm : ℂ) else 0) *
                pairInner (v.getD i.val []) (v.getD j.val []) ζ = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hi1 : i.val ≠ t.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
            have hi2 : i.val ≠ t.2.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            apply Finset.sum_eq_zero; intro j _
            have : ((t.1 == i.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i.val)) = false := by
              simp [Ne.symm hi1, Ne.symm hi2]
            simp [this]
          rw [hrest, add_zero]
          have hrow_i0 : (∑ j : Fin d,
              (if (t.1 == i0.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i0.val)
                then (t.2.2.1 : ℂ) / (M_lcm : ℂ) else 0) *
                pairInner (v.getD i0.val []) (v.getD j.val []) ζ) =
              ((t.2.2.1 : ℂ) / (M_lcm : ℂ)) * pairInner (v.getD t.1 []) (v.getD t.2.1 []) ζ := by
            rw [Finset.sum_eq_single j0]
            · simp [i0, j0]
            · intro j _ hjne
              have hj2 : j.val ≠ t.2.1 := fun h => hjne (Fin.ext h)
              have : ((t.1 == i0.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == i0.val)) = false := by
                simp [i0, Ne.symm hij, Ne.symm hj2]
              simp [this]
            · intro h; exact absurd (Finset.mem_univ j0) h
          have hrow_j0 : (∑ j : Fin d,
              (if (t.1 == j0.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == j0.val)
                then (t.2.2.1 : ℂ) / (M_lcm : ℂ) else 0) *
                pairInner (v.getD j0.val []) (v.getD j.val []) ζ) =
              ((t.2.2.1 : ℂ) / (M_lcm : ℂ)) * pairInner (v.getD t.2.1 []) (v.getD t.1 []) ζ := by
            rw [Finset.sum_eq_single i0]
            · simp [i0, j0]
            · intro j _ hjne
              have hj1 : j.val ≠ t.1 := fun h => hjne (Fin.ext h)
              have : ((t.1 == j0.val && t.2.1 == j.val) || (t.1 == j.val && t.2.1 == j0.val)) = false := by
                simp [j0, hij, Ne.symm hj1]
              simp [this]
            · intro h; exact absurd (Finset.mem_univ i0) h
          rw [hrow_i0, hrow_j0]
        rw [hdouble, pairInner_comm (v.getD t.2.1 [])]
        have hbeq : (t.1 == t.2.1) = false := beq_false_of_ne hij
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp [hMne]; ring
  unfold blockFormFull blockQ0
  rw [← hdelta_sum, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  push_cast; ring

/-- Evaluate a `333`-element integer coefficient vector on the canonical `orbPairSum` basis. -/
noncomputable def evalOrbVec (orbReps : FT Mon5 9) (cs : List ℤ) (ζ : Fin 5 → ℂ) : ℂ :=
  ∑ k : Fin 333, (cs.getD k.val 0 : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ

def addScaledVec (s : ℤ) : List ℤ → List ℤ → List ℤ
  | c :: cs, a :: acc => (a + s * c) :: addScaledVec s cs acc
  | _, acc => acc

lemma addScaledVec_length (s : ℤ) :
    ∀ (cs acc : List ℤ), (addScaledVec s cs acc).length = acc.length
  | [], acc => rfl
  | _ :: _, [] => rfl
  | _ :: cs, _ :: acc => by simp only [addScaledVec, List.length_cons, addScaledVec_length s cs acc]

lemma addScaledVec_getD (s : ℤ) :
    ∀ (cs acc : List ℤ) (k : ℕ), cs.length = acc.length → k < acc.length →
      (addScaledVec s cs acc).getD k 0 = acc.getD k 0 + s * cs.getD k 0
  | [], [], _, _, hk => by simp at hk
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | c :: cs, a :: acc, 0, _, _ => rfl
  | c :: cs, a :: acc, k + 1, h, hk => by
    simp only [addScaledVec, List.getD_cons_succ]
    exact addScaledVec_getD s cs acc k (by simp at h; omega) (by simp at hk; omega)

lemma evalOrbVec_addScaled (orbReps : FT Mon5 9) (s : ℤ) (cs acc : List ℤ)
    (hcs : cs.length = 333) (hacc : acc.length = 333) (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps (addScaledVec s cs acc) ζ =
      evalOrbVec orbReps acc ζ + (s : ℂ) * evalOrbVec orbReps cs ζ := by
  unfold evalOrbVec
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [addScaledVec_getD s cs acc k.val (hcs.trans hacc.symm) (hacc.symm ▸ k.isLt)]
  push_cast; ring

lemma evalOrbVec_zero (orbReps : FT Mon5 9) (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps (List.replicate 333 (0 : ℤ)) ζ = 0 := by
  unfold evalOrbVec
  apply Finset.sum_eq_zero; intro k _
  have hlt : k.val < (List.replicate 333 (0 : ℤ)).length := by rw [List.length_replicate]; exact k.isLt
  have h0 : (List.replicate 333 (0 : ℤ)).getD k.val 0 = 0 := by
    rw [getD_eq_getElem_self _ 0 k.val hlt, List.getElem_replicate]
  rw [h0]; simp

/-! #### Kronecker `pairInner` Packer (for Deltas & LHS) -/

def packPairInnerMonAux (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (w : ℕ)
    (s : ℤ) (m1 : Mon5) : SPoly → ℤ → ℕ → Option (ℤ × ℕ)
  | [], acc, ab => some (acc, ab)
  | (c2, m2) :: rest, acc, ab =>
    let sc := s * c2
    if sc == 0 then packPairInnerMonAux orbOracle orbReps w s m1 rest acc ab
    else
      match canonPair (Mon5.prod m1 m2) with
      | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
        let m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        match FT.getWithIdx (orbOracle m') orbReps 0 with
        | (rep, idx) =>
          if (idx < 333) && monBeq rep m' then
            strictIntNat (Int.add acc (shiftMul w idx sc)) (ab + sc.natAbs)
              (packPairInnerMonAux orbOracle orbReps w s m1 rest)
          else none

def packPairInnerAux (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (w : ℕ)
    (s : ℤ) : SPoly → SPoly → ℤ → ℕ → Option (ℤ × ℕ)
  | [], _, acc, ab => some (acc, ab)
  | (c1, m1) :: rest, g, acc, ab =>
    match packPairInnerMonAux orbOracle orbReps w (s * c1) m1 g acc ab with
    | none => none
    | some (acc', ab') => packPairInnerAux orbOracle orbReps w s rest g acc' ab'

lemma packPairInnerMonAux_sound (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (w : ℕ)
    (s : ℤ) (m1 : Mon5) :
    ∀ (g : SPoly) (acc pk : ℤ) (ab ab' : ℕ),
      packPairInnerMonAux orbOracle orbReps w s m1 g acc ab = some (pk, ab') →
      ∃ cs : Fin 333 → ℤ,
        (∀ k : Fin 333, |cs k| ≤ ((ab' - ab : ℕ) : ℤ)) ∧
        ab ≤ ab' ∧
        acc + ∑ k : Fin 333, cs k * ((2 : ℤ) ^ w) ^ k.val = pk ∧
        (∀ ζ : Fin 5 → ℂ, (s : ℂ) * pairInner [(1, m1)] g ζ =
          ∑ k : Fin 333, (cs k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ)
  | [], acc, pk, ab, ab', h => by
    simp only [packPairInnerMonAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => 0, fun _ => by simp, le_rfl, by simp, fun ζ => by simp [pairInner, evalSPoly]⟩
  | (c2, m2) :: rest, acc, pk, ab, ab', h => by
    simp only [packPairInnerMonAux] at h
    by_cases hsc : (s * c2 == 0) = true
    · simp only [hsc, ↓reduceIte] at h
      have hsc0 : s * c2 = 0 := beq_iff_eq.mp hsc
      obtain ⟨cs, hb, hle, hpk, hev⟩ := packPairInnerMonAux_sound orbOracle orbReps w s m1 rest acc pk ab ab' h
      refine ⟨cs, hb, hle, hpk, fun ζ => ?_⟩
      have hsplit : pairInner [(1, m1)] ((c2, m2) :: rest) ζ =
          pairInner [(1, m1)] [(c2, m2)] ζ + pairInner [(1, m1)] rest ζ :=
        pairInner_add_right [(1, m1)] [(c2, m2)] rest ζ
      have hm := pairInner_mon_mon 1 c2 m1 m2 ζ
      have hscC : (s : ℂ) * (c2 : ℂ) = 0 := by exact_mod_cast hsc0
      rw [hsplit, mul_add, hev ζ, hm]
      linear_combination orbPairSum (m1.prod m2) ζ * hscC
    · simp only [Bool.eq_false_iff.mpr hsc, Bool.false_eq_true, ↓reduceIte] at h
      generalize hm_eq : canonPair (Mon5.prod m1 m2) = mc at h
      cases mc with
      | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
        dsimp only at h
        set m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        set p := orbOracle m'
        rw [FT.getWithIdx_zero] at h; dsimp only at h
        by_cases hcond : (decide (p.toNat < 333) && monBeq (FT.get p orbReps) m') = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlt333 : p.toNat < 333 := hcond.1
          have hrep : FT.get p orbReps = m' := (monBeq_eq_true_iff _ _).mp hcond.2
          rw [strictIntNat_eq] at h
          obtain ⟨cs', hb', hle', hpk', hev'⟩ :=
            packPairInnerMonAux_sound orbOracle orbReps w s m1 rest (Int.add acc (shiftMul w p.toNat (s * c2))) pk
              (ab + (s * c2).natAbs) ab' h
          let idx : Fin 333 := ⟨p.toNat, hlt333⟩
          let cs : Fin 333 → ℤ := fun k => if k = idx then cs' k + s * c2 else cs' k
          refine ⟨cs, ?_, by omega, ?_, ?_⟩
          · intro k; dsimp only [cs]; split_ifs
            · have hk' := hb' k
              have habs : |s * c2| = ((s * c2).natAbs : ℤ) := Int.abs_eq_natAbs _
              have htri := abs_add_le (cs' k) (s * c2)
              have hsub : ((ab' - ab : ℕ) : ℤ) = ((ab' - (ab + (s * c2).natAbs) : ℕ) : ℤ) + ((s * c2).natAbs : ℤ) := by omega
              linarith
            · have hk' := hb' k
              have hsub : ((ab' - (ab + (s * c2).natAbs) : ℕ) : ℤ) ≤ ((ab' - ab : ℕ) : ℤ) := by omega
              linarith
          · have hsum_cs : ∑ k : Fin 333, cs k * ((2 : ℤ) ^ w) ^ k.val =
                (∑ k : Fin 333, cs' k * ((2 : ℤ) ^ w) ^ k.val) + (s * c2) * ((2 : ℤ) ^ w) ^ idx.val := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => cs k * ((2 : ℤ) ^ w) ^ k.val) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => cs' k * ((2 : ℤ) ^ w) ^ k.val) (Finset.mem_univ idx)]
              have hrest : ∑ k ∈ Finset.univ.erase idx, cs k * ((2 : ℤ) ^ w) ^ k.val =
                  ∑ k ∈ Finset.univ.erase idx, cs' k * ((2 : ℤ) ^ w) ^ k.val := by
                apply Finset.sum_congr rfl; intro k hk; simp [cs, Finset.ne_of_mem_erase hk]
              rw [hrest]; simp [cs]; ring
            rw [hsum_cs, ← hpk']
            change acc + ((∑ k : Fin 333, cs' k * ((2 : ℤ) ^ w) ^ k.val) + (s * c2) * ((2 : ℤ) ^ w) ^ p.toNat) =
              (acc + shiftMul w p.toNat (s * c2)) + ∑ k : Fin 333, cs' k * ((2 : ℤ) ^ w) ^ k.val
            rw [shiftMul_eq]; ring
          · intro ζ
            have hsplit : pairInner [(1, m1)] ((c2, m2) :: rest) ζ =
                pairInner [(1, m1)] [(c2, m2)] ζ + pairInner [(1, m1)] rest ζ :=
              pairInner_add_right [(1, m1)] [(c2, m2)] rest ζ
            have hm := pairInner_mon_mon 1 c2 m1 m2 ζ
            have hsum_ev : ∑ k : Fin 333, (cs k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
                (∑ k : Fin 333, (cs' k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ) +
                ((s * c2 : ℤ) : ℂ) * orbPairSum ((FT.toList orbReps).getD idx.val zeroMon) ζ := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => (cs k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => (cs' k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ)
                    (Finset.mem_univ idx)]
              have hrest : ∑ k ∈ Finset.univ.erase idx, (cs k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
                  ∑ k ∈ Finset.univ.erase idx, (cs' k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
                apply Finset.sum_congr rfl; intro k hk; simp [cs, Finset.ne_of_mem_erase hk]
              rw [hrest]; simp [cs]; ring
            have hget : (FT.toList orbReps).getD idx.val zeroMon = m' := by
              rw [← FT.get_eq_toList_getD zeroMon p orbReps, hrep]
            have horb : orbPairSum m' ζ = orbPairSum (Mon5.prod m1 m2) ζ := by
              rw [← hm_eq, orbPairSum_canonPair]
            rw [hsum_ev, ← hev' ζ, hget, horb, hsplit, mul_add, hm]; push_cast; ring
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h

lemma packPairInnerAux_sound (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (w : ℕ)
    (s : ℤ) :
    ∀ (f g : SPoly) (acc pk : ℤ) (ab ab' : ℕ),
      packPairInnerAux orbOracle orbReps w s f g acc ab = some (pk, ab') →
      ∃ cs : Fin 333 → ℤ,
        (∀ k : Fin 333, |cs k| ≤ ((ab' - ab : ℕ) : ℤ)) ∧
        ab ≤ ab' ∧
        acc + ∑ k : Fin 333, cs k * ((2 : ℤ) ^ w) ^ k.val = pk ∧
        (∀ ζ : Fin 5 → ℂ, (s : ℂ) * pairInner f g ζ =
          ∑ k : Fin 333, (cs k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ)
  | [], _, acc, pk, ab, ab', h => by
    simp only [packPairInnerAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => 0, fun _ => by simp, le_rfl, by simp, fun ζ => by simp [pairInner, evalSPoly]⟩
  | (c1, m1) :: rest, g, acc, pk, ab, ab', h => by
    simp only [packPairInnerAux] at h
    cases h1 : packPairInnerMonAux orbOracle orbReps w (s * c1) m1 g acc ab with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨cs1, hb1, hle1, hpk1, hev1⟩ := packPairInnerMonAux_sound orbOracle orbReps w (s * c1) m1 g acc r1.1 ab r1.2 h1
      obtain ⟨cs2, hb2, hle2, hpk2, hev2⟩ := packPairInnerAux_sound orbOracle orbReps w s rest g r1.1 pk r1.2 ab' h
      refine ⟨fun k => cs1 k + cs2 k, ?_, by omega, ?_, ?_⟩
      · intro k
        have htri := abs_add_le (cs1 k) (cs2 k)
        have h1k := hb1 k; have h2k := hb2 k
        have hsub : ((ab' - ab : ℕ) : ℤ) = ((r1.2 - ab : ℕ) : ℤ) + ((ab' - r1.2 : ℕ) : ℤ) := by omega
        linarith
      · simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← hpk2, ← hpk1]; ring
      · intro ζ
        have hsplit : pairInner ((c1, m1) :: rest) g ζ = pairInner [(c1, m1)] g ζ + pairInner rest g ζ :=
          pairInner_add_left [(c1, m1)] rest g ζ
        have hsc : pairInner [(c1, m1)] g ζ = (c1 : ℂ) * pairInner [(1, m1)] g ζ := by
          have h1' : ([(c1, m1)] : SPoly) = scaleSPoly c1 [(1, m1)] := by simp [scaleSPoly]
          rw [h1', pairInner_scale_left]
        simp_rw [Int.cast_add, add_mul]
        rw [Finset.sum_add_distrib, ← hev1 ζ, ← hev2 ζ, hsplit, mul_add, hsc]; push_cast; ring

/-- Kronecker LHS checker (`w = 26`, `2^26 = 67108864`). -/
def checkLHSKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (lhsTarget : List ℤ) : Bool :=
  (lhsTarget.length == 333) &&
  match packPairInnerAux orbOracle orbReps 26 50 (mulZ0SPoly r0SPoly) (mulZ0SPoly r0SPoly) 0 0 with
  | none => false
  | some (p0, a0) =>
    match packPairInnerAux orbOracle orbReps 26 200 (mulZ1SPoly r0SPoly) (mulZ1SPoly r0SPoly) p0 a0 with
    | none => false
    | some (p1, a1) =>
      match packPairInnerAux orbOracle orbReps 26 (-25000) e5Z0SPoly e5Z0SPoly p1 a1 with
      | none => false
      | some (p2, a2) =>
        match packPairInnerAux orbOracle orbReps 26 (-1) wuniqSPoly wuniqSPoly p2 a2 with
        | none => false
        | some (p3, a3) =>
          (p3 == kronPack 26 lhsTarget) && (a3 + listAbsSum lhsTarget < 67108864)

lemma eval_checkLHSKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (lhsTarget : List ℤ) (hchk : checkLHSKron orbOracle orbReps lhsTarget = true) (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps lhsTarget ζ = ((2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ : ℝ) : ℂ) := by
  unfold checkLHSKron at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hchk⟩
  cases h0 : packPairInnerAux orbOracle orbReps 26 50 (mulZ0SPoly r0SPoly) (mulZ0SPoly r0SPoly) 0 0 with
  | none => rw [h0] at hchk; simp at hchk
  | some r0 =>
    rw [h0] at hchk; dsimp only at hchk
    cases h1 : packPairInnerAux orbOracle orbReps 26 200 (mulZ1SPoly r0SPoly) (mulZ1SPoly r0SPoly) r0.1 r0.2 with
    | none => rw [h1] at hchk; simp at hchk
    | some r1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : packPairInnerAux orbOracle orbReps 26 (-25000) e5Z0SPoly e5Z0SPoly r1.1 r1.2 with
      | none => rw [h2] at hchk; simp at hchk
      | some r2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : packPairInnerAux orbOracle orbReps 26 (-1) wuniqSPoly wuniqSPoly r2.1 r2.2 with
        | none => rw [h3] at hchk; simp at hchk
        | some r3 =>
          rw [h3] at hchk; dsimp only at hchk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
          obtain ⟨c0, hb0, hle0, hpk0, hev0⟩ := packPairInnerAux_sound orbOracle orbReps 26 50 _ _ 0 r0.1 0 r0.2 h0
          obtain ⟨c1, hb1, hle1, hpk1, hev1⟩ := packPairInnerAux_sound orbOracle orbReps 26 200 _ _ r0.1 r1.1 r0.2 r1.2 h1
          obtain ⟨c2, hb2, hle2, hpk2, hev2⟩ := packPairInnerAux_sound orbOracle orbReps 26 (-25000) _ _ r1.1 r2.1 r1.2 r2.2 h2
          obtain ⟨c3, hb3, hle3, hpk3, hev3⟩ := packPairInnerAux_sound orbOracle orbReps 26 (-1) _ _ r2.1 r3.1 r2.2 r3.2 h3
          let cTot : Fin 333 → ℤ := fun k => c0 k + c1 k + c2 k + c3 k
          have hpack_cTot : ∑ k : Fin 333, cTot k * ((2 : ℤ) ^ 26) ^ k.val = r3.1 := by
            simp only [cTot, add_mul, Finset.sum_add_distrib]
            linarith
          have hpack_t : ∑ k : Fin 333, lhsTarget.getD k.val 0 * ((2 : ℤ) ^ 26) ^ k.val = r3.1 := by
            rw [hchk.1, kronPack_eq_fin_sum]
            refine Finset.sum_bij (fun k _ => ⟨k.val, hlen.symm ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin lhsTarget.length => x.val) h)
            · intro k _; exact ⟨⟨k.val, hlen ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro k _; rfl
          have hceq : ∀ k : Fin 333, cTot k = lhsTarget.getD k.val 0 :=
            fin_eq_of_kron_eq 26 cTot (fun k => lhsTarget.getD k.val 0)
              (fun k => by
                have ht_mem : lhsTarget.getD k.val 0 ∈ lhsTarget := by
                  rw [getD_eq_getElem_self lhsTarget 0 k.val (hlen.symm ▸ k.isLt)]; exact List.getElem_mem _
                have ht_le := abs_le_listAbsSum lhsTarget _ ht_mem
                have hc_le : |cTot k| ≤ (r3.2 : ℤ) := by
                  dsimp only [cTot]
                  have t1 := abs_add_le (c0 k + c1 k + c2 k) (c3 k)
                  have t2 := abs_add_le (c0 k + c1 k) (c2 k)
                  have t3 := abs_add_le (c0 k) (c1 k)
                  have b0 := hb0 k; have b1 := hb1 k; have b2 := hb2 k; have b3 := hb3 k
                  have hsum_ab : ((r0.2 - 0 : ℕ) : ℤ) + ((r1.2 - r0.2 : ℕ) : ℤ) + ((r2.2 - r1.2 : ℕ) : ℤ) + ((r3.2 - r2.2 : ℕ) : ℤ) = (r3.2 : ℤ) := by omega
                  linarith
                have htri := abs_sub (cTot k) (lhsTarget.getD k.val 0)
                have hlt : ((r3.2 + listAbsSum lhsTarget : ℕ) : ℤ) < (2 : ℤ) ^ 26 := by exact_mod_cast hchk.2
                push_cast at hlt; linarith)
              (hpack_cTot.trans hpack_t.symm)
          unfold evalOrbVec
          have hrew : ∑ k : Fin 333, (lhsTarget.getD k.val 0 : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
              ∑ k : Fin 333, (cTot k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
            apply Finset.sum_congr rfl; intro k _; rw [hceq k]
          rw [hrew]
          simp only [cTot, Int.cast_add, add_mul, Finset.sum_add_distrib]
          rw [← hev0 ζ, ← hev1 ζ, ← hev2 ζ, ← hev3 ζ, lhs_eq_four_pairInners]
          push_cast; ring

/-- Kronecker delta checker (`w = 14`, `2^13 = 8192`) accumulating unpacked 333-vectors. -/
def accumDeltasKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (v : List SPoly) : List DeltaEntry → List ℤ → Option (List ℤ)
  | [], acc => some acc
  | d :: ds, acc =>
    match packPairInnerAux orbOracle orbReps 14 1 (v.getD d.1 []) (v.getD d.2.1 []) 0 0 with
    | none => none
    | some (pk, ab) =>
      if ab < 8192 then
        match unpackSignedInt 14 333 pk with
        | none => none
        | some cs =>
          let s : ℤ := if d.1 == d.2.1 then d.2.2.1 else 2 * d.2.2.1
          accumDeltasKron orbOracle orbReps v ds (addScaledVec s cs acc)
      else none

def checkBlockDeltasKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (v : List SPoly) (deltas : List DeltaEntry) (delTarget : List ℤ) : Bool :=
  (delTarget.length == 333) &&
  match accumDeltasKron orbOracle orbReps v deltas (List.replicate 333 0) with
  | none => false
  | some res => res == delTarget

lemma eval_accumDeltasKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (v : List SPoly) (ζ : Fin 5 → ℂ) :
    ∀ (ds : List DeltaEntry) (acc res : List ℤ),
      acc.length = 333 →
      accumDeltasKron orbOracle orbReps v ds acc = some res →
      res.length = 333 ∧
      evalOrbVec orbReps res ζ = evalOrbVec orbReps acc ζ + blockDeltaInt ds v ζ
  | [], acc, res, hacc, h => by
    simp only [accumDeltasKron, Option.some.injEq] at h
    subst h; exact ⟨hacc, by simp [blockDeltaInt]⟩
  | d :: ds, acc, res, hacc, h => by
    simp only [accumDeltasKron] at h
    cases hpk : packPairInnerAux orbOracle orbReps 14 1 (v.getD d.1 []) (v.getD d.2.1 []) 0 0 with
    | none => rw [hpk] at h; cases h
    | some r =>
      rw [hpk] at h; dsimp only at h
      by_cases hab : r.2 < 8192
      · simp only [hab, ↓reduceIte] at h
        cases hunp : unpackSignedInt 14 333 r.1 with
        | none => rw [hunp] at h; cases h
        | some cs =>
          rw [hunp] at h; dsimp only at h
          obtain ⟨c, hb, _, hpk_eq, hev⟩ := packPairInnerAux_sound orbOracle orbReps 14 1 _ _ 0 r.1 0 r.2 hpk
          simp only [Nat.sub_zero, zero_add] at hb hpk_eq
          have hcs := unpackSignedInt_eq_fin 14 (by omega) c r.1 cs
            (fun k => by
              have h1 := hb k
              have h2 : (r.2 : ℤ) < (2 : ℤ) ^ (14 - 1) := by norm_num; exact_mod_cast hab
              linarith)
            hpk_eq hunp
          have hih := eval_accumDeltasKron orbOracle orbReps v ζ ds
            (addScaledVec (if (d.1 == d.2.1) = true then d.2.2.1 else 2 * d.2.2.1) cs acc) res
            (by rw [addScaledVec_length, hacc]) h
          refine ⟨hih.1, ?_⟩
          rw [hih.2, evalOrbVec_addScaled orbReps _ cs acc hcs.1 hacc ζ]
          have hcs_ev : evalOrbVec orbReps cs ζ = pairInner (v.getD d.1 []) (v.getD d.2.1 []) ζ := by
            unfold evalOrbVec
            have h1 := hev ζ
            simp only [Int.cast_one, one_mul] at h1
            rw [h1]; apply Finset.sum_congr rfl; intro k _; rw [hcs.2 k]
          rw [hcs_ev]
          simp only [blockDeltaInt, List.map_cons, List.sum_cons]; ring
      · simp only [hab, ↓reduceIte] at h; cases h

lemma eval_checkBlockDeltasKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (v : List SPoly) (deltas : List DeltaEntry) (delTarget : List ℤ)
    (hchk : checkBlockDeltasKron orbOracle orbReps v deltas delTarget = true) (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps delTarget ζ = blockDeltaInt deltas v ζ := by
  unfold checkBlockDeltasKron at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨_, hchk⟩
  cases h : accumDeltasKron orbOracle orbReps v deltas (List.replicate 333 0) with
  | none => rw [h] at hchk; simp at hchk
  | some res =>
    rw [h] at hchk; dsimp only at hchk
    have heq : res = delTarget := beq_iff_eq.mp hchk
    have hev := eval_accumDeltasKron orbOracle orbReps v ζ deltas (List.replicate 333 0) res List.length_replicate h
    rw [← heq, hev.2, evalOrbVec_zero, zero_add]

/-! #### Sector `Q0` Kronecker Contraction (`w = 58`) -/

/-- Pack `permSPoly tauInv (indexedToSPoly secReps y)` at width `58`, verifying all indices `< secLen`. -/
def packPermIndexedAux (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (secLen : ℕ)
    (tauInv : Perm5) : List (ℤ × BitPath 11) → ℤ → ℕ → Option (ℤ × ℕ)
  | [], acc, ab => some (acc, ab)
  | (c, p) :: rest, acc, ab =>
    if c == 0 then packPermIndexedAux secOracle secReps secLen tauInv rest acc ab
    else
      match permMon tauInv (FT.get p secReps) with
      | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
        let m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        match FT.getWithIdx (secOracle m') secReps 0 with
        | (rep, idx) =>
          if (idx < secLen) && monBeq rep m' then
            strictIntNat (Int.add acc (shiftMul 58 idx c)) (ab + c.natAbs)
              (packPermIndexedAux secOracle secReps secLen tauInv rest)
          else none

lemma packPermIndexedAux_sound (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (secLen : ℕ)
    (tauInv : Perm5) :
    ∀ (y : List (ℤ × BitPath 11)) (acc pk : ℤ) (ab ab' : ℕ),
      packPermIndexedAux secOracle secReps secLen tauInv y acc ab = some (pk, ab') →
      ∃ cs : Fin secLen → ℤ,
        (∀ k : Fin secLen, |cs k| ≤ ((ab' - ab : ℕ) : ℤ)) ∧
        ab ≤ ab' ∧
        acc + ∑ k : Fin secLen, cs k * ((2 : ℤ) ^ 58) ^ k.val = pk ∧
        (∀ ζ : Fin 5 → ℂ,
          evalSPoly (permSPoly tauInv (indexedToSPoly secReps y)) ζ =
            ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ)
  | [], acc, pk, ab, ab', h => by
    simp only [packPermIndexedAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => 0, fun _ => by simp, le_rfl, by simp, fun _ => by simp [indexedToSPoly, permSPoly, evalSPoly]⟩
  | (c, p) :: rest, acc, pk, ab, ab', h => by
    simp only [packPermIndexedAux] at h
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at h
      have hc : c = 0 := beq_iff_eq.mp hc0
      obtain ⟨cs, hb, hle, hpk, hev⟩ := packPermIndexedAux_sound secOracle secReps secLen tauInv rest acc pk ab ab' h
      refine ⟨cs, hb, hle, hpk, fun ζ => ?_⟩
      simp only [indexedToSPoly, permSPoly, List.map_cons, evalSPoly_cons, hc, Int.cast_zero, zero_mul, zero_add]
      exact hev ζ
    · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h
      generalize hm_eq : permMon tauInv (FT.get p secReps) = mp at h
      cases mp with
      | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
        dsimp only at h
        set m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        set q := secOracle m'
        rw [FT.getWithIdx_zero] at h; dsimp only at h
        by_cases hcond : (decide (q.toNat < secLen) && monBeq (FT.get q secReps) m') = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlt : q.toNat < secLen := hcond.1
          have hrep : FT.get q secReps = m' := (monBeq_eq_true_iff _ _).mp hcond.2
          rw [strictIntNat_eq] at h
          obtain ⟨cs', hb', hle', hpk', hev'⟩ :=
            packPermIndexedAux_sound secOracle secReps secLen tauInv rest (Int.add acc (shiftMul 58 q.toNat c)) pk
              (ab + c.natAbs) ab' h
          let idx : Fin secLen := ⟨q.toNat, hlt⟩
          let cs : Fin secLen → ℤ := fun k => if k = idx then cs' k + c else cs' k
          refine ⟨cs, ?_, by omega, ?_, ?_⟩
          · intro k; dsimp only [cs]; split_ifs
            · have hk' := hb' k
              have hc_abs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
              have htri := abs_add_le (cs' k) c
              have hsub : ((ab' - ab : ℕ) : ℤ) = ((ab' - (ab + c.natAbs) : ℕ) : ℤ) + (c.natAbs : ℤ) := by omega
              linarith
            · have hk' := hb' k
              have hsub : ((ab' - (ab + c.natAbs) : ℕ) : ℤ) ≤ ((ab' - ab : ℕ) : ℤ) := by omega
              linarith
          · have hsum_cs : ∑ k : Fin secLen, cs k * ((2 : ℤ) ^ 58) ^ k.val =
                (∑ k : Fin secLen, cs' k * ((2 : ℤ) ^ 58) ^ k.val) + c * ((2 : ℤ) ^ 58) ^ idx.val := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin secLen => cs k * ((2 : ℤ) ^ 58) ^ k.val) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin secLen => cs' k * ((2 : ℤ) ^ 58) ^ k.val) (Finset.mem_univ idx)]
              have hrest : ∑ k ∈ Finset.univ.erase idx, cs k * ((2 : ℤ) ^ 58) ^ k.val =
                  ∑ k ∈ Finset.univ.erase idx, cs' k * ((2 : ℤ) ^ 58) ^ k.val := by
                apply Finset.sum_congr rfl; intro k hk; simp [cs, Finset.ne_of_mem_erase hk]
              rw [hrest]; simp [cs]; ring
            rw [hsum_cs, ← hpk']
            change acc + ((∑ k : Fin secLen, cs' k * ((2 : ℤ) ^ 58) ^ k.val) + c * ((2 : ℤ) ^ 58) ^ q.toNat) =
              (acc + shiftMul 58 q.toNat c) + ∑ k : Fin secLen, cs' k * ((2 : ℤ) ^ 58) ^ k.val
            rw [shiftMul_eq]; ring
          · intro ζ
            simp only [indexedToSPoly, permSPoly, List.map_cons, evalSPoly_cons]
            change (c : ℂ) * evalMon5 (permMon tauInv (FT.get p secReps)) ζ +
              evalSPoly (permSPoly tauInv (indexedToSPoly secReps rest)) ζ = _
            rw [hev' ζ, hm_eq]
            have hsum_ev : ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ =
                (∑ k : Fin secLen, (cs' k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ) +
                (c : ℂ) * evalMon5 ((FT.toList secReps).getD idx.val zeroMon) ζ := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin secLen => (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin secLen => (cs' k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ)
                    (Finset.mem_univ idx)]
              have hrest : ∑ k ∈ Finset.univ.erase idx, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ =
                  ∑ k ∈ Finset.univ.erase idx, (cs' k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ζ := by
                apply Finset.sum_congr rfl; intro k hk; simp [cs, Finset.ne_of_mem_erase hk]
              rw [hrest]; simp [cs]; ring
            have hget : (FT.toList secReps).getD idx.val zeroMon = m' := by
              rw [← FT.get_eq_toList_getD zeroMon q secReps, hrep]
            rw [hsum_ev, hget]; ring
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h

def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a with
    | none => none
    | some b =>
      match mapOpt f as with
      | none => none
      | some bs => some (b :: bs)

lemma mapOpt_sound {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (out : List β), mapOpt f l = some out →
      out.length = l.length ∧ ∀ (i : ℕ) (hi : i < l.length) (ho : i < out.length), f l[i] = some out[i]
  | [], out, h => by simp [mapOpt] at h; subst h; exact ⟨rfl, fun _ hi _ => by simp at hi⟩
  | a :: as, out, h => by
    simp only [mapOpt] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h; dsimp only at h
      cases hrest : mapOpt f as with
      | none => rw [hrest] at h; cases h
      | some bs =>
        rw [hrest] at h; dsimp only at h
        have hout : out = b :: bs := Option.some.inj h.symm
        subst hout
        have ih := mapOpt_sound f as bs hrest
        refine ⟨by simp [ih.1], ?_⟩
        intro i hi ho
        cases i with
        | zero => simpa using ha
        | succ k => exact ih.2 k (by simp at hi; omega) (by simp at ho; omega)

def dotPackAux : List ℤ → List (ℤ × ℕ) → ℤ → ℕ → ℤ × ℕ
  | q :: qs, (pk, ab) :: ps, acc, aacc =>
    if q == 0 then dotPackAux qs ps acc aacc
    else
      strictIntNat (Int.add acc (Int.mul q pk)) (aacc + q.natAbs * ab) (dotPackAux qs ps)
  | _, _, acc, aacc => (acc, aacc)

def updatePairList (idx : ℕ) (c pk : ℤ) (ab : ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | (p0, a0) :: rest =>
    match idx with
    | 0 => strictIntNat (Int.add p0 (Int.mul c pk)) (a0 + c.natAbs * ab) (fun p a => (p, a) :: rest)
    | k + 1 => (p0, a0) :: updatePairList k c pk ab rest

def accumGenWPack (yTable : List (List (ℤ × ℕ))) (qRow : List ℤ) :
    List GenTerm → List (ℤ × ℕ) → List (ℤ × ℕ)
  | [], W => W
  | (c, oi, _, _, tauPos) :: rest, W =>
    let yRow := yTable.getD tauPos []
    match dotPackAux qRow yRow 0 0 with
    | (dp1, dp2) =>
      strictIntNat dp1 dp2 (fun p a => accumGenWPack yTable qRow rest (updatePairList oi c p a W))

def accumBlockWPackRows (yTable : List (List (ℤ × ℕ))) :
    List (List ℤ) → List (List GenTerm) → List (ℤ × ℕ) → List (ℤ × ℕ)
  | qRow :: qs, gRow :: gs, W =>
    accumBlockWPackRows yTable qs gs (accumGenWPack yTable qRow gRow W)
  | _, _, W => W

def computeBlockWPack (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (secLen U : ℕ)
    (tauList : List Perm5) (Q0 : List (List ℤ)) (gens : List (List GenTerm))
    (yList : List (List (ℤ × BitPath 11))) : Option (List (ℤ × ℕ)) :=
  match mapOpt (fun tauInv => mapOpt (fun y => packPermIndexedAux secOracle secReps secLen tauInv y 0 0) yList) tauList with
  | none => none
  | some yTable => some (accumBlockWPackRows yTable Q0 gens (List.replicate U (0, 0)))

def addPairLists : List (ℤ × ℕ) → List (ℤ × ℕ) → List (ℤ × ℕ)
  | (p1, a1) :: r1, (p2, a2) :: r2 => (p1 + p2, a1 + a2) :: addPairLists r1 r2
  | _, _ => []

/-- Project unpacked `W_sec[o]` (`List ℤ` of length `secLen`) paired with `m0 = M_orbs[o]` into `orbReps9` at `w = 58`. -/
def packProjectOrbitRow (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (m0 : Mon5) : List Mon5 → List ℤ → ℤ → ℕ → Option (ℤ × ℕ)
  | m :: ms, c :: cs, acc, ab =>
    if c == 0 then packProjectOrbitRow orbOracle orbReps m0 ms cs acc ab
    else
      match canonPair (Mon5.prod m0 m) with
      | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
        let m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        match FT.getWithIdx (orbOracle m') orbReps 0 with
        | (rep, idx) =>
          if (idx < 333) && monBeq rep m' then
            strictIntNat (Int.add acc (shiftMul 58 idx c)) (ab + c.natAbs)
              (packProjectOrbitRow orbOracle orbReps m0 ms cs)
          else none
  | [], [], acc, ab => some (acc, ab)
  | _, _, _, _ => none

def packProjectSector (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secMons : List Mon5) (secLen : ℕ) :
    List Mon5 → List (ℤ × ℕ) → ℤ → ℕ → Option (ℤ × ℕ)
  | [], [], acc, ab => some (acc, ab)
  | m0 :: ms, (pk, abW) :: ws, acc, ab =>
    if abW < 144115188075855872 then -- 2^57
      match unpackSignedInt 58 secLen pk with
      | none => none
      | some cs =>
        match packProjectOrbitRow orbOracle orbReps m0 secMons cs acc ab with
        | none => none
        | some (acc', ab') => packProjectSector orbOracle orbReps secMons secLen ms ws acc' ab'
    else none
  | _, _, _, _ => none

def checkSectorQ0Kron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (secLen : ℕ)
    (M_orbs : List Mon5)
    (tau0 : List Perm5) (Q0_0 : List (List ℤ)) (g0 : List (List GenTerm)) (y0 : List (List (ℤ × BitPath 11)))
    (tau1 : List Perm5) (Q0_1 : List (List ℤ)) (g1 : List (List GenTerm)) (y1 : List (List (ℤ × BitPath 11)))
    (tau2 : List Perm5) (Q0_2 : List (List ℤ)) (g2 : List (List GenTerm)) (y2 : List (List (ℤ × BitPath 11)))
    (tau3 : List Perm5) (Q0_3 : List (List ℤ)) (g3 : List (List GenTerm)) (y3 : List (List (ℤ × BitPath 11)))
    (q0Target : List ℤ) : Bool :=
  let secMons := (FT.toList secReps).take secLen
  (q0Target.length == 333) && (secMons.length == secLen) &&
  match computeBlockWPack secOracle secReps secLen M_orbs.length tau0 Q0_0 g0 y0,
        computeBlockWPack secOracle secReps secLen M_orbs.length tau1 Q0_1 g1 y1,
        computeBlockWPack secOracle secReps secLen M_orbs.length tau2 Q0_2 g2 y2,
        computeBlockWPack secOracle secReps secLen M_orbs.length tau3 Q0_3 g3 y3 with
  | some w0, some w1, some w2, some w3 =>
    let wAll := addPairLists (addPairLists w0 w1) (addPairLists w2 w3)
    match packProjectSector orbOracle orbReps secMons secLen M_orbs wAll 0 0 with
    | none => false
    | some (qPk, qAb) =>
      (qPk == kronPack 58 q0Target) && (qAb + listAbsSum q0Target < 288230376151711744) -- 2^58
  | _, _, _, _ => false

/-! #### Part 9C: Soundness of Sector `Q0` Kronecker Contraction & Master List Assembly -/

lemma dotPackAux_sound {d secLen : ℕ}
    (qRow : List ℤ) (yRow : List (ℤ × ℕ)) (csRow : Fin d → Fin secLen → ℤ)
    (hq : qRow.length = d) (hy : yRow.length = d)
    (hcs_bnd : ∀ j : Fin d, ∀ k : Fin secLen, |csRow j k| ≤ ((yRow.getD j.val (0, 0)).2 : ℤ))
    (hcs_pk : ∀ j : Fin d, ∑ k : Fin secLen, csRow j k * ((2 : ℤ) ^ 58) ^ k.val = (yRow.getD j.val (0, 0)).1) :
    ∀ (acc : ℤ) (aacc : ℕ),
      let res := dotPackAux qRow yRow acc aacc
      (∀ k : Fin secLen, |∑ j : Fin d, qRow.getD j.val 0 * csRow j k| ≤ ((res.2 - aacc : ℕ) : ℤ)) ∧
      aacc ≤ res.2 ∧
      acc + ∑ k : Fin secLen, (∑ j : Fin d, qRow.getD j.val 0 * csRow j k) * ((2 : ℤ) ^ 58) ^ k.val = res.1 := by
  induction d generalizing qRow yRow with
  | zero =>
    intro acc aacc
    have hq0 : qRow = [] := List.eq_nil_of_length_eq_zero hq
    subst hq0
    exact ⟨fun _ => by simp [dotPackAux], le_rfl, by simp [dotPackAux]⟩
  | succ n ih =>
    intro acc aacc
    cases qRow with | nil => simp at hq | cons q qs =>
    cases yRow with | nil => simp at hy | cons yp ys =>
    rcases yp with ⟨pk0, ab0⟩
    have hcs_bnd' : ∀ j : Fin n, ∀ k : Fin secLen, |csRow j.succ k| ≤ ((ys.getD j.val (0, 0)).2 : ℤ) :=
      fun j k => by simpa using hcs_bnd j.succ k
    have hcs_pk' : ∀ j : Fin n, ∑ k : Fin secLen, csRow j.succ k * ((2 : ℤ) ^ 58) ^ k.val = (ys.getD j.val (0, 0)).1 :=
      fun j => by simpa using hcs_pk j.succ
    by_cases hq0 : q = 0
    · have hbeq : (q == 0) = true := beq_iff_eq.mpr hq0
      have hstep : dotPackAux (q :: qs) ((pk0, ab0) :: ys) acc aacc = dotPackAux qs ys acc aacc := by
        simp [dotPackAux, hbeq]
      have hih := ih qs ys (fun j => csRow j.succ) (by simp at hq; omega) (by simp at hy; omega) hcs_bnd' hcs_pk' acc aacc
      rw [hstep]
      refine ⟨fun k => ?_, hih.2.1, ?_⟩
      · rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, List.getD_cons_zero, hq0, zero_mul, zero_add,
          Fin.val_succ, List.getD_cons_succ]; exact hih.1 k
      · have hrew : ∑ k : Fin secLen, (∑ j : Fin (n + 1), (q :: qs).getD j.val 0 * csRow j k) * ((2 : ℤ) ^ 58) ^ k.val =
            ∑ k : Fin secLen, (∑ j : Fin n, qs.getD j.val 0 * csRow j.succ k) * ((2 : ℤ) ^ 58) ^ k.val := by
          apply Finset.sum_congr rfl; intro k _
          rw [Fin.sum_univ_succ]; simp [hq0]
        rw [hrew]; exact hih.2.2
    · have hbeq : (q == 0) = false := beq_false_of_ne hq0
      have hstep : dotPackAux (q :: qs) ((pk0, ab0) :: ys) acc aacc =
          dotPackAux qs ys (acc + q * pk0) (aacc + q.natAbs * ab0) := by
        simp only [dotPackAux, hbeq, Bool.false_eq_true, ↓reduceIte, strictIntNat_eq]; rfl
      have hih := ih qs ys (fun j => csRow j.succ) (by simp at hq; omega) (by simp at hy; omega)
        hcs_bnd' hcs_pk' (acc + q * pk0) (aacc + q.natAbs * ab0)
      rw [hstep]
      refine ⟨fun k => ?_, by omega, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        have htri := abs_add_le (q * csRow 0 k) (∑ j : Fin n, qs.getD j.val 0 * csRow j.succ k)
        have h0k : |q * csRow 0 k| ≤ ((q.natAbs * ab0 : ℕ) : ℤ) := by
          rw [abs_mul, Int.abs_eq_natAbs]
          have hb0 : |csRow 0 k| ≤ (ab0 : ℤ) := by simpa using hcs_bnd 0 k
          have hnn : (0 : ℤ) ≤ (q.natAbs : ℤ) := by positivity
          have : (q.natAbs : ℤ) * |csRow 0 k| ≤ (q.natAbs : ℤ) * (ab0 : ℤ) := mul_le_mul_of_nonneg_left hb0 hnn
          simpa [Nat.cast_mul] using this
        have hrest := hih.1 k
        have hle := hih.2.1
        have hsub : (((dotPackAux qs ys (acc + q * pk0) (aacc + q.natAbs * ab0)).2 - aacc : ℕ) : ℤ) =
            (((dotPackAux qs ys (acc + q * pk0) (aacc + q.natAbs * ab0)).2 - (aacc + q.natAbs * ab0) : ℕ) : ℤ) +
            ((q.natAbs * ab0 : ℕ) : ℤ) := by omega
        linarith
      · have hpk0 : ∑ k : Fin secLen, csRow 0 k * ((2 : ℤ) ^ 58) ^ k.val = pk0 := by simpa using hcs_pk 0
        have hsplit : ∑ k : Fin secLen, (∑ j : Fin (n + 1), (q :: qs).getD j.val 0 * csRow j k) * ((2 : ℤ) ^ 58) ^ k.val =
            q * pk0 + ∑ k : Fin secLen, (∑ j : Fin n, qs.getD j.val 0 * csRow j.succ k) * ((2 : ℤ) ^ 58) ^ k.val := by
          rw [← hpk0, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]; ring
        rw [hsplit, ← hih.2.2]; ring

lemma updatePairList_length (idx : ℕ) (c pk : ℤ) (ab : ℕ) :
    ∀ (W : List (ℤ × ℕ)), (updatePairList idx c pk ab W).length = W.length
  | [] => by simp [updatePairList]
  | (p0, a0) :: rest => by
    cases idx with
    | zero =>
      simp only [updatePairList, strictIntNat_eq, List.length_cons]
    | succ k =>
      simp only [updatePairList, List.length_cons, updatePairList_length k c pk ab rest]

lemma updatePairList_getD (idx : ℕ) (c pk : ℤ) (ab : ℕ) :
    ∀ (W : List (ℤ × ℕ)) (o : ℕ), o < W.length →
      (updatePairList idx c pk ab W).getD o (0, 0) =
        if o = idx then ((W.getD o (0, 0)).1 + c * pk, (W.getD o (0, 0)).2 + c.natAbs * ab)
        else W.getD o (0, 0)
  | [], _, ho => by simp at ho
  | (p0, a0) :: rest, o, ho => by
    cases idx with
    | zero =>
      cases o with
      | zero =>
        simp only [updatePairList, strictIntNat_eq, ↓reduceIte, List.getD_cons_zero]
        rfl
      | succ o' =>
        simp only [updatePairList, strictIntNat_eq, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
    | succ k =>
      cases o with
      | zero => simp [updatePairList]
      | succ o' =>
        simp only [updatePairList, List.getD_cons_succ]
        rw [updatePairList_getD k c pk ab rest o' (by simp at ho; omega)]
        by_cases h : o' = k
        · subst h; simp
        · simp [h]

lemma pairInner_mon_eq_sum {secLen : ℕ} (m0 : Mon5) (g : SPoly)
    (secReps : FT Mon5 11) (cs : Fin secLen → ℤ)
    (hg : ∀ ξ : Fin 5 → ℂ, evalSPoly g ξ = ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ξ)
    (ζ : Fin 5 → ℂ) :
    pairInner [(1, m0)] g ζ =
      ∑ k : Fin secLen, (cs k : ℂ) * pairInner [(1, m0)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ := by
  unfold pairInner
  have h1 : ∀ π : Equiv.Perm (Fin 5), evalSPoly g (fun r => ζ (π r)) =
      ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) (fun r => ζ (π r)) :=
    fun π => hg (fun r => ζ (π r))
  have h2 : ∀ π : Equiv.Perm (Fin 5), evalSPoly g (fun r => starRingEnd ℂ (ζ (π r))) =
      ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) (fun r => starRingEnd ℂ (ζ (π r))) :=
    fun π => hg (fun r => starRingEnd ℂ (ζ (π r)))
  simp_rw [h1, h2, map_sum, map_mul, map_intCast, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro π _
  simp only [evalSPoly_cons, evalSPoly_nil, add_zero, Int.cast_one, one_mul]
  ring

/-- Soundness of `computeBlockWPack` connecting `24 * blockQ0` to an abstract orbit vector `W : Fin U → Fin secLen → ℤ`. -/
lemma computeBlockWPack_sound {d secLen : ℕ}
    (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op : YoungOp) (hop : op.isValid = true) (tauList : List Perm5)
    (Q0 : List (List ℤ)) (v : List SPoly) (gens : List (List GenTerm))
    (yList : List (List (ℤ × BitPath 11))) (wOut : List (ℤ × ℕ))
    (hQlen : Q0.length = d) (hQrows : ∀ qr ∈ Q0, qr.length = d)
    (hglen : gens.length = d) (hylen : yList.length = d)
    (hGenMeta : ∀ i : Fin d, ∀ t ∈ gens.getD i.val [],
      Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
      tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length)
    (hGen : ∀ i : Fin d, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v.getD i.val []) ξ =
      evalSPoly (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) ξ)
    (hY : ∀ j : Fin d, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op (v.getD j.val [])) ξ =
      evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ξ)
    (hcomp : computeBlockWPack secOracle secReps secLen M_orbs.length tauList Q0 gens yList = some wOut) :
    wOut.length = M_orbs.length ∧
    ∃ W : Fin M_orbs.length → Fin secLen → ℤ,
      (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |W o k| ≤ ((wOut.getD o.val (0, 0)).2 : ℤ)) ∧
      (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, W o k * ((2 : ℤ) ^ 58) ^ k.val = (wOut.getD o.val (0, 0)).1) ∧
      (∀ ζ : Fin 5 → ℂ, (24 : ℂ) * blockQ0 d Q0 v ζ =
        ∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (W o k : ℂ) *
          pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) := by
  unfold computeBlockWPack at hcomp
  cases hyt : mapOpt (fun tauInv => mapOpt (fun y => packPermIndexedAux secOracle secReps secLen tauInv y 0 0) yList) tauList with
  | none => rw [hyt] at hcomp; cases hcomp
  | some yTable =>
    rw [hyt] at hcomp; dsimp only at hcomp
    have hwOut_eq : wOut = accumBlockWPackRows yTable Q0 gens (List.replicate M_orbs.length (0, 0)) :=
      Option.some.inj hcomp.symm
    have hyt_s := mapOpt_sound _ tauList yTable hyt
    -- Extract csTable for every valid tauPos < tauList.length and j : Fin d
    have hcs_ex : ∀ (tp : ℕ), tp < tauList.length →
        ∃ csRow : Fin d → Fin secLen → ℤ,
          (∀ j : Fin d, ∀ k : Fin secLen, |csRow j k| ≤ (((yTable.getD tp []).getD j.val (0, 0)).2 : ℤ)) ∧
          (∀ j : Fin d, ∑ k : Fin secLen, csRow j k * ((2 : ℤ) ^ 58) ^ k.val = ((yTable.getD tp []).getD j.val (0, 0)).1) ∧
          (∀ j : Fin d, ∀ ξ : Fin 5 → ℂ,
            evalSPoly (permSPoly (tauList.getD tp idPerm5) (indexedToSPoly secReps (yList.getD j.val []))) ξ =
              ∑ k : Fin secLen, (csRow j k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ξ) ∧
          (yTable.getD tp []).length = d := by
      intro tp htp
      have hyt_len : yTable.length = tauList.length := hyt_s.1
      have htp_y : tp < yTable.length := hyt_len.symm ▸ htp
      have hrow_opt := hyt_s.2 tp htp htp_y
      have hrow_s := mapOpt_sound _ yList yTable[tp] hrow_opt
      have hget_tp : yTable.getD tp [] = yTable[tp] := getD_eq_getElem_self yTable [] tp htp_y
      have htau_tp : tauList.getD tp idPerm5 = tauList[tp] := getD_eq_getElem_self tauList idPerm5 tp htp
      have hcol : ∀ j : Fin d,
          ∃ cs : Fin secLen → ℤ,
            (∀ k : Fin secLen, |cs k| ≤ (((yTable.getD tp []).getD j.val (0, 0)).2 : ℤ)) ∧
            (∑ k : Fin secLen, cs k * ((2 : ℤ) ^ 58) ^ k.val = ((yTable.getD tp []).getD j.val (0, 0)).1) ∧
            (∀ ξ : Fin 5 → ℂ,
              evalSPoly (permSPoly (tauList.getD tp idPerm5) (indexedToSPoly secReps (yList.getD j.val []))) ξ =
                ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ξ) := by
        intro j
        have hjy : j.val < yList.length := hylen.symm ▸ j.isLt
        have hjt : j.val < yTable[tp].length := hrow_s.1.symm ▸ hjy
        have hpk := hrow_s.2 j.val hjy hjt
        have hget_j : (yTable.getD tp []).getD j.val (0, 0) = yTable[tp][j.val] := by
          rw [hget_tp, getD_eq_getElem_self _ (0, 0) j.val hjt]
        have hy_j : yList.getD j.val [] = yList[j.val] := getD_eq_getElem_self yList [] j.val hjy
        obtain ⟨cs, hb, _, hpk_eq, hev⟩ := packPermIndexedAux_sound secOracle secReps secLen tauList[tp] yList[j.val]
          0 yTable[tp][j.val].1 0 yTable[tp][j.val].2 hpk
        simp only [Nat.sub_zero, zero_add] at hb hpk_eq
        refine ⟨cs, fun k => by rw [hget_j]; exact hb k, by rw [hget_j]; exact hpk_eq, fun ξ => ?_⟩
        rw [htau_tp, hy_j]; exact hev ξ
      choose csRow hcsRow using hcol
      exact ⟨csRow, fun j k => (hcsRow j).1 k, fun j => (hcsRow j).2.1, fun j => (hcsRow j).2.2,
        by rw [hget_tp, hrow_s.1, hylen]⟩
    -- Prove step lemma for a single GenTerm list and a row qRow
    have hstep_gen : ∀ (qRow : List ℤ) (gRow : List GenTerm) (W0 : List (ℤ × ℕ)) (F0 : Fin M_orbs.length → Fin secLen → ℤ),
        qRow.length = d →
        W0.length = M_orbs.length →
        (∀ t ∈ gRow, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
          tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length) →
        (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |F0 o k| ≤ ((W0.getD o.val (0, 0)).2 : ℤ)) →
        (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, F0 o k * ((2 : ℤ) ^ 58) ^ k.val = (W0.getD o.val (0, 0)).1) →
        let W1 := accumGenWPack yTable qRow gRow W0
        W1.length = M_orbs.length ∧
        ∃ F1 : Fin M_orbs.length → Fin secLen → ℤ,
          (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |F1 o k| ≤ ((W1.getD o.val (0, 0)).2 : ℤ)) ∧
          (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, F1 o k * ((2 : ℤ) ^ 58) ^ k.val = (W1.getD o.val (0, 0)).1) ∧
          (∀ ζ : Fin 5 → ℂ,
            (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (F1 o k : ℂ) *
              pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) =
            (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (F0 o k : ℂ) *
              pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) +
            ∑ j : Fin d, ((qRow.getD j.val 0 : ℤ) : ℂ) *
              pairInner (expandGen M_orbs gRow) (indexedToSPoly secReps (yList.getD j.val [])) ζ) := by
      intro qRow gRow
      induction gRow with
      | nil =>
        intro W0 F0 _ hWlen _ hFb hFp
        exact ⟨hWlen, F0, hFb, hFp, fun _ => by simp [expandGen, pairInner, evalSPoly]⟩
      | cons t ts ih =>
        intro W0 F0 hqr hWlen hgt hFb hFp
        rcases t with ⟨c, oi, tau, tauInv, tauPos⟩
        have ht := hgt (c, oi, tau, tauInv, tauPos) (by simp)
        dsimp only at ht
        obtain ⟨csRow, hcs_b, hcs_p, hcs_ev, hyrow_len⟩ := hcs_ex tauPos ht.2.2.2
        have hdot := dotPackAux_sound qRow (yTable.getD tauPos []) csRow hqr hyrow_len hcs_b hcs_p 0 0
        simp only [Nat.sub_zero, zero_add] at hdot
        set dp := dotPackAux qRow (yTable.getD tauPos []) 0 0
        set Wmid := updatePairList oi c dp.1 dp.2 W0
        let o0 : Fin M_orbs.length := ⟨oi, ht.2.1⟩
        let Fmid : Fin M_orbs.length → Fin secLen → ℤ := fun o k =>
          if o = o0 then F0 o k + c * ∑ j : Fin d, qRow.getD j.val 0 * csRow j k else F0 o k
        have hWmid_len : Wmid.length = M_orbs.length := (updatePairList_length _ _ _ _ _).trans hWlen
        have hFmid_b : ∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |Fmid o k| ≤ ((Wmid.getD o.val (0, 0)).2 : ℤ) := by
          intro o k
          have hupd := updatePairList_getD oi c dp.1 dp.2 W0 o.val (hWlen.symm ▸ o.isLt)
          dsimp only [Wmid, Fmid]
          rw [hupd]
          by_cases ho : o = o0
          · subst ho
            have hval : o0.val = oi := rfl
            simp only [hval, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
            have htri := abs_add_le (F0 o0 k) (c * ∑ j : Fin d, qRow.getD j.val 0 * csRow j k)
            have hf0 := hFb o0 k
            have hd0 := hdot.1 k
            have hcm : |c * ∑ j : Fin d, qRow.getD j.val 0 * csRow j k| ≤ (c.natAbs : ℤ) * (dp.2 : ℤ) := by
              rw [abs_mul, Int.abs_eq_natAbs]
              exact mul_le_mul_of_nonneg_left hd0 (by positivity)
            rw [hval] at hf0
            linarith
          · have hne : o.val ≠ oi := fun h => ho (Fin.ext h)
            simp only [ho, hne, ↓reduceIte]
            exact hFb o k
        have hFmid_p : ∀ o : Fin M_orbs.length, ∑ k : Fin secLen, Fmid o k * ((2 : ℤ) ^ 58) ^ k.val = (Wmid.getD o.val (0, 0)).1 := by
          intro o
          have hupd := updatePairList_getD oi c dp.1 dp.2 W0 o.val (hWlen.symm ▸ o.isLt)
          dsimp only [Wmid, Fmid]
          rw [hupd]
          by_cases ho : o = o0
          · subst ho
            have hval : o0.val = oi := rfl
            simp only [hval, ↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            have hp0 := hFp o0; rw [hval] at hp0
            rw [hp0, hdot.2.2]
          · have hne : o.val ≠ oi := fun h => ho (Fin.ext h)
            simp only [ho, hne, ↓reduceIte]
            exact hFp o
        have hrest := ih Wmid Fmid hqr hWmid_len (fun x hx => hgt x (by simp [hx])) hFmid_b hFmid_p
        have hW1_eq : accumGenWPack yTable qRow ((c, oi, tau, tauInv, tauPos) :: ts) W0 =
            accumGenWPack yTable qRow ts Wmid := by
          simp only [accumGenWPack, strictIntNat_eq]; rfl
        dsimp only; rw [hW1_eq]
        refine ⟨hrest.1, ?_⟩
        obtain ⟨F1, hF1b, hF1p, hF1ev⟩ := hrest.2
        refine ⟨F1, hF1b, hF1p, fun ζ => ?_⟩
        rw [hF1ev ζ]
        -- Relate Fmid sum to F0 sum + single term t
        have hFmid_sum :
            (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (Fmid o k : ℂ) *
              pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) =
            (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (F0 o k : ℂ) *
              pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) +
            ∑ j : Fin d, ((qRow.getD j.val 0 : ℤ) : ℂ) *
              pairInner [(c, permMon tau (M_orbs.getD oi zeroMon))] (indexedToSPoly secReps (yList.getD j.val [])) ζ := by
          have hdiff :
              (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (Fmid o k : ℂ) *
                pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) -
              (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (F0 o k : ℂ) *
                pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) =
              ∑ k : Fin secLen, ((c * ∑ j : Fin d, qRow.getD j.val 0 * csRow j k : ℤ) : ℂ) *
                pairInner [(1, M_orbs.getD oi zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single o0]
            · rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro k _
              simp only [Fmid, ↓reduceIte, Int.cast_add]; ring
            · intro o _ hne
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_eq_zero; intro k _
              simp [Fmid, hne]
            · intro h; exact absurd (Finset.mem_univ o0) h
          have hrhs :
              (∑ k : Fin secLen, ((c * ∑ j : Fin d, qRow.getD j.val 0 * csRow j k : ℤ) : ℂ) *
                pairInner [(1, M_orbs.getD oi zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) =
              ∑ j : Fin d, ((qRow.getD j.val 0 : ℤ) : ℂ) *
                pairInner [(c, permMon tau (M_orbs.getD oi zeroMon))] (indexedToSPoly secReps (yList.getD j.val [])) ζ := by
            have hterm : ∀ j : Fin d,
                pairInner [(c, permMon tau (M_orbs.getD oi zeroMon))] (indexedToSPoly secReps (yList.getD j.val [])) ζ =
                (c : ℂ) * ∑ k : Fin secLen, (csRow j k : ℂ) *
                  pairInner [(1, M_orbs.getD oi zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ := by
              intro j
              have hsc : ([(c, permMon tau (M_orbs.getD oi zeroMon))] : SPoly) =
                  scaleSPoly c (permSPoly tau [(1, M_orbs.getD oi zeroMon)]) := by simp [scaleSPoly, permSPoly]
              rw [hsc, pairInner_scale_left, pairInner_permSPoly_adj tau tauInv ht.1]
              have hev1 := hcs_ev j
              rw [ht.2.2.1] at hev1
              rw [pairInner_mon_eq_sum (M_orbs.getD oi zeroMon) _ secReps (csRow j) hev1 ζ]
            simp_rw [hterm]
            push_cast
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _; ring
          linear_combination hdiff + hrhs
        rw [hFmid_sum]
        have hjoin :
            (∑ j : Fin d, ((qRow.getD j.val 0 : ℤ) : ℂ) *
              pairInner [(c, permMon tau (M_orbs.getD oi zeroMon))] (indexedToSPoly secReps (yList.getD j.val [])) ζ) +
            (∑ j : Fin d, ((qRow.getD j.val 0 : ℤ) : ℂ) *
              pairInner (expandGen M_orbs ts) (indexedToSPoly secReps (yList.getD j.val [])) ζ) =
            ∑ j : Fin d, ((qRow.getD j.val 0 : ℤ) : ℂ) *
              pairInner (expandGen M_orbs ((c, oi, tau, tauInv, tauPos) :: ts)) (indexedToSPoly secReps (yList.getD j.val [])) ζ := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          have hsp : pairInner (expandGen M_orbs ((c, oi, tau, tauInv, tauPos) :: ts)) (indexedToSPoly secReps (yList.getD j.val [])) ζ =
              pairInner [(c, permMon tau (M_orbs.getD oi zeroMon))] (indexedToSPoly secReps (yList.getD j.val [])) ζ +
              pairInner (expandGen M_orbs ts) (indexedToSPoly secReps (yList.getD j.val [])) ζ :=
            pairInner_add_left [(c, permMon tau (M_orbs.getD oi zeroMon))] (expandGen M_orbs ts) _ ζ
          rw [hsp]; ring
        linear_combination hjoin
    -- Now induct over Q0 and gens!
    have hrows : ∀ (m : ℕ) (qRows : List (List ℤ)) (gRows : List (List GenTerm))
        (W0 : List (ℤ × ℕ)) (F0 : Fin M_orbs.length → Fin secLen → ℤ),
        qRows.length = m → gRows.length = m → W0.length = M_orbs.length →
        (∀ qr ∈ qRows, qr.length = d) →
        (∀ gr ∈ gRows, ∀ t ∈ gr, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
          tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length) →
        (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |F0 o k| ≤ ((W0.getD o.val (0, 0)).2 : ℤ)) →
        (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, F0 o k * ((2 : ℤ) ^ 58) ^ k.val = (W0.getD o.val (0, 0)).1) →
        let W1 := accumBlockWPackRows yTable qRows gRows W0
        W1.length = M_orbs.length ∧
        ∃ F1 : Fin M_orbs.length → Fin secLen → ℤ,
          (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |F1 o k| ≤ ((W1.getD o.val (0, 0)).2 : ℤ)) ∧
          (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, F1 o k * ((2 : ℤ) ^ 58) ^ k.val = (W1.getD o.val (0, 0)).1) ∧
          (∀ ζ : Fin 5 → ℂ,
            (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (F1 o k : ℂ) *
              pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) =
            (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (F0 o k : ℂ) *
              pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) +
            ∑ i : Fin m, ∑ j : Fin d, (((qRows.getD i.val []).getD j.val 0 : ℤ) : ℂ) *
              pairInner (expandGen M_orbs (gRows.getD i.val [])) (indexedToSPoly secReps (yList.getD j.val [])) ζ) := by
      intro m
      induction m with
      | zero =>
        intro qRows gRows W0 F0 hq hg hWlen _ _ hFb hFp
        have hq0 : qRows = [] := List.eq_nil_of_length_eq_zero hq
        have hg0 : gRows = [] := List.eq_nil_of_length_eq_zero hg
        subst hq0; subst hg0
        exact ⟨hWlen, F0, hFb, hFp, fun _ => by simp⟩
      | succ k ih =>
        intro qRows gRows W0 F0 hq hg hWlen hqrs hgrs hFb hFp
        cases qRows with | nil => simp at hq | cons qr qrs =>
        cases gRows with | nil => simp at hg | cons gr grs =>
        have h1 := hstep_gen qr gr W0 F0 (hqrs qr (by simp)) hWlen (hgrs gr (by simp)) hFb hFp
        obtain ⟨Fmid, hFmb, hFmp, hFmev⟩ := h1.2
        have h2 := ih qrs grs (accumGenWPack yTable qr gr W0) Fmid
          (by simp at hq; omega) (by simp at hg; omega) h1.1
          (fun r hr => hqrs r (by simp [hr])) (fun r hr => hgrs r (by simp [hr])) hFmb hFmp
        refine ⟨h2.1, ?_⟩
        obtain ⟨F1, hF1b, hF1p, hF1ev⟩ := h2.2
        refine ⟨F1, hF1b, hF1p, fun ζ => ?_⟩
        rw [hF1ev ζ, hFmev ζ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        ring
    have hg_all : ∀ gr ∈ gens, ∀ t ∈ gr,
        Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
        tauList.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauList.length := by
      intro gr hgr t ht
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgr
      have hi : idx < d := by rw [← hglen]; exact hidx
      rw [← getD_eq_getElem_self gens [] idx hidx] at ht
      exact hGenMeta ⟨idx, hi⟩ t ht
    have hzero_get : ∀ o : Fin M_orbs.length, (List.replicate M_orbs.length ((0 : ℤ), (0 : ℕ))).getD o.val (0, 0) = (0, 0) := by
      intro o
      rw [getD_eq_getElem_self _ (0, 0) o.val (by simp [o.isLt]), List.getElem_replicate]
    have hmain := hrows d Q0 gens (List.replicate M_orbs.length (0, 0)) (fun _ _ => 0)
      hQlen hglen (by simp) hQrows hg_all
      (fun o _ => by rw [hzero_get o]; simp)
      (fun o => by rw [hzero_get o]; simp)
    rw [hwOut_eq]
    refine ⟨hmain.1, ?_⟩
    obtain ⟨W, hWb, hWp, hWev⟩ := hmain.2
    refine ⟨W, hWb, hWp, fun ζ => ?_⟩
    rw [hWev ζ]
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    unfold blockQ0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have hpair : (24 : ℂ) * pairInner (v.getD i.val []) (v.getD j.val []) ζ =
        pairInner (expandGen M_orbs (gens.getD i.val [])) (indexedToSPoly secReps (yList.getD j.val [])) ζ := by
      have h1 : (24 : ℂ) * pairInner (v.getD i.val []) (v.getD j.val []) ζ =
          pairInner (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) (v.getD j.val []) ζ := by
        unfold pairInner; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro π _
        rw [← hGen i (fun k => ζ (π k)), ← hGen i (fun k => starRingEnd ℂ (ζ (π k)))]; ring
      rw [h1, pairInner_applyYoung_adj op hop]
      unfold pairInner; apply Finset.sum_congr rfl; intro π _
      rw [hY j (fun k => ζ (π k)), hY j (fun k => starRingEnd ℂ (ζ (π k)))]
    rw [← hpair]; ring

lemma packProjectOrbitRow_sound (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9) (m0 : Mon5) :
    ∀ (ms : List Mon5) (cs : List ℤ) (acc pk : ℤ) (ab ab' : ℕ),
      packProjectOrbitRow orbOracle orbReps m0 ms cs acc ab = some (pk, ab') →
      ms.length = cs.length ∧
      ∃ out : Fin 333 → ℤ,
        (∀ k : Fin 333, |out k| ≤ ((ab' - ab : ℕ) : ℤ)) ∧
        ab ≤ ab' ∧
        acc + ∑ k : Fin 333, out k * ((2 : ℤ) ^ 58) ^ k.val = pk ∧
        (∀ ζ : Fin 5 → ℂ,
          (∑ j : Fin cs.length, (cs.getD j.val 0 : ℂ) * pairInner [(1, m0)] [(1, ms.getD j.val zeroMon)] ζ) =
            ∑ k : Fin 333, (out k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ)
  | [], [], acc, pk, ab, ab', h => by
    simp only [packProjectOrbitRow, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => 0, fun _ => by simp, le_rfl, by simp, fun _ => by simp⟩
  | [], _ :: _, _, _, _, _, h => by simp [packProjectOrbitRow] at h
  | _ :: _, [], _, _, _, _, h => by simp [packProjectOrbitRow] at h
  | m :: ms, c :: cs, acc, pk, ab, ab', h => by
    simp only [packProjectOrbitRow] at h
    by_cases hc0 : (c == 0) = true
    · simp only [hc0, ↓reduceIte] at h
      have hc : c = 0 := beq_iff_eq.mp hc0
      obtain ⟨hlen, out, hb, hle, hpk, hev⟩ := packProjectOrbitRow_sound orbOracle orbReps m0 ms cs acc pk ab ab' h
      refine ⟨by simp [hlen], out, hb, hle, hpk, fun ζ => ?_⟩
      rw [List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, hc, Int.cast_zero, zero_mul, zero_add,
        Fin.val_succ, List.getD_cons_succ]
      exact hev ζ
    · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h
      generalize hm_eq : canonPair (Mon5.prod m0 m) = mc at h
      cases mc with
      | mk a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 =>
        dsimp only at h
        set m' : Mon5 := ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩
        set p := orbOracle m'
        rw [FT.getWithIdx_zero] at h; dsimp only at h
        by_cases hcond : (decide (p.toNat < 333) && monBeq (FT.get p orbReps) m') = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlt : p.toNat < 333 := hcond.1
          have hrep : FT.get p orbReps = m' := (monBeq_eq_true_iff _ _).mp hcond.2
          rw [strictIntNat_eq] at h
          obtain ⟨hlen, out', hb', hle', hpk', hev'⟩ :=
            packProjectOrbitRow_sound orbOracle orbReps m0 ms cs (Int.add acc (shiftMul 58 p.toNat c)) pk
              (ab + c.natAbs) ab' h
          let idx : Fin 333 := ⟨p.toNat, hlt⟩
          let out : Fin 333 → ℤ := fun k => if k = idx then out' k + c else out' k
          refine ⟨by simp [hlen], out, ?_, by omega, ?_, ?_⟩
          · intro k; dsimp only [out]; split_ifs
            · have hk' := hb' k
              have hc_abs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
              have htri := abs_add_le (out' k) c
              have hsub : ((ab' - ab : ℕ) : ℤ) = ((ab' - (ab + c.natAbs) : ℕ) : ℤ) + (c.natAbs : ℤ) := by omega
              linarith
            · have hk' := hb' k
              have hsub : ((ab' - (ab + c.natAbs) : ℕ) : ℤ) ≤ ((ab' - ab : ℕ) : ℤ) := by omega
              linarith
          · have hsum_out : ∑ k : Fin 333, out k * ((2 : ℤ) ^ 58) ^ k.val =
                (∑ k : Fin 333, out' k * ((2 : ℤ) ^ 58) ^ k.val) + c * ((2 : ℤ) ^ 58) ^ idx.val := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => out k * ((2 : ℤ) ^ 58) ^ k.val) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => out' k * ((2 : ℤ) ^ 58) ^ k.val) (Finset.mem_univ idx)]
              have hrest : ∑ k ∈ Finset.univ.erase idx, out k * ((2 : ℤ) ^ 58) ^ k.val =
                  ∑ k ∈ Finset.univ.erase idx, out' k * ((2 : ℤ) ^ 58) ^ k.val := by
                apply Finset.sum_congr rfl; intro k hk; simp [out, Finset.ne_of_mem_erase hk]
              rw [hrest]; simp [out]; ring
            rw [hsum_out, ← hpk']
            change acc + ((∑ k : Fin 333, out' k * ((2 : ℤ) ^ 58) ^ k.val) + c * ((2 : ℤ) ^ 58) ^ p.toNat) =
              (acc + shiftMul 58 p.toNat c) + ∑ k : Fin 333, out' k * ((2 : ℤ) ^ 58) ^ k.val
            rw [shiftMul_eq]; ring
          · intro ζ
            rw [List.length_cons, Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
            rw [hev' ζ, pairInner_mon_mon]
            have hsum_ev : ∑ k : Fin 333, (out k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
                (∑ k : Fin 333, (out' k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ) +
                (c : ℂ) * orbPairSum ((FT.toList orbReps).getD idx.val zeroMon) ζ := by
              rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => (out k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ) (Finset.mem_univ idx),
                  ← Finset.add_sum_erase Finset.univ (fun k : Fin 333 => (out' k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ)
                    (Finset.mem_univ idx)]
              have hrest : ∑ k ∈ Finset.univ.erase idx, (out k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
                  ∑ k ∈ Finset.univ.erase idx, (out' k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
                apply Finset.sum_congr rfl; intro k hk; simp [out, Finset.ne_of_mem_erase hk]
              rw [hrest]; simp [out]; ring
            have hget : (FT.toList orbReps).getD idx.val zeroMon = m' := by
              rw [← FT.get_eq_toList_getD zeroMon p orbReps, hrep]
            have horb : orbPairSum m' ζ = orbPairSum (Mon5.prod m0 m) ζ := by
              rw [← hm_eq, orbPairSum_canonPair]
            rw [hsum_ev, hget, horb]; simp; ring
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h

lemma packProjectSector_sound (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secMons : List Mon5) (secLen : ℕ) (hsm : secMons.length = secLen) :
    ∀ (M_orbs : List Mon5) (wAll : List (ℤ × ℕ)) (W : Fin M_orbs.length → Fin secLen → ℤ)
      (acc pk : ℤ) (ab ab' : ℕ),
      wAll.length = M_orbs.length →
      (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |W o k| ≤ ((wAll.getD o.val (0, 0)).2 : ℤ)) →
      (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, W o k * ((2 : ℤ) ^ 58) ^ k.val = (wAll.getD o.val (0, 0)).1) →
      packProjectSector orbOracle orbReps secMons secLen M_orbs wAll acc ab = some (pk, ab') →
      ∃ out : Fin 333 → ℤ,
        (∀ k : Fin 333, |out k| ≤ ((ab' - ab : ℕ) : ℤ)) ∧
        ab ≤ ab' ∧
        acc + ∑ k : Fin 333, out k * ((2 : ℤ) ^ 58) ^ k.val = pk ∧
        (∀ ζ : Fin 5 → ℂ,
          (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (W o k : ℂ) *
            pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, secMons.getD k.val zeroMon)] ζ) =
          ∑ k : Fin 333, (out k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ)
  | [], [], _, acc, pk, ab, ab', _, _, _, h => by
    simp only [packProjectSector, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => 0, fun _ => by simp, le_rfl, by simp, fun _ => by simp⟩
  | [], _ :: _, _, _, _, _, _, hw, _, _, _ => by simp at hw
  | _ :: _, [], _, _, _, _, _, hw, _, _, _ => by simp at hw
  | m0 :: ms, (pk0, ab0) :: ws, W, acc, pk, ab, ab', hw, hWb, hWp, h => by
    simp only [packProjectSector] at h
    by_cases hab0 : ab0 < 144115188075855872
    · simp only [hab0, ↓reduceIte] at h
      cases hunp : unpackSignedInt 58 secLen pk0 with
      | none => rw [hunp] at h; cases h
      | some cs =>
        rw [hunp] at h; dsimp only at h
        cases hrow : packProjectOrbitRow orbOracle orbReps m0 secMons cs acc ab with
        | none => rw [hrow] at h; cases h
        | some r1 =>
          rw [hrow] at h; dsimp only at h
          have hW0_unp := unpackSignedInt_eq_fin 58 (by omega) (W 0) pk0 cs
            (fun k => by
              have hb := hWb 0 k
              simp only [Fin.val_zero, List.getD_cons_zero] at hb
              have hlt : (ab0 : ℤ) < (2 : ℤ) ^ (58 - 1) := by norm_num; exact_mod_cast hab0
              linarith)
            (by simpa using hWp 0) hunp
          obtain ⟨_, out1, hb1, hle1, hpk1, hev1⟩ := packProjectOrbitRow_sound orbOracle orbReps m0 secMons cs acc r1.1 ab r1.2 hrow
          obtain ⟨out2, hb2, hle2, hpk2, hev2⟩ :=
            packProjectSector_sound orbOracle orbReps secMons secLen hsm ms ws (fun o => W o.succ) r1.1 pk r1.2 ab'
              (by simp at hw; omega)
              (fun o k => by simpa using hWb o.succ k)
              (fun o => by simpa using hWp o.succ) h
          refine ⟨fun k => out1 k + out2 k, ?_, by omega, ?_, ?_⟩
          · intro k
            have htri := abs_add_le (out1 k) (out2 k)
            have b1 := hb1 k; have b2 := hb2 k
            have hsub : ((ab' - ab : ℕ) : ℤ) = ((r1.2 - ab : ℕ) : ℤ) + ((ab' - r1.2 : ℕ) : ℤ) := by omega
            linarith
          · simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← hpk2, ← hpk1]; ring
          · intro ζ
            conv_lhs => simp only [List.length_cons]; rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
            have h0_eq : (∑ k : Fin secLen, (W 0 k : ℂ) * pairInner [(1, m0)] [(1, secMons.getD k.val zeroMon)] ζ) =
                ∑ k : Fin 333, (out1 k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
              rw [← hev1 ζ]
              refine Finset.sum_bij (fun k _ => ⟨k.val, hW0_unp.1.symm ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro i _ j _ heq; exact Fin.ext (congrArg (fun x : Fin cs.length => x.val) heq)
              · intro k _; exact ⟨⟨k.val, hW0_unp.1 ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro k _; rw [hW0_unp.2 k]
            rw [h0_eq, hev2 ζ]
            simp_rw [Int.cast_add, add_mul, Finset.sum_add_distrib]
    · simp only [hab0, ↓reduceIte] at h; cases h

lemma addPairLists_length : ∀ (a b : List (ℤ × ℕ)), a.length = b.length → (addPairLists a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by simp only [addPairLists, List.length_cons, addPairLists_length as bs (by simp at h; omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma addPairLists_getD :
    ∀ (a b : List (ℤ × ℕ)) (i : ℕ), a.length = b.length → i < a.length →
      (addPairLists a b).getD i (0, 0) = ((a.getD i (0, 0)).1 + (b.getD i (0, 0)).1, (a.getD i (0, 0)).2 + (b.getD i (0, 0)).2)
  | [], [], _, _, hi => by simp at hi
  | (p1, a1) :: _, (p2, a2) :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, i + 1, h, hi => addPairLists_getD as bs i (by simp at h; omega) (by simp at hi; omega)
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

/-- **Sector `Q0` Kronecker Soundness Theorem**: combines all 4 blocks of a sector into a single 333-vector `q0Target`! -/
theorem eval_checkSectorQ0Kron {d0 d1 d2 d3 secLen : ℕ}
    (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op0 op1 op2 op3 : YoungOp)
    (hop0 : op0.isValid = true) (hop1 : op1.isValid = true) (hop2 : op2.isValid = true) (hop3 : op3.isValid = true)
    (tau0 tau1 tau2 tau3 : List Perm5)
    (Q0_0 Q0_1 Q0_2 Q0_3 : List (List ℤ))
    (v0 v1 v2 v3 : List SPoly) (g0 g1 g2 g3 : List (List GenTerm))
    (y0 y1 y2 y3 : List (List (ℤ × BitPath 11))) (q0Target : List ℤ)
    (hQ0 : Q0_0.length = d0) (hQ0r : ∀ qr ∈ Q0_0, qr.length = d0) (hg0 : g0.length = d0) (hy0 : y0.length = d0)
    (hm0 : ∀ i : Fin d0, ∀ t ∈ g0.getD i.val [], Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧ tau0.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tau0.length)
    (hG0 : ∀ i : Fin d0, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v0.getD i.val []) ξ = evalSPoly (applyYoungL op0 (expandGen M_orbs (g0.getD i.val []))) ξ)
    (hY0 : ∀ j : Fin d0, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op0 (v0.getD j.val [])) ξ = evalSPoly (indexedToSPoly secReps (y0.getD j.val [])) ξ)
    (hQ1 : Q0_1.length = d1) (hQ1r : ∀ qr ∈ Q0_1, qr.length = d1) (hg1 : g1.length = d1) (hy1 : y1.length = d1)
    (hm1 : ∀ i : Fin d1, ∀ t ∈ g1.getD i.val [], Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧ tau1.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tau1.length)
    (hG1 : ∀ i : Fin d1, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v1.getD i.val []) ξ = evalSPoly (applyYoungL op1 (expandGen M_orbs (g1.getD i.val []))) ξ)
    (hY1 : ∀ j : Fin d1, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op1 (v1.getD j.val [])) ξ = evalSPoly (indexedToSPoly secReps (y1.getD j.val [])) ξ)
    (hQ2 : Q0_2.length = d2) (hQ2r : ∀ qr ∈ Q0_2, qr.length = d2) (hg2 : g2.length = d2) (hy2 : y2.length = d2)
    (hm2 : ∀ i : Fin d2, ∀ t ∈ g2.getD i.val [], Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧ tau2.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tau2.length)
    (hG2 : ∀ i : Fin d2, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v2.getD i.val []) ξ = evalSPoly (applyYoungL op2 (expandGen M_orbs (g2.getD i.val []))) ξ)
    (hY2 : ∀ j : Fin d2, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op2 (v2.getD j.val [])) ξ = evalSPoly (indexedToSPoly secReps (y2.getD j.val [])) ξ)
    (hQ3 : Q0_3.length = d3) (hQ3r : ∀ qr ∈ Q0_3, qr.length = d3) (hg3 : g3.length = d3) (hy3 : y3.length = d3)
    (hm3 : ∀ i : Fin d3, ∀ t ∈ g3.getD i.val [], Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧ tau3.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tau3.length)
    (hG3 : ∀ i : Fin d3, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v3.getD i.val []) ξ = evalSPoly (applyYoungL op3 (expandGen M_orbs (g3.getD i.val []))) ξ)
    (hY3 : ∀ j : Fin d3, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op3 (v3.getD j.val [])) ξ = evalSPoly (indexedToSPoly secReps (y3.getD j.val [])) ξ)
    (hchk : checkSectorQ0Kron orbOracle orbReps secOracle secReps secLen M_orbs
      tau0 Q0_0 g0 y0 tau1 Q0_1 g1 y1 tau2 Q0_2 g2 y2 tau3 Q0_3 g3 y3 q0Target = true)
    (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps q0Target ζ =
      (24 : ℂ) * (blockQ0 d0 Q0_0 v0 ζ + blockQ0 d1 Q0_1 v1 ζ + blockQ0 d2 Q0_2 v2 ζ + blockQ0 d3 Q0_3 v3 ζ) := by
  unfold checkSectorQ0Kron at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hqt_len, hsm_len⟩, hchk⟩
  set secMons := (FT.toList secReps).take secLen
  cases hw0 : computeBlockWPack secOracle secReps secLen M_orbs.length tau0 Q0_0 g0 y0 with
  | none => rw [hw0] at hchk; simp at hchk
  | some w0 =>
    rw [hw0] at hchk
    cases hw1 : computeBlockWPack secOracle secReps secLen M_orbs.length tau1 Q0_1 g1 y1 with
    | none => rw [hw1] at hchk; simp at hchk
    | some w1 =>
      rw [hw1] at hchk
      cases hw2 : computeBlockWPack secOracle secReps secLen M_orbs.length tau2 Q0_2 g2 y2 with
      | none => rw [hw2] at hchk; simp at hchk
      | some w2 =>
        rw [hw2] at hchk
        cases hw3 : computeBlockWPack secOracle secReps secLen M_orbs.length tau3 Q0_3 g3 y3 with
        | none => rw [hw3] at hchk; simp at hchk
        | some w3 =>
          rw [hw3] at hchk; dsimp only at hchk
          set wAll := addPairLists (addPairLists w0 w1) (addPairLists w2 w3)
          cases hp : packProjectSector orbOracle orbReps secMons secLen M_orbs wAll 0 0 with
          | none => rw [hp] at hchk; simp at hchk
          | some r =>
            rw [hp] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
            obtain ⟨hl0, W0, hb0, hp0, he0⟩ := computeBlockWPack_sound secOracle secReps M_orbs op0 hop0 tau0 Q0_0 v0 g0 y0 w0 hQ0 hQ0r hg0 hy0 hm0 hG0 hY0 hw0
            obtain ⟨hl1, W1, hb1, hp1, he1⟩ := computeBlockWPack_sound secOracle secReps M_orbs op1 hop1 tau1 Q0_1 v1 g1 y1 w1 hQ1 hQ1r hg1 hy1 hm1 hG1 hY1 hw1
            obtain ⟨hl2, W2, hb2, hp2, he2⟩ := computeBlockWPack_sound secOracle secReps M_orbs op2 hop2 tau2 Q0_2 v2 g2 y2 w2 hQ2 hQ2r hg2 hy2 hm2 hG2 hY2 hw2
            obtain ⟨hl3, W3, hb3, hp3, he3⟩ := computeBlockWPack_sound secOracle secReps M_orbs op3 hop3 tau3 Q0_3 v3 g3 y3 w3 hQ3 hQ3r hg3 hy3 hm3 hG3 hY3 hw3
            let Wall : Fin M_orbs.length → Fin secLen → ℤ := fun o k => W0 o k + W1 o k + W2 o k + W3 o k
            have hl01 : (addPairLists w0 w1).length = M_orbs.length := (addPairLists_length w0 w1 (hl0.trans hl1.symm)).trans hl0
            have hl23 : (addPairLists w2 w3).length = M_orbs.length := (addPairLists_length w2 w3 (hl2.trans hl3.symm)).trans hl2
            have hlAll : wAll.length = M_orbs.length := (addPairLists_length _ _ (hl01.trans hl23.symm)).trans hl01
            have hgetAll : ∀ o : Fin M_orbs.length,
                wAll.getD o.val (0, 0) =
                  ((w0.getD o.val (0, 0)).1 + (w1.getD o.val (0, 0)).1 + (w2.getD o.val (0, 0)).1 + (w3.getD o.val (0, 0)).1,
                   (w0.getD o.val (0, 0)).2 + (w1.getD o.val (0, 0)).2 + (w2.getD o.val (0, 0)).2 + (w3.getD o.val (0, 0)).2) := by
              intro o
              dsimp only [wAll]
              rw [addPairLists_getD _ _ o.val (hl01.trans hl23.symm) (hl01.symm ▸ o.isLt),
                  addPairLists_getD w0 w1 o.val (hl0.trans hl1.symm) (hl0.symm ▸ o.isLt),
                  addPairLists_getD w2 w3 o.val (hl2.trans hl3.symm) (hl2.symm ▸ o.isLt)]
              ext <;> dsimp only <;> ring
            have hWall_b : ∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |Wall o k| ≤ ((wAll.getD o.val (0, 0)).2 : ℤ) := by
              intro o k; rw [hgetAll o]; dsimp only [Wall]
              have t1 := abs_add_le (W0 o k + W1 o k + W2 o k) (W3 o k)
              have t2 := abs_add_le (W0 o k + W1 o k) (W2 o k)
              have t3 := abs_add_le (W0 o k) (W1 o k)
              have b0 := hb0 o k; have b1 := hb1 o k; have b2 := hb2 o k; have b3 := hb3 o k
              push_cast; linarith
            have hWall_p : ∀ o : Fin M_orbs.length, ∑ k : Fin secLen, Wall o k * ((2 : ℤ) ^ 58) ^ k.val = (wAll.getD o.val (0, 0)).1 := by
              intro o; rw [hgetAll o]; dsimp only [Wall]
              simp_rw [add_mul, Finset.sum_add_distrib]
              rw [hp0 o, hp1 o, hp2 o, hp3 o]
            obtain ⟨out, hout_b, _, hout_p, hout_ev⟩ :=
              packProjectSector_sound orbOracle orbReps secMons secLen hsm_len M_orbs wAll Wall 0 r.1 0 r.2
                hlAll hWall_b hWall_p hp
            simp only [Nat.sub_zero, zero_add] at hout_b hout_p
            have hpack_t : ∑ k : Fin 333, q0Target.getD k.val 0 * ((2 : ℤ) ^ 58) ^ k.val = r.1 := by
              rw [hchk.1, kronPack_eq_fin_sum]
              refine Finset.sum_bij (fun k _ => ⟨k.val, hqt_len.symm ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin q0Target.length => x.val) h)
              · intro k _; exact ⟨⟨k.val, hqt_len ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro k _; rfl
            have hceq : ∀ k : Fin 333, out k = q0Target.getD k.val 0 :=
              fin_eq_of_kron_eq 58 out (fun k => q0Target.getD k.val 0)
                (fun k => by
                  have ht_mem : q0Target.getD k.val 0 ∈ q0Target := by
                    rw [getD_eq_getElem_self q0Target 0 k.val (hqt_len.symm ▸ k.isLt)]; exact List.getElem_mem _
                  have ht_le := abs_le_listAbsSum q0Target _ ht_mem
                  have ho_le := hout_b k
                  have htri := abs_sub (out k) (q0Target.getD k.val 0)
                  have hlt : ((r.2 + listAbsSum q0Target : ℕ) : ℤ) < (2 : ℤ) ^ 58 := by exact_mod_cast hchk.2
                  push_cast at hlt; linarith)
                (hout_p.trans hpack_t.symm)
            have hsec_get : ∀ k : Fin secLen, secMons.getD k.val zeroMon = (FT.toList secReps).getD k.val zeroMon := by
              intro k
              have hk1 : k.val < secMons.length := hsm_len.symm ▸ k.isLt
              have hk2 : k.val < (FT.toList secReps).length := by
                have := List.length_take_le secLen (FT.toList secReps)
                have hle : secMons.length ≤ (FT.toList secReps).length := by
                  simp only [secMons, List.length_take]; omega
                omega
              rw [getD_eq_getElem_self secMons zeroMon k.val hk1,
                  getD_eq_getElem_self (FT.toList secReps) zeroMon k.val hk2]
              simp [secMons]
            unfold evalOrbVec
            have hrew : ∑ k : Fin 333, (q0Target.getD k.val 0 : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
                ∑ k : Fin 333, (out k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
              apply Finset.sum_congr rfl; intro k _; rw [hceq k]
            rw [hrew, ← hout_ev ζ]
            simp_rw [hsec_get]
            simp only [Wall, Int.cast_add, add_mul, Finset.sum_add_distrib]
            rw [← he0 ζ, ← he1 ζ, ← he2 ζ, ← he3 ζ]; ring

/-- Pure 333-element integer list master equality checker. -/
def checkMasterVecEq (D M_lcm : ℕ)
    (lhs q0_51 q0_42 q0_33 d0 d1 d2 d3 d4 d5 d6 d7 d8 : List ℤ) : Bool :=
  (lhs.length == 333) &&
  (List.range 333).all (fun k =>
    let q0k := q0_51.getD k 0 + q0_42.getD k 0 + q0_33.getD k 0
    let dk := d0.getD k 0 + d1.getD k 0 + d2.getD k 0 + d3.getD k 0 + d4.getD k 0 +
              d5.getD k 0 + d6.getD k 0 + d7.getD k 0 + d8.getD k 0
    24 * (M_lcm : ℤ) * (D : ℤ) * lhs.getD k 0 == (M_lcm : ℤ) * q0k + 24 * dk)

theorem master_ineq_of_vec_eq (orbReps : FT Mon5 9) (D M_lcm : ℕ)
    (hD : 0 < D) (hM : 0 < M_lcm)
    (lhs q0_51 q0_42 q0_33 d0 d1 d2 d3 d4 d5 d6 d7 d8 : List ℤ)
    (hEq : checkMasterVecEq D M_lcm lhs q0_51 q0_42 q0_33 d0 d1 d2 d3 d4 d5 d6 d7 d8 = true)
    (hLHS : ∀ ζ : Fin 5 → ℂ, evalOrbVec orbReps lhs ζ = ((2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ : ℝ) : ℂ))
    (hRHS : ∀ ζ : Fin 5 → ℂ, 0 ≤ ((M_lcm : ℂ) * (evalOrbVec orbReps q0_51 ζ + evalOrbVec orbReps q0_42 ζ + evalOrbVec orbReps q0_33 ζ) +
        (24 : ℂ) * (evalOrbVec orbReps d0 ζ + evalOrbVec orbReps d1 ζ + evalOrbVec orbReps d2 ζ +
          evalOrbVec orbReps d3 ζ + evalOrbVec orbReps d4 ζ + evalOrbVec orbReps d5 ζ +
          evalOrbVec orbReps d6 ζ + evalOrbVec orbReps d7 ζ + evalOrbVec orbReps d8 ζ)).re) :
    ∀ ζ : Fin 5 → ℂ, WuniqZeta ζ ≤ 2400 * p11Zeta ζ * U6Zeta ζ := by
  intro ζ
  simp only [checkMasterVecEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hEq
  have hsum_eq :
      ((24 * (M_lcm : ℤ) * (D : ℤ) : ℤ) : ℂ) * evalOrbVec orbReps lhs ζ =
      (M_lcm : ℂ) * (evalOrbVec orbReps q0_51 ζ + evalOrbVec orbReps q0_42 ζ + evalOrbVec orbReps q0_33 ζ) +
      (24 : ℂ) * (evalOrbVec orbReps d0 ζ + evalOrbVec orbReps d1 ζ + evalOrbVec orbReps d2 ζ +
        evalOrbVec orbReps d3 ζ + evalOrbVec orbReps d4 ζ + evalOrbVec orbReps d5 ζ +
        evalOrbVec orbReps d6 ζ + evalOrbVec orbReps d7 ζ + evalOrbVec orbReps d8 ζ) := by
    unfold evalOrbVec
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hk := hEq.2 k.val k.isLt
    have hkC : ((24 * (M_lcm : ℤ) * (D : ℤ) * lhs.getD k.val 0 : ℤ) : ℂ) =
        (((M_lcm : ℤ) * (q0_51.getD k.val 0 + q0_42.getD k.val 0 + q0_33.getD k.val 0) +
          24 * (d0.getD k.val 0 + d1.getD k.val 0 + d2.getD k.val 0 + d3.getD k.val 0 +
                d4.getD k.val 0 + d5.getD k.val 0 + d6.getD k.val 0 + d7.getD k.val 0 + d8.getD k.val 0) : ℤ) : ℂ) := by
      exact_mod_cast hk
    push_cast at hkC ⊢
    linear_combination orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ * hkC
  rw [hLHS ζ] at hsum_eq
  have hre : 0 ≤ (((24 * (M_lcm : ℤ) * (D : ℤ) : ℤ) : ℂ) *
      ((2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ : ℝ) : ℂ)).re := by
    rw [hsum_eq]; exact hRHS ζ
  have hre' : 0 ≤ (24 * (M_lcm : ℝ) * (D : ℝ)) * (2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ) := by
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  have hpos : (0 : ℝ) < 24 * (M_lcm : ℝ) * (D : ℝ) := by positivity
  have hdiff : 0 ≤ 2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ :=
    nonneg_of_mul_nonneg_right hre' hpos
  exact sub_nonneg.mp hdiff

lemma checkBlockDD_Q0_meta {d S : ℕ} {Q0 L : List (List ℤ)} {rm : List ℕ}
    (h : checkBlockDD d S Q0 L rm = true) :
    Q0.length = d ∧ ∀ qr ∈ Q0, qr.length = d := by
  simp only [checkBlockDD, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.2⟩

lemma checkBlockDeltas_meta {d M : ℕ} {deltas : List DeltaEntry} {rm : List ℕ}
    (h : checkBlockDeltas d M deltas rm = true) :
    0 < M ∧ ∀ t ∈ deltas, t.1 ≤ t.2.1 ∧ t.2.1 < d := by
  simp only [checkBlockDeltas, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun t ht => (h.1.2 t ht).1⟩

lemma combine_12_blocks_nonneg (M : ℕ) (hM : 0 < M)
    {q0_51 q0_42 q0_33 : ℂ}
    {q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℂ}
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : ℂ}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : ℂ}
    {e1 e2 e5 e6 e7 e9 e10 e11 ePad : ℂ}
    (hq51 : q0_51 = (24 : ℂ) * (q0 + q1 + q2 + q3))
    (hq42 : q0_42 = (24 : ℂ) * (q4 + q5 + q6 + q7))
    (hq33 : q0_33 = (24 : ℂ) * (q8 + q9 + q10 + q11))
    (hd0 : d0 = 0) (hd3 : d3 = 0) (hd4 : d4 = 0) (hd8 : d8 = 0) (hePad : ePad = 0)
    (he1 : e1 = d1) (he2 : e2 = d2) (he5 : e5 = d5) (he6 : e6 = d6)
    (he7 : e7 = d7) (he9 : e9 = d9) (he10 : e10 = d10) (he11 : e11 = d11)
    (hs0 : (M : ℂ) * f0 = (M : ℂ) * q0 + d0) (hs1 : (M : ℂ) * f1 = (M : ℂ) * q1 + d1)
    (hs2 : (M : ℂ) * f2 = (M : ℂ) * q2 + d2) (hs3 : (M : ℂ) * f3 = (M : ℂ) * q3 + d3)
    (hs4 : (M : ℂ) * f4 = (M : ℂ) * q4 + d4) (hs5 : (M : ℂ) * f5 = (M : ℂ) * q5 + d5)
    (hs6 : (M : ℂ) * f6 = (M : ℂ) * q6 + d6) (hs7 : (M : ℂ) * f7 = (M : ℂ) * q7 + d7)
    (hs8 : (M : ℂ) * f8 = (M : ℂ) * q8 + d8) (hs9 : (M : ℂ) * f9 = (M : ℂ) * q9 + d9)
    (hs10 : (M : ℂ) * f10 = (M : ℂ) * q10 + d10) (hs11 : (M : ℂ) * f11 = (M : ℂ) * q11 + d11)
    (hp0 : 0 ≤ f0.re) (hp1 : 0 ≤ f1.re) (hp2 : 0 ≤ f2.re) (hp3 : 0 ≤ f3.re)
    (hp4 : 0 ≤ f4.re) (hp5 : 0 ≤ f5.re) (hp6 : 0 ≤ f6.re) (hp7 : 0 ≤ f7.re)
    (hp8 : 0 ≤ f8.re) (hp9 : 0 ≤ f9.re) (hp10 : 0 ≤ f10.re) (hp11 : 0 ≤ f11.re) :
    0 ≤ ((M : ℂ) * (q0_51 + q0_42 + q0_33) +
      (24 : ℂ) * (e1 + e2 + e5 + e6 + e7 + e9 + e10 + e11 + ePad)).re := by
  have hcomb :
      (M : ℂ) * (q0_51 + q0_42 + q0_33) + (24 : ℂ) * (e1 + e2 + e5 + e6 + e7 + e9 + e10 + e11 + ePad) =
      ((24 * (M : ℝ) : ℝ) : ℂ) * (f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9 + f10 + f11) := by
    rw [hq51, hq42, hq33, he1, he2, he5, he6, he7, he9, he10, he11, hePad]
    push_cast
    linear_combination - 24 * hs0 - 24 * hs1 - 24 * hs2 - 24 * hs3 - 24 * hs4 - 24 * hs5 -
      24 * hs6 - 24 * hs7 - 24 * hs8 - 24 * hs9 - 24 * hs10 - 24 * hs11 -
      24 * hd0 - 24 * hd3 - 24 * hd4 - 24 * hd8
  rw [hcomb, Complex.re_ofReal_mul]
  have hpos : (0 : ℝ) < 24 * (M : ℝ) := by positivity
  have hnn : 0 ≤ (f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9 + f10 + f11).re := by
    simp only [Complex.add_re]; linarith
  exact mul_nonneg hpos.le hnn

lemma blockDeltaInt_append (d1 d2 : List DeltaEntry) (v : List SPoly) (ζ : Fin 5 → ℂ) :
    blockDeltaInt (d1 ++ d2) v ζ = blockDeltaInt d1 v ζ + blockDeltaInt d2 v ζ := by
  simp [blockDeltaInt, List.map_append, List.sum_append]

def sumVecsAt (vs : List (List ℤ)) (k : ℕ) : ℤ :=
  (vs.map (fun v => v.getD k 0)).sum

lemma evalOrbVec_sum_list (orbReps : FT Mon5 9) (vs : List (List ℤ)) (ζ : Fin 5 → ℂ) :
    (vs.map (fun v => evalOrbVec orbReps v ζ)).sum =
      ∑ k : Fin 333, (sumVecsAt vs k.val : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
  induction vs with
  | nil => simp [sumVecsAt]
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, sumVecsAt, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rfl

def checkMasterVecEqList (D M_lcm : ℕ) (lhs : List ℤ) (q0s ds : List (List ℤ)) : Bool :=
  (lhs.length == 333) &&
  (List.range 333).all (fun k =>
    24 * (M_lcm : ℤ) * (D : ℤ) * lhs.getD k 0 == (M_lcm : ℤ) * sumVecsAt q0s k + 24 * sumVecsAt ds k)

theorem master_ineq_of_vec_eq_list (orbReps : FT Mon5 9) (D M_lcm : ℕ)
    (hD : 0 < D) (hM : 0 < M_lcm)
    (lhs : List ℤ) (q0s ds : List (List ℤ))
    (hEq : checkMasterVecEqList D M_lcm lhs q0s ds = true)
    (hLHS : ∀ ζ : Fin 5 → ℂ, evalOrbVec orbReps lhs ζ = ((2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ : ℝ) : ℂ))
    (hRHS : ∀ ζ : Fin 5 → ℂ, 0 ≤ ((M_lcm : ℂ) * (q0s.map (fun v => evalOrbVec orbReps v ζ)).sum +
        (24 : ℂ) * (ds.map (fun v => evalOrbVec orbReps v ζ)).sum).re) :
    ∀ ζ : Fin 5 → ℂ, WuniqZeta ζ ≤ 2400 * p11Zeta ζ * U6Zeta ζ := by
  intro ζ
  simp only [checkMasterVecEqList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hEq
  have hsum_eq :
      ((24 * (M_lcm : ℤ) * (D : ℤ) : ℤ) : ℂ) * evalOrbVec orbReps lhs ζ =
      (M_lcm : ℂ) * (q0s.map (fun v => evalOrbVec orbReps v ζ)).sum +
      (24 : ℂ) * (ds.map (fun v => evalOrbVec orbReps v ζ)).sum := by
    rw [evalOrbVec_sum_list orbReps q0s ζ, evalOrbVec_sum_list orbReps ds ζ]
    unfold evalOrbVec
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hk := hEq.2 k.val k.isLt
    have hkC : ((24 * (M_lcm : ℤ) * (D : ℤ) * lhs.getD k.val 0 : ℤ) : ℂ) =
        (((M_lcm : ℤ) * sumVecsAt q0s k.val + 24 * sumVecsAt ds k.val : ℤ) : ℂ) := by
      exact_mod_cast hk
    push_cast at hkC ⊢
    linear_combination orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ * hkC
  rw [hLHS ζ] at hsum_eq
  have hre : 0 ≤ (((24 * (M_lcm : ℤ) * (D : ℤ) : ℤ) : ℂ) *
      ((2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ : ℝ) : ℂ)).re := by
    rw [hsum_eq]; exact hRHS ζ
  have hre' : 0 ≤ (24 * (M_lcm : ℝ) * (D : ℝ)) * (2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ) := by
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  have hpos : (0 : ℝ) < 24 * (M_lcm : ℝ) * (D : ℝ) := by positivity
  have hdiff : 0 ≤ 2400 * p11Zeta ζ * U6Zeta ζ - WuniqZeta ζ :=
    nonneg_of_mul_nonneg_right hre' hpos
  exact sub_nonneg.mp hdiff

lemma combine_4_blocks_nonneg (M : ℕ) (hM : 0 < M)
    {q0_sec q0 q1 q2 q3 d0 d1 d2 d3 f0 f1 f2 f3 : ℂ}
    (hq : q0_sec = (24 : ℂ) * (q0 + q1 + q2 + q3))
    (hs0 : (M : ℂ) * f0 = (M : ℂ) * q0 + d0)
    (hs1 : (M : ℂ) * f1 = (M : ℂ) * q1 + d1)
    (hs2 : (M : ℂ) * f2 = (M : ℂ) * q2 + d2)
    (hs3 : (M : ℂ) * f3 = (M : ℂ) * q3 + d3)
    (hp0 : 0 ≤ f0.re) (hp1 : 0 ≤ f1.re) (hp2 : 0 ≤ f2.re) (hp3 : 0 ≤ f3.re) :
    0 ≤ ((M : ℂ) * q0_sec + (24 : ℂ) * (d0 + d1 + d2 + d3)).re := by
  have hcomb : (M : ℂ) * q0_sec + (24 : ℂ) * (d0 + d1 + d2 + d3) =
      ((24 * (M : ℝ) : ℝ) : ℂ) * (f0 + f1 + f2 + f3) := by
    rw [hq]; push_cast
    linear_combination - 24 * hs0 - 24 * hs1 - 24 * hs2 - 24 * hs3
  rw [hcomb, Complex.re_ofReal_mul]
  have hpos : (0 : ℝ) < 24 * (M : ℝ) := by positivity
  have hnn : 0 ≤ (f0 + f1 + f2 + f3).re := by simp only [Complex.add_re]; linarith
  exact mul_nonneg hpos.le hnn

lemma combine_2_blocks_nonneg (M : ℕ) (hM : 0 < M)
    {q0_sec q0 q1 d0 d1 f0 f1 : ℂ}
    (hq : q0_sec = (24 : ℂ) * (q0 + q1 + 0 + 0))
    (hs0 : (M : ℂ) * f0 = (M : ℂ) * q0 + d0)
    (hs1 : (M : ℂ) * f1 = (M : ℂ) * q1 + d1)
    (hp0 : 0 ≤ f0.re) (hp1 : 0 ≤ f1.re) :
    0 ≤ ((M : ℂ) * q0_sec + (24 : ℂ) * (d0 + d1)).re := by
  have hcomb : (M : ℂ) * q0_sec + (24 : ℂ) * (d0 + d1) =
      ((24 * (M : ℝ) : ℝ) : ℂ) * (f0 + f1) := by
    rw [hq]; push_cast
    linear_combination - 24 * hs0 - 24 * hs1
  rw [hcomb, Complex.re_ofReal_mul]
  have hpos : (0 : ℝ) < 24 * (M : ℝ) := by positivity
  have hnn : 0 ≤ (f0 + f1).re := by simp only [Complex.add_re]; linarith
  exact mul_nonneg hpos.le hnn

lemma combine_1_block_nonneg (M : ℕ) (hM : 0 < M)
    {q0_sec q0 d0 f0 : ℂ}
    (hq : q0_sec = (24 : ℂ) * (q0 + 0 + 0 + 0))
    (hs0 : (M : ℂ) * f0 = (M : ℂ) * q0 + d0)
    (hp0 : 0 ≤ f0.re) :
    0 ≤ ((M : ℂ) * q0_sec + (24 : ℂ) * d0).re := by
  have hcomb : (M : ℂ) * q0_sec + (24 : ℂ) * d0 =
      ((24 * (M : ℝ) : ℝ) : ℂ) * f0 := by
    rw [hq]; push_cast
    linear_combination - 24 * hs0
  rw [hcomb, Complex.re_ofReal_mul]
  have hpos : (0 : ℝ) < 24 * (M : ℝ) := by positivity
  exact mul_nonneg hpos.le hp0


set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def FT.zeroMonTree : (n : ℕ) → FT Mon5 n
  | 0 => .leaf zeroMon
  | n + 1 => let t := FT.zeroMonTree n; .node t t

lemma blockQ0_zero (v : List SPoly) (ζ : Fin 5 → ℂ) : blockQ0 0 [] v ζ = 0 := by simp [blockQ0]

def bp9_0 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_1 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_2 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_3 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_4 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_5 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_6 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_7 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_8 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_9 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_10 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_11 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_12 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_13 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_14 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_15 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_16 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_17 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_18 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_19 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_20 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_21 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_22 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_23 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_24 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_25 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_26 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_27 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_28 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_29 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_30 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_31 : BitPath 9 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_32 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_33 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_34 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_35 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_36 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_37 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_38 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_39 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_40 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_41 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_42 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_43 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_44 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_45 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_46 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_47 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_48 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_49 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_50 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_51 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_52 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_53 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_54 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_55 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_56 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_57 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_58 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_59 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_60 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_61 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_62 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_63 : BitPath 9 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_64 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_65 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_66 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_67 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_68 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_69 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_70 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_71 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_72 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_73 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_74 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_75 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_76 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_77 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_78 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_79 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_80 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_81 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_82 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_83 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_84 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_85 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_86 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_87 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_88 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_89 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_90 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_91 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_92 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_93 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_94 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_95 : BitPath 9 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_96 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_97 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_98 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_99 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_100 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_101 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_102 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_103 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_104 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_105 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_106 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_107 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_108 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_109 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_110 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_111 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_112 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_113 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_114 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_115 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_116 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_117 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_118 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_119 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_120 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_121 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_122 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_123 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_124 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_125 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_126 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_127 : BitPath 9 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_128 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_129 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_130 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_131 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_132 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_133 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_134 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_135 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_136 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_137 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_138 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_139 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_140 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_141 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_142 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_143 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_144 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_145 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_146 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_147 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_148 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_149 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_150 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_151 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_152 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_153 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_154 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_155 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_156 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_157 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_158 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_159 : BitPath 9 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_160 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_161 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_162 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_163 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_164 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_165 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_166 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_167 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_168 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_169 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_170 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_171 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_172 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_173 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_174 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_175 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_176 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_177 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_178 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_179 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_180 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_181 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_182 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_183 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_184 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_185 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_186 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_187 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_188 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_189 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_190 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_191 : BitPath 9 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_192 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_193 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_194 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_195 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_196 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_197 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_198 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_199 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_200 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_201 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_202 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_203 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_204 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_205 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_206 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_207 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_208 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_209 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_210 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_211 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_212 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_213 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_214 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_215 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_216 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_217 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_218 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_219 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_220 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_221 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_222 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_223 : BitPath 9 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_224 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_225 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_226 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_227 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_228 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_229 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_230 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_231 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_232 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_233 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_234 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_235 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_236 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_237 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_238 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_239 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_240 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_241 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_242 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_243 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_244 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_245 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_246 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_247 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_248 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_249 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_250 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_251 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_252 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_253 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_254 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_255 : BitPath 9 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_256 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_257 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_258 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_259 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_260 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_261 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_262 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_263 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_264 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_265 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_266 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_267 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_268 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_269 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_270 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_271 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_272 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_273 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_274 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_275 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_276 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_277 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_278 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_279 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_280 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_281 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_282 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_283 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_284 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_285 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_286 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_287 : BitPath 9 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_288 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_289 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_290 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_291 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_292 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_293 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_294 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_295 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_296 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_297 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_298 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_299 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_300 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_301 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_302 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_303 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_304 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_305 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_306 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_307 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_308 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_309 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_310 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_311 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_312 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_313 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_314 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_315 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_316 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))
def bp9_317 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))
def bp9_318 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))
def bp9_319 : BitPath 9 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))
def bp9_320 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))
def bp9_321 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))
def bp9_322 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))
def bp9_323 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))
def bp9_324 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))
def bp9_325 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))
def bp9_326 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))
def bp9_327 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))
def bp9_328 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))
def bp9_329 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))
def bp9_330 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))
def bp9_331 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))
def bp9_332 : BitPath 9 := (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))

def bp11_0 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_2 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_3 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_4 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_5 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_6 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_7 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_8 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_9 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_10 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_11 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_12 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_13 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_14 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_15 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_16 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_17 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_18 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_19 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_20 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_21 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_22 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_23 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_24 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_25 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_26 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_27 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_28 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_29 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_30 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_31 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_32 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_33 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_34 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_35 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_36 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_37 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_38 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_39 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_40 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_41 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_42 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_43 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_44 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_45 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_46 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_47 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_48 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_49 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_50 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_51 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_52 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_53 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_54 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_55 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_56 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_57 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_58 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_59 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_60 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_61 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_62 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_63 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_64 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_65 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_66 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_67 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_68 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_69 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_70 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_71 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_72 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_73 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_74 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_75 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_76 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_77 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_78 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_79 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_80 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_81 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_82 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_83 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_84 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_85 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_86 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_87 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_88 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_89 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_90 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_91 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_92 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_93 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_94 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_95 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_96 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_97 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_98 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_99 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_100 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_101 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_102 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_103 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_104 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_105 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_106 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_107 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_108 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_109 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_110 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_111 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_112 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_113 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_114 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_115 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_116 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_117 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_118 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_119 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_120 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_121 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_122 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_123 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_124 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_125 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_126 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_127 : BitPath 11 := (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_128 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_129 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_130 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_131 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_132 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_133 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_134 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_135 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_136 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_137 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_138 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_139 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_140 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_141 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_142 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_143 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_144 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_145 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_146 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_147 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_148 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_149 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_150 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_151 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_152 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_153 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_154 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_155 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_156 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_157 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_158 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_159 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_160 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_161 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_162 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_163 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_164 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_165 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_166 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_167 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_168 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_169 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_170 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_171 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_172 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_173 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_174 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_175 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_176 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_177 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_178 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_179 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_180 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_181 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_182 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_183 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_184 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_185 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_186 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_187 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_188 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_189 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_190 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_191 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_192 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_193 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_194 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_195 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_196 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_197 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_198 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_199 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_200 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_201 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_202 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_203 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_204 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_205 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_206 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_207 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_208 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_209 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_210 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_211 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_212 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_213 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_214 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_215 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_216 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_217 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_218 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_219 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_220 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_221 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_222 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_223 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_224 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_225 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_226 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_227 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_228 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_229 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_230 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_231 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_232 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_233 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_234 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_235 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_236 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_237 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_238 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_239 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_240 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_241 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_242 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_243 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_244 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_245 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_246 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_247 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_248 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_249 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_250 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_251 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_252 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_253 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_254 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_255 : BitPath 11 := (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_256 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_257 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_258 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_259 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_260 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_261 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_262 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_263 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_264 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_265 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_266 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_267 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_268 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_269 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_270 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_271 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_272 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_273 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_274 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_275 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_276 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_277 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_278 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_279 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_280 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_281 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_282 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_283 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_284 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_285 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_286 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_287 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_288 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_289 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_290 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_291 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_292 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_293 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_294 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_295 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_296 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_297 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_298 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_299 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_300 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_301 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_302 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_303 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_304 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_305 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_306 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_307 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_308 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_309 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_310 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_311 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_312 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_313 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_314 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_315 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_316 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_317 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_318 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_319 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_320 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_321 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_322 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_323 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_324 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_325 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_326 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_327 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_328 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_329 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_330 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_331 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_332 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_333 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_334 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_335 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_336 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_337 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_338 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_339 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_340 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_341 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_342 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_343 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_344 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_345 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_346 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_347 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_348 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_349 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_350 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_351 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_352 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_353 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_354 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_355 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_356 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_357 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_358 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_359 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_360 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_361 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_362 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_363 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_364 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_365 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_366 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_367 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_368 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_369 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_370 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_371 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_372 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_373 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_374 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_375 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_376 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_377 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_378 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_379 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_380 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_381 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_382 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_383 : BitPath 11 := (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_384 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_385 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_386 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_387 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_388 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_389 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_390 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_391 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_392 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_393 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_394 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_395 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_396 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_397 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_398 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_399 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_400 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_401 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_402 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_403 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_404 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_405 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_406 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_407 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_408 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_409 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_410 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_411 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_412 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_413 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_414 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_415 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_416 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_417 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_418 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_419 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_420 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_421 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_422 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_423 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_424 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_425 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_426 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_427 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_428 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_429 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_430 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_431 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_432 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_433 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_434 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_435 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_436 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_437 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_438 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_439 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_440 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_441 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_442 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_443 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_444 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_445 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_446 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_447 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_448 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_449 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_450 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_451 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_452 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_453 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_454 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_455 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_456 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_457 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_458 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_459 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_460 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_461 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_462 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_463 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_464 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_465 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_466 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_467 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_468 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_469 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_470 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_471 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_472 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_473 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_474 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_475 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_476 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_477 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_478 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_479 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_480 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_481 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_482 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_483 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_484 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_485 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_486 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_487 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_488 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_489 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_490 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_491 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_492 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_493 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_494 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_495 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_496 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_497 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_498 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_499 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_500 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_501 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_502 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_503 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_504 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_505 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_506 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_507 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_508 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_509 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_510 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_511 : BitPath 11 := (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_512 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_513 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_514 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_515 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_516 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_517 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_518 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_519 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_520 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_521 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_522 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_523 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_524 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_525 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_526 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_527 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_528 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_529 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_530 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_531 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_532 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_533 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_534 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_535 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_536 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_537 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_538 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_539 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_540 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_541 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_542 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_543 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_544 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_545 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_546 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_547 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_548 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_549 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_550 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_551 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_552 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_553 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_554 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_555 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_556 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_557 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_558 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_559 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_560 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_561 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_562 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_563 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_564 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_565 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_566 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_567 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_568 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_569 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_570 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_571 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_572 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_573 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_574 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_575 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_576 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_577 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_578 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_579 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_580 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_581 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_582 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_583 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_584 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_585 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_586 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_587 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_588 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_589 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_590 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_591 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_592 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_593 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_594 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_595 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_596 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_597 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_598 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_599 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_600 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_601 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_602 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_603 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_604 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_605 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_606 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_607 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_608 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_609 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_610 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_611 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_612 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_613 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_614 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_615 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_616 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_617 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_618 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_619 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_620 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_621 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_622 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_623 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_624 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_625 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_626 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_627 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_628 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_629 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_630 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_631 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_632 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_633 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_634 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_635 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_636 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_637 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_638 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_639 : BitPath 11 := (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_640 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_641 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_642 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_643 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_644 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_645 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_646 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_647 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_648 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_649 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_650 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_651 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_652 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_653 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_654 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_655 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_656 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_657 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_658 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_659 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_660 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_661 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_662 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_663 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_664 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_665 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_666 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_667 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_668 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_669 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_670 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_671 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_672 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_673 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_674 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_675 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_676 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_677 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_678 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_679 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_680 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_681 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_682 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_683 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_684 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_685 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_686 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_687 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_688 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_689 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_690 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_691 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_692 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_693 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_694 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_695 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_696 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_697 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_698 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_699 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_700 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_701 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_702 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_703 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_704 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_705 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_706 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_707 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_708 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_709 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_710 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_711 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_712 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_713 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_714 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_715 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_716 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_717 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_718 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_719 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_720 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_721 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_722 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_723 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_724 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_725 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_726 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_727 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_728 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_729 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_730 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_731 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_732 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_733 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_734 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_735 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_736 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_737 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_738 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_739 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_740 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_741 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_742 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_743 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_744 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_745 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_746 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_747 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_748 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_749 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_750 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_751 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_752 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_753 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_754 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_755 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_756 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_757 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_758 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_759 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_760 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_761 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_762 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_763 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_764 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_765 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_766 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_767 : BitPath 11 := (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_768 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_769 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_770 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_771 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_772 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_773 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_774 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_775 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_776 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_777 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_778 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_779 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_780 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_781 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_782 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_783 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_784 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_785 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_786 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_787 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_788 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_789 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_790 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_791 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_792 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_793 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_794 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_795 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_796 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_797 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_798 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_799 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_800 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_801 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_802 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_803 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_804 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_805 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_806 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_807 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_808 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_809 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_810 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_811 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_812 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_813 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_814 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_815 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_816 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_817 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_818 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_819 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_820 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_821 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_822 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_823 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_824 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_825 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_826 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_827 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_828 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_829 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_830 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_831 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_832 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_833 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_834 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_835 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_836 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_837 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_838 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_839 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_840 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_841 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_842 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_843 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_844 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_845 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_846 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_847 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_848 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_849 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_850 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_851 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_852 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_853 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_854 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_855 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_856 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_857 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_858 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_859 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_860 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_861 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_862 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_863 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_864 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_865 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_866 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_867 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_868 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_869 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_870 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_871 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_872 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_873 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_874 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_875 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_876 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_877 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_878 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_879 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_880 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_881 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_882 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_883 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_884 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_885 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_886 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_887 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_888 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_889 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_890 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_891 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_892 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_893 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_894 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_895 : BitPath 11 := (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_896 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_897 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_898 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_899 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_900 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_901 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_902 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_903 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_904 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_905 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_906 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_907 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_908 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_909 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_910 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_911 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_912 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_913 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_914 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_915 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_916 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_917 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_918 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_919 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_920 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_921 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_922 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_923 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_924 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_925 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_926 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_927 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_928 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_929 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_930 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_931 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_932 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_933 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_934 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_935 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_936 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_937 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_938 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_939 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_940 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_941 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_942 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_943 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_944 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_945 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_946 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_947 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_948 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_949 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_950 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_951 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_952 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_953 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_954 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_955 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_956 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_957 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_958 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_959 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_960 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_961 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_962 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_963 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_964 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_965 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_966 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_967 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_968 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_969 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_970 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_971 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_972 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_973 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_974 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_975 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_976 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_977 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_978 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_979 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_980 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_981 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_982 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_983 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_984 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_985 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_986 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_987 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_988 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_989 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_990 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_991 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_992 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_993 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_994 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_995 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_996 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_997 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_998 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_999 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1000 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1001 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1002 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1003 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1004 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1005 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1006 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1007 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1008 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1009 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1010 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1011 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1012 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1013 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1014 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1015 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1016 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1017 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1018 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1019 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1020 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1021 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1022 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1023 : BitPath 11 := (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1024 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1025 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1026 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1027 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1028 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1029 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1030 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1031 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1032 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1033 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1034 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1035 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1036 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1037 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1038 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1039 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1040 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1041 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1042 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1043 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1044 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1045 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1046 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1047 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1048 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1049 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1050 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1051 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1052 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1053 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1054 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1055 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1056 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1057 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1058 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1059 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1060 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1061 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1062 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1063 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1064 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1065 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1066 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1067 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1068 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1069 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1070 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1071 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1072 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1073 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1074 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1075 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1076 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1077 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1078 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1079 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1080 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1081 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1082 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1083 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1084 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1085 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1086 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1087 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1088 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1089 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1090 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1091 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1092 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1093 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1094 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1095 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1096 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1097 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1098 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1099 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1100 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1101 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1102 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1103 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1104 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1105 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1106 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1107 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1108 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1109 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1110 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1111 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1112 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1113 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1114 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1115 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1116 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1117 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1118 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1119 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1120 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1121 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1122 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1123 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1124 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1125 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1126 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1127 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1128 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1129 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1130 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1131 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1132 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1133 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1134 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1135 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1136 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1137 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1138 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1139 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1140 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1141 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1142 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1143 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1144 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1145 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1146 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1147 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1148 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1149 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1150 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1151 : BitPath 11 := (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1152 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1153 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1154 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1155 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1156 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1157 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1158 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1159 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1160 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1161 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1162 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1163 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1164 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1165 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1166 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1167 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1168 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1169 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1170 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1171 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1172 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1173 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1174 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1175 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1176 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1177 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1178 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1179 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1180 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1181 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1182 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1183 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1184 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1185 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1186 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1187 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1188 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1189 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1190 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1191 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1192 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1193 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1194 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1195 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1196 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1197 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1198 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1199 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1200 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1201 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1202 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1203 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1204 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1205 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1206 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1207 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1208 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1209 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1210 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1211 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1212 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1213 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1214 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1215 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons false (.cons true (.cons true (.cons true (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1216 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))))))))
def bp11_1217 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons false (.cons true .nil)))))))))))
def bp11_1218 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons false .nil)))))))))))
def bp11_1219 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons false (.cons true (.cons true .nil)))))))))))
def bp11_1220 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))))))))
def bp11_1221 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons false (.cons true .nil)))))))))))
def bp11_1222 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons false .nil)))))))))))
def bp11_1223 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons false (.cons true (.cons true (.cons true .nil)))))))))))
def bp11_1224 : BitPath 11 := (.cons true (.cons false (.cons false (.cons true (.cons true (.cons false (.cons false (.cons true (.cons false (.cons false (.cons false .nil)))))))))))

def certD : ℕ := 100000000
def certMlcm : ℕ := 27828817556726419697545405785354138633689384148901997143986820847361582051149264445748234130791789686753166737098787974036630322490602886487424866127066731280536346556212849633746688000
lemma certD_pos : 0 < certD := by decide +kernel
lemma certMlcm_pos : 0 < certMlcm := by decide +kernel

def orbReps9_q0 : FT Mon5 7 := (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,6,6⟩) (.leaf ⟨0,0,0,0,0,0,0,1,6,5⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,2,6,4⟩) (.leaf ⟨0,0,0,0,0,0,0,3,6,3⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,4,6,2⟩) (.leaf ⟨0,0,0,0,0,0,0,5,6,1⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,6,6,0⟩) (.leaf ⟨0,0,0,0,0,0,1,1,5,5⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,1,2,5,4⟩) (.leaf ⟨0,0,0,0,0,0,1,3,5,3⟩)) (.node (.leaf ⟨0,0,0,0,0,0,1,4,5,2⟩) (.leaf ⟨0,0,0,0,0,0,1,5,5,1⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,2,2,4,4⟩) (.leaf ⟨0,0,0,0,0,0,2,3,4,3⟩)) (.node (.leaf ⟨0,0,0,0,0,0,2,4,4,2⟩) (.leaf ⟨0,0,0,0,0,0,3,3,3,3⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,1,0,1,6,4⟩) (.leaf ⟨0,0,0,0,0,1,0,2,6,3⟩)) (.node (.leaf ⟨0,0,0,0,0,1,0,3,6,2⟩) (.leaf ⟨0,0,0,0,0,1,0,4,6,1⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,1,0,5,6,0⟩) (.leaf ⟨0,0,0,0,0,1,1,0,5,5⟩)) (.node (.leaf ⟨0,0,0,0,0,1,1,1,5,4⟩) (.leaf ⟨0,0,0,0,0,1,1,2,5,3⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,1,1,3,5,2⟩) (.leaf ⟨0,0,0,0,0,1,1,4,5,1⟩)) (.node (.leaf ⟨0,0,0,0,0,1,1,5,5,0⟩) (.leaf ⟨0,0,0,0,0,1,2,0,4,5⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,1,2,1,4,4⟩) (.leaf ⟨0,0,0,0,0,1,2,2,4,3⟩)) (.node (.leaf ⟨0,0,0,0,0,1,2,3,4,2⟩) (.leaf ⟨0,0,0,0,0,1,2,4,4,1⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,1,2,5,4,0⟩) (.leaf ⟨0,0,0,0,0,1,3,0,3,5⟩)) (.node (.leaf ⟨0,0,0,0,0,1,3,1,3,4⟩) (.leaf ⟨0,0,0,0,0,1,3,2,3,3⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,2,0,2,6,2⟩) (.leaf ⟨0,0,0,0,0,2,0,3,6,1⟩)) (.node (.leaf ⟨0,0,0,0,0,2,0,4,6,0⟩) (.leaf ⟨0,0,0,0,0,2,1,1,5,3⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,2,1,2,5,2⟩) (.leaf ⟨0,0,0,0,0,2,1,3,5,1⟩)) (.node (.leaf ⟨0,0,0,0,0,2,1,4,5,0⟩) (.leaf ⟨0,0,0,0,0,2,2,0,4,4⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,2,2,1,4,3⟩) (.leaf ⟨0,0,0,0,0,2,2,2,4,2⟩)) (.node (.leaf ⟨0,0,0,0,0,2,2,3,4,1⟩) (.leaf ⟨0,0,0,0,0,2,2,4,4,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,2,3,0,3,4⟩) (.leaf ⟨0,0,0,0,0,2,3,1,3,3⟩)) (.node (.leaf ⟨0,0,0,0,0,2,3,2,3,2⟩) (.leaf ⟨0,0,0,0,0,3,0,3,6,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,3,1,1,5,2⟩) (.leaf ⟨0,0,0,0,0,3,1,2,5,1⟩)) (.node (.leaf ⟨0,0,0,0,0,3,1,3,5,0⟩) (.leaf ⟨0,0,0,0,0,3,2,1,4,2⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,3,2,2,4,1⟩) (.leaf ⟨0,0,0,0,0,3,2,3,4,0⟩)) (.node (.leaf ⟨0,0,0,0,0,3,3,0,3,3⟩) (.leaf ⟨0,0,0,0,0,3,3,1,3,2⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,4,1,1,5,1⟩) (.leaf ⟨0,0,0,0,0,4,1,2,5,0⟩)) (.node (.leaf ⟨0,0,0,0,0,4,2,1,4,1⟩) (.leaf ⟨0,0,0,0,0,4,2,2,4,0⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,4,3,1,3,1⟩) (.leaf ⟨0,0,0,0,0,5,1,1,5,0⟩)) (.node (.leaf ⟨0,0,0,0,1,1,1,1,4,4⟩) (.leaf ⟨0,0,0,0,1,1,1,2,4,3⟩))) (.node (.node (.leaf ⟨0,0,0,0,1,1,1,3,4,2⟩) (.leaf ⟨0,0,0,0,1,1,1,4,4,1⟩)) (.node (.leaf ⟨0,0,0,0,1,1,2,2,3,3⟩) (.leaf ⟨0,0,0,0,1,1,2,3,3,2⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,1,2,1,2,4,2⟩) (.leaf ⟨0,0,0,0,1,2,1,3,4,1⟩)) (.node (.leaf ⟨0,0,0,0,1,2,2,1,3,3⟩) (.leaf ⟨0,0,0,0,1,2,2,2,3,2⟩))) (.node (.node (.leaf ⟨0,0,0,0,1,2,2,3,3,1⟩) (.leaf ⟨0,0,0,0,1,3,2,2,3,1⟩)) (.node (.leaf ⟨0,0,0,0,2,2,2,2,2,2⟩) (.leaf ⟨0,0,0,1,0,1,0,1,6,3⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,1,0,1,0,2,6,2⟩) (.leaf ⟨0,0,0,1,0,1,0,3,6,1⟩)) (.node (.leaf ⟨0,0,0,1,0,1,0,4,6,0⟩) (.leaf ⟨0,0,0,1,0,1,1,0,5,4⟩))) (.node (.node (.leaf ⟨0,0,0,1,0,1,1,1,5,3⟩) (.leaf ⟨0,0,0,1,0,1,1,2,5,2⟩)) (.node (.leaf ⟨0,0,0,1,0,1,1,3,5,1⟩) (.leaf ⟨0,0,0,1,0,1,1,4,5,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,1,0,1,2,0,4,4⟩) (.leaf ⟨0,0,0,1,0,1,2,1,4,3⟩)) (.node (.leaf ⟨0,0,0,1,0,1,2,2,4,2⟩) (.leaf ⟨0,0,0,1,0,1,2,3,4,1⟩))) (.node (.node (.leaf ⟨0,0,0,1,0,1,2,4,4,0⟩) (.leaf ⟨0,0,0,1,0,1,3,0,3,4⟩)) (.node (.leaf ⟨0,0,0,1,0,1,3,1,3,3⟩) (.leaf ⟨0,0,0,1,0,1,3,2,3,2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,1,0,2,0,2,6,1⟩) (.leaf ⟨0,0,0,1,0,2,0,3,6,0⟩)) (.node (.leaf ⟨0,0,0,1,0,2,1,0,5,3⟩) (.leaf ⟨0,0,0,1,0,2,1,1,5,2⟩))) (.node (.node (.leaf ⟨0,0,0,1,0,2,1,2,5,1⟩) (.leaf ⟨0,0,0,1,0,2,1,3,5,0⟩)) (.node (.leaf ⟨0,0,0,1,0,2,2,0,4,3⟩) (.leaf ⟨0,0,0,1,0,2,2,1,4,2⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,1,0,2,2,2,4,1⟩) (.leaf ⟨0,0,0,1,0,2,2,3,4,0⟩)) (.node (.leaf ⟨0,0,0,1,0,2,3,0,3,3⟩) (.leaf ⟨0,0,0,1,0,2,3,1,3,2⟩))) (.node (.node (.leaf ⟨0,0,0,1,0,3,1,0,5,2⟩) (.leaf ⟨0,0,0,1,0,3,1,1,5,1⟩)) (.node (.leaf ⟨0,0,0,1,0,3,1,2,5,0⟩) (.leaf ⟨0,0,0,1,0,3,2,0,4,2⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,1,0,3,2,1,4,1⟩) (.leaf ⟨0,0,0,1,0,3,2,2,4,0⟩)) (.node (.leaf ⟨0,0,0,1,0,3,3,0,3,2⟩) (.leaf ⟨0,0,0,1,0,3,3,1,3,1⟩))) (.node (.node (.leaf ⟨0,0,0,1,0,4,1,0,5,1⟩) (.leaf ⟨0,0,0,1,0,4,1,1,5,0⟩)) (.node (.leaf ⟨0,0,0,1,0,4,2,0,4,1⟩) (.leaf ⟨0,0,0,1,0,4,2,1,4,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,1,0,4,3,0,3,1⟩) (.leaf ⟨0,0,0,1,0,5,1,0,5,0⟩)) (.node (.leaf ⟨0,0,0,1,0,5,2,0,4,0⟩) (.leaf ⟨0,0,0,1,0,5,3,0,3,0⟩))) (.node (.node (.leaf ⟨0,0,0,1,1,0,1,1,4,4⟩) (.leaf ⟨0,0,0,1,1,0,1,2,4,3⟩)) (.node (.leaf ⟨0,0,0,1,1,0,1,3,4,2⟩) (.leaf ⟨0,0,0,1,1,0,1,4,4,1⟩))))))))
def orbReps9_q1 : FT Mon5 7 := (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,1,1,0,2,2,3,3⟩) (.leaf ⟨0,0,0,1,1,0,2,3,3,2⟩)) (.node (.leaf ⟨0,0,0,1,1,1,1,1,4,3⟩) (.leaf ⟨0,0,0,1,1,1,1,2,4,2⟩))) (.node (.node (.leaf ⟨0,0,0,1,1,1,1,3,4,1⟩) (.leaf ⟨0,0,0,1,1,1,1,4,4,0⟩)) (.node (.leaf ⟨0,0,0,1,1,1,2,0,3,4⟩) (.leaf ⟨0,0,0,1,1,1,2,1,3,3⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,1,1,1,2,2,3,2⟩) (.leaf ⟨0,0,0,1,1,1,2,3,3,1⟩)) (.node (.leaf ⟨0,0,0,1,1,1,2,4,3,0⟩) (.leaf ⟨0,0,0,1,1,2,1,2,4,1⟩))) (.node (.node (.leaf ⟨0,0,0,1,1,2,1,3,4,0⟩) (.leaf ⟨0,0,0,1,1,2,2,0,3,3⟩)) (.node (.leaf ⟨0,0,0,1,1,2,2,1,3,2⟩) (.leaf ⟨0,0,0,1,1,2,2,2,3,1⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,1,1,2,2,3,3,0⟩) (.leaf ⟨0,0,0,1,1,3,2,0,3,2⟩)) (.node (.leaf ⟨0,0,0,1,1,3,2,1,3,1⟩) (.leaf ⟨0,0,0,1,1,3,2,2,3,0⟩))) (.node (.node (.leaf ⟨0,0,0,1,1,4,2,0,3,1⟩) (.leaf ⟨0,0,0,1,1,4,2,1,3,0⟩)) (.node (.leaf ⟨0,0,0,1,1,5,2,0,3,0⟩) (.leaf ⟨0,0,0,1,2,0,2,0,2,5⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,1,2,0,2,1,2,4⟩) (.leaf ⟨0,0,0,1,2,0,2,2,2,3⟩)) (.node (.leaf ⟨0,0,0,1,2,1,2,1,2,3⟩) (.leaf ⟨0,0,0,1,2,1,2,2,2,2⟩))) (.node (.node (.leaf ⟨0,0,0,2,0,2,0,2,6,0⟩) (.leaf ⟨0,0,0,2,0,2,1,1,5,1⟩)) (.node (.leaf ⟨0,0,0,2,0,2,1,2,5,0⟩) (.leaf ⟨0,0,0,2,0,2,2,0,4,2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,2,0,2,2,1,4,1⟩) (.leaf ⟨0,0,0,2,0,2,2,2,4,0⟩)) (.node (.leaf ⟨0,0,0,2,0,2,3,0,3,2⟩) (.leaf ⟨0,0,0,2,0,2,3,1,3,1⟩))) (.node (.node (.leaf ⟨0,0,0,2,0,3,1,1,5,0⟩) (.leaf ⟨0,0,0,2,0,3,2,0,4,1⟩)) (.node (.leaf ⟨0,0,0,2,0,3,2,1,4,0⟩) (.leaf ⟨0,0,0,2,0,3,3,0,3,1⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,2,0,4,2,0,4,0⟩) (.leaf ⟨0,0,0,2,0,4,3,0,3,0⟩)) (.node (.leaf ⟨0,0,0,2,1,1,1,1,4,2⟩) (.leaf ⟨0,0,0,2,1,1,1,2,4,1⟩))) (.node (.node (.leaf ⟨0,0,0,2,1,1,1,3,4,0⟩) (.leaf ⟨0,0,0,2,1,1,2,0,3,3⟩)) (.node (.leaf ⟨0,0,0,2,1,1,2,1,3,2⟩) (.leaf ⟨0,0,0,2,1,1,2,2,3,1⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,2,1,1,2,3,3,0⟩) (.leaf ⟨0,0,0,2,1,2,1,2,4,0⟩)) (.node (.leaf ⟨0,0,0,2,1,2,2,0,3,2⟩) (.leaf ⟨0,0,0,2,1,2,2,1,3,1⟩))) (.node (.node (.leaf ⟨0,0,0,2,1,2,2,2,3,0⟩) (.leaf ⟨0,0,0,2,1,3,2,0,3,1⟩)) (.node (.leaf ⟨0,0,0,2,1,3,2,1,3,0⟩) (.leaf ⟨0,0,0,2,2,0,2,2,2,2⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,2,2,1,2,1,2,2⟩) (.leaf ⟨0,0,0,3,0,3,3,0,3,0⟩)) (.node (.leaf ⟨0,0,0,3,1,1,1,1,4,1⟩) (.leaf ⟨0,0,0,3,1,1,1,2,4,0⟩))) (.node (.node (.leaf ⟨0,0,0,3,1,1,2,1,3,1⟩) (.leaf ⟨0,0,0,3,1,1,2,2,3,0⟩)) (.node (.leaf ⟨0,0,0,3,1,2,2,1,3,0⟩) (.leaf ⟨0,0,0,3,2,1,2,1,2,1⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,4,1,1,1,1,4,0⟩) (.leaf ⟨0,0,1,1,1,1,1,1,3,3⟩)) (.node (.leaf ⟨0,0,1,1,1,1,1,2,3,2⟩) (.leaf ⟨0,0,1,1,1,1,1,3,3,1⟩))) (.node (.node (.leaf ⟨0,0,1,1,1,1,2,2,2,2⟩) (.leaf ⟨0,0,1,1,1,2,1,2,3,1⟩)) (.node (.leaf ⟨0,0,1,1,1,2,2,1,2,2⟩) (.leaf ⟨0,0,1,2,1,2,2,1,2,1⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,1,0,1,0,1,6,2⟩) (.leaf ⟨0,1,0,1,0,1,0,2,6,1⟩)) (.node (.leaf ⟨0,1,0,1,0,1,0,3,6,0⟩) (.leaf ⟨0,1,0,1,0,1,1,0,5,3⟩))) (.node (.node (.leaf ⟨0,1,0,1,0,1,1,1,5,2⟩) (.leaf ⟨0,1,0,1,0,1,1,2,5,1⟩)) (.node (.leaf ⟨0,1,0,1,0,1,1,3,5,0⟩) (.leaf ⟨0,1,0,1,0,1,2,0,4,3⟩))))) (.node (.node (.node (.node (.leaf ⟨0,1,0,1,0,1,2,1,4,2⟩) (.leaf ⟨0,1,0,1,0,1,2,2,4,1⟩)) (.node (.leaf ⟨0,1,0,1,0,1,2,3,4,0⟩) (.leaf ⟨0,1,0,1,0,1,3,0,3,3⟩))) (.node (.node (.leaf ⟨0,1,0,1,0,1,3,1,3,2⟩) (.leaf ⟨0,1,0,1,0,2,0,2,6,0⟩)) (.node (.leaf ⟨0,1,0,1,0,2,1,0,5,2⟩) (.leaf ⟨0,1,0,1,0,2,1,1,5,1⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,1,0,2,1,2,5,0⟩) (.leaf ⟨0,1,0,1,0,2,2,0,4,2⟩)) (.node (.leaf ⟨0,1,0,1,0,2,2,1,4,1⟩) (.leaf ⟨0,1,0,1,0,2,2,2,4,0⟩))) (.node (.node (.leaf ⟨0,1,0,1,0,2,3,0,3,2⟩) (.leaf ⟨0,1,0,1,0,2,3,1,3,1⟩)) (.node (.leaf ⟨0,1,0,1,0,3,1,0,5,1⟩) (.leaf ⟨0,1,0,1,0,3,1,1,5,0⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,1,0,1,0,3,2,0,4,1⟩) (.leaf ⟨0,1,0,1,0,3,2,1,4,0⟩)) (.node (.leaf ⟨0,1,0,1,0,3,3,0,3,1⟩) (.leaf ⟨0,1,0,1,0,4,1,0,5,0⟩))) (.node (.node (.leaf ⟨0,1,0,1,0,4,2,0,4,0⟩) (.leaf ⟨0,1,0,1,0,4,3,0,3,0⟩)) (.node (.leaf ⟨0,1,0,1,1,0,1,0,4,4⟩) (.leaf ⟨0,1,0,1,1,0,1,1,4,3⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,1,1,0,1,2,4,2⟩) (.leaf ⟨0,1,0,1,1,0,1,3,4,1⟩)) (.node (.leaf ⟨0,1,0,1,1,0,1,4,4,0⟩) (.leaf ⟨0,1,0,1,1,0,2,0,3,4⟩))) (.node (.node (.leaf ⟨0,1,0,1,1,0,2,1,3,3⟩) (.leaf ⟨0,1,0,1,1,0,2,2,3,2⟩)) (.node (.leaf ⟨0,1,0,1,1,0,2,3,3,1⟩) (.leaf ⟨0,1,0,1,1,0,2,4,3,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,1,0,1,1,1,1,1,4,2⟩) (.leaf ⟨0,1,0,1,1,1,1,2,4,1⟩)) (.node (.leaf ⟨0,1,0,1,1,1,1,3,4,0⟩) (.leaf ⟨0,1,0,1,1,1,2,0,3,3⟩))) (.node (.node (.leaf ⟨0,1,0,1,1,1,2,1,3,2⟩) (.leaf ⟨0,1,0,1,1,1,2,2,3,1⟩)) (.node (.leaf ⟨0,1,0,1,1,1,2,3,3,0⟩) (.leaf ⟨0,1,0,1,1,2,1,2,4,0⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,1,1,2,2,0,3,2⟩) (.leaf ⟨0,1,0,1,1,2,2,1,3,1⟩)) (.node (.leaf ⟨0,1,0,1,1,2,2,2,3,0⟩) (.leaf ⟨0,1,0,1,1,3,2,0,3,1⟩))) (.node (.node (.leaf ⟨0,1,0,1,1,3,2,1,3,0⟩) (.leaf ⟨0,1,0,1,1,4,2,0,3,0⟩)) (.node (.leaf ⟨0,1,0,1,2,0,2,0,2,4⟩) (.leaf ⟨0,1,0,1,2,0,2,1,2,3⟩))))))))
def orbReps9_q2 : FT Mon5 7 := (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨0,1,0,1,2,0,2,2,2,2⟩) (.leaf ⟨0,1,0,1,2,1,2,1,2,2⟩)) (.node (.leaf ⟨0,1,0,2,0,2,1,0,5,1⟩) (.leaf ⟨0,1,0,2,0,2,1,1,5,0⟩))) (.node (.node (.leaf ⟨0,1,0,2,0,2,2,0,4,1⟩) (.leaf ⟨0,1,0,2,0,2,2,1,4,0⟩)) (.node (.leaf ⟨0,1,0,2,0,2,3,0,3,1⟩) (.leaf ⟨0,1,0,2,0,3,1,0,5,0⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,2,0,3,2,0,4,0⟩) (.leaf ⟨0,1,0,2,0,3,3,0,3,0⟩)) (.node (.leaf ⟨0,1,0,2,1,0,1,1,4,2⟩) (.leaf ⟨0,1,0,2,1,0,1,2,4,1⟩))) (.node (.node (.leaf ⟨0,1,0,2,1,0,1,3,4,0⟩) (.leaf ⟨0,1,0,2,1,0,2,0,3,3⟩)) (.node (.leaf ⟨0,1,0,2,1,0,2,1,3,2⟩) (.leaf ⟨0,1,0,2,1,0,2,2,3,1⟩))))) (.node (.node (.node (.node (.leaf ⟨0,1,0,2,1,0,2,3,3,0⟩) (.leaf ⟨0,1,0,2,1,1,1,1,4,1⟩)) (.node (.leaf ⟨0,1,0,2,1,1,1,2,4,0⟩) (.leaf ⟨0,1,0,2,1,1,2,0,3,2⟩))) (.node (.node (.leaf ⟨0,1,0,2,1,1,2,1,3,1⟩) (.leaf ⟨0,1,0,2,1,1,2,2,3,0⟩)) (.node (.leaf ⟨0,1,0,2,1,2,2,0,3,1⟩) (.leaf ⟨0,1,0,2,1,2,2,1,3,0⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,2,1,3,2,0,3,0⟩) (.leaf ⟨0,1,0,2,2,0,2,0,2,3⟩)) (.node (.leaf ⟨0,1,0,2,2,0,2,1,2,2⟩) (.leaf ⟨0,1,0,2,2,1,2,1,2,1⟩))) (.node (.node (.leaf ⟨0,1,0,3,1,0,1,1,4,1⟩) (.leaf ⟨0,1,0,3,1,0,1,2,4,0⟩)) (.node (.leaf ⟨0,1,0,3,1,0,2,1,3,1⟩) (.leaf ⟨0,1,0,3,1,0,2,2,3,0⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,1,0,3,1,1,1,1,4,0⟩) (.leaf ⟨0,1,0,3,1,1,2,0,3,1⟩)) (.node (.leaf ⟨0,1,0,3,1,1,2,1,3,0⟩) (.leaf ⟨0,1,0,3,1,2,2,0,3,0⟩))) (.node (.node (.leaf ⟨0,1,0,3,2,0,2,0,2,2⟩) (.leaf ⟨0,1,0,3,2,0,2,1,2,1⟩)) (.node (.leaf ⟨0,1,0,4,1,0,1,1,4,0⟩) (.leaf ⟨0,1,0,4,1,1,2,0,3,0⟩)))) (.node (.node (.node (.leaf ⟨0,1,0,4,2,0,2,0,2,1⟩) (.leaf ⟨0,1,0,5,2,0,2,0,2,0⟩)) (.node (.leaf ⟨0,1,1,0,1,1,1,1,3,3⟩) (.leaf ⟨0,1,1,0,1,1,1,2,3,2⟩))) (.node (.node (.leaf ⟨0,1,1,0,1,1,1,3,3,1⟩) (.leaf ⟨0,1,1,0,1,1,2,2,2,2⟩)) (.node (.leaf ⟨0,1,1,0,1,2,1,2,3,1⟩) (.leaf ⟨0,1,1,0,1,2,2,1,2,2⟩))))) (.node (.node (.node (.node (.leaf ⟨0,1,1,1,1,1,1,1,3,2⟩) (.leaf ⟨0,1,1,1,1,1,1,2,3,1⟩)) (.node (.leaf ⟨0,1,1,1,1,1,1,3,3,0⟩) (.leaf ⟨0,1,1,1,1,1,2,0,2,3⟩))) (.node (.node (.leaf ⟨0,1,1,1,1,1,2,1,2,2⟩) (.leaf ⟨0,1,1,1,1,2,1,2,3,0⟩)) (.node (.leaf ⟨0,1,1,1,1,2,2,0,2,2⟩) (.leaf ⟨0,1,1,1,1,2,2,1,2,1⟩)))) (.node (.node (.node (.leaf ⟨0,1,1,1,1,3,2,0,2,1⟩) (.leaf ⟨0,1,1,1,1,4,2,0,2,0⟩)) (.node (.leaf ⟨0,1,1,2,1,2,2,0,2,1⟩) (.leaf ⟨0,1,1,2,1,3,2,0,2,0⟩))) (.node (.node (.leaf ⟨0,2,0,2,0,2,2,0,4,0⟩) (.leaf ⟨0,2,0,2,0,2,3,0,3,0⟩)) (.node (.leaf ⟨0,2,0,2,1,1,1,1,4,0⟩) (.leaf ⟨0,2,0,2,1,1,2,0,3,1⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨0,2,0,2,1,1,2,1,3,0⟩) (.leaf ⟨0,2,0,2,1,2,2,0,3,0⟩)) (.node (.leaf ⟨0,2,0,2,2,0,2,0,2,2⟩) (.leaf ⟨0,2,0,2,2,0,2,1,2,1⟩))) (.node (.node (.leaf ⟨0,2,0,3,1,1,2,0,3,0⟩) (.leaf ⟨0,2,1,1,1,1,1,1,3,1⟩)) (.node (.leaf ⟨0,2,1,1,1,1,1,2,3,0⟩) (.leaf ⟨0,2,1,1,1,1,2,0,2,2⟩)))) (.node (.node (.node (.leaf ⟨0,2,1,1,1,1,2,1,2,1⟩) (.leaf ⟨0,2,1,1,1,2,2,0,2,1⟩)) (.node (.leaf ⟨0,3,1,1,1,1,1,1,3,0⟩) (.leaf ⟨1,1,1,1,1,1,1,1,2,2⟩))) (.node (.node (.leaf ⟨1,1,1,1,1,1,1,2,2,1⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))))))
def orbReps9_q3 : FT Mon5 7 := (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))) (.node (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)))) (.node (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))) (.node (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩)) (.node (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩) (.leaf ⟨0,0,0,0,0,0,0,0,0,0⟩))))))))
def orbReps9 : FT Mon5 9 := .node (.node orbReps9_q0 orbReps9_q1) (.node orbReps9_q2 orbReps9_q3)

def orbOracle9_sub0 (m : Mon5) : BitPath 9 :=
  match m.b2 with
  | 0 => match m.b4 with
    | 0 => bp9_297
    | 1 => bp9_296
    | 2 => match m.b0 with
      | 1 => bp9_292
      | _ => bp9_322
    | 3 => match m.a2 with
      | 1 => bp9_269
      | _ => bp9_281
    | 4 => match m.a4 with
      | 2 => bp9_254
      | 3 => bp9_235
      | _ => bp9_230
    | 5 => bp9_151
    | _ => bp9_0
  | 1 => match m.b4 with
    | 0 => match m.b0 with
      | 1 => bp9_295
      | _ => bp9_324
    | 1 => match m.b0 with
      | 1 => bp9_289
      | _ => bp9_319
    | 2 => match m.b0 with
      | 1 => bp9_275
      | _ => bp9_327
    | 3 => match m.a2 with
      | 0 => match m.a3 with
        | 1 => bp9_203
        | 2 => bp9_207
        | _ => bp9_211
      | _ => match m.b0 with
        | 0 => bp9_173
        | _ => match m.a1 with
          | 0 => bp9_243
          | _ => bp9_307
    | 4 => match m.a3 with
      | 1 => bp9_83
      | 2 => match m.a2 with
        | 0 => bp9_88
        | _ => bp9_134
      | _ => bp9_93
    | _ => match m.a3 with
      | 1 => bp9_21
      | 2 => bp9_27
      | _ => bp9_33
  | 2 => match m.b4 with
    | 0 => match m.a2 with
      | 0 => match m.a3 with
        | 2 => bp9_316
        | _ => bp9_317
      | _ => match m.b0 with
        | 1 => bp9_291
        | _ => bp9_321
    | 1 => match m.a4 with
      | 2 => match m.b0 with
        | 1 => bp9_314
        | _ => bp9_329
      | 3 => match m.a2 with
        | 0 => bp9_262
        | _ => bp9_278
      | 4 => bp9_260
      | _ => bp9_258
    | 2 => match m.a4 with
      | 2 => bp9_310
      | 3 => match m.b0 with
        | 0 => match m.a2 with
          | 0 => bp9_162
          | _ => bp9_178
        | _ => match m.a2 with
          | 0 => bp9_220
          | _ => bp9_248
      | 4 => match m.b0 with
        | 0 => bp9_159
        | _ => bp9_217
      | _ => bp9_214
    | 3 => match m.a3 with
      | 1 => bp9_98
      | 2 => match m.a2 with
        | 0 => bp9_102
        | _ => bp9_141
      | _ => bp9_106
    | _ => match m.a3 with
      | 2 => bp9_43
      | _ => bp9_48
  | 3 => match m.b4 with
    | 0 => match m.a3 with
      | 1 => bp9_263
      | 2 => match m.a4 with
        | 2 => bp9_315
        | 3 => bp9_280
        | _ => bp9_264
      | _ => match m.b0 with
        | 0 => bp9_185
        | _ => bp9_265
    | 1 => match m.a4 with
      | 2 => bp9_312
      | 3 => match m.b0 with
        | 0 => match m.a2 with
          | 0 => bp9_167
          | _ => bp9_181
        | _ => match m.a2 with
          | 0 => bp9_226
          | _ => bp9_251
      | 4 => match m.b0 with
        | 0 => bp9_165
        | _ => bp9_224
      | _ => bp9_222
    | 2 => match m.a3 with
      | 1 => bp9_108
      | 2 => match m.a2 with
        | 0 => bp9_111
        | _ => bp9_145
      | _ => bp9_114
    | _ => bp9_58
  | 4 => match m.a4 with
    | 2 => bp9_313
    | 3 => match m.b0 with
      | 0 => match m.b1 with
        | 1 => match m.a2 with
          | 0 => bp9_120
          | _ => bp9_148
        | _ => bp9_169
      | _ => match m.a2 with
        | 0 => bp9_229
        | _ => bp9_253
    | 4 => match m.b0 with
      | 0 => match m.b1 with
        | 1 => bp9_118
        | _ => bp9_168
      | _ => bp9_228
    | _ => match m.b0 with
      | 0 => bp9_116
      | _ => bp9_227
  | _ => match m.a3 with
    | 1 => bp9_121
    | 2 => match m.a2 with
      | 0 => bp9_122
      | _ => bp9_150
    | _ => bp9_123
def orbOracle9_sub1 (m : Mon5) : BitPath 9 :=
  match m.b4 with
  | 0 => match m.b2 with
    | 0 => bp9_294
    | 1 => match m.b0 with
      | 0 => bp9_192
      | 1 => match m.a3 with
        | 1 => bp9_288
        | _ => bp9_290
      | 2 => match m.a3 with
        | 1 => bp9_318
        | _ => bp9_320
      | _ => bp9_330
    | 2 => match m.a2 with
      | 0 => match m.a3 with
        | 1 => bp9_259
        | _ => bp9_261
      | _ => match m.b0 with
        | 0 => bp9_190
        | _ => bp9_279
    | 3 => match m.a4 with
      | 3 => match m.b0 with
        | 0 => bp9_182
        | _ => bp9_252
      | 4 => match m.b0 with
        | 0 => bp9_166
        | _ => bp9_225
      | _ => match m.b0 with
        | 0 => bp9_164
        | _ => bp9_223
    | 4 => match m.a4 with
      | 3 => bp9_149
      | 4 => bp9_119
      | _ => bp9_117
    | _ => bp9_65
  | 1 => match m.b2 with
    | 0 => match m.a2 with
      | 1 => match m.a3 with
        | 1 => bp9_284
        | _ => bp9_286
      | _ => match m.b0 with
        | 1 => bp9_293
        | _ => bp9_323
    | 1 => match m.b0 with
      | 0 => match m.a4 with
        | 2 => bp9_191
        | 3 => bp9_188
        | _ => bp9_186
      | 1 => match m.a4 with
        | 2 => bp9_283
        | 3 => bp9_276
        | _ => bp9_273
      | _ => match m.a3 with
        | 1 => bp9_325
        | _ => bp9_328
    | 2 => match m.a4 with
      | 2 => match m.b0 with
        | 0 => bp9_199
        | _ => bp9_311
      | 3 => match m.b0 with
        | 0 => match m.a2 with
          | 0 => bp9_163
          | _ => bp9_179
        | _ => match m.a2 with
          | 0 => bp9_221
          | _ => bp9_249
      | 4 => match m.b0 with
        | 0 => bp9_160
        | _ => bp9_218
      | _ => match m.b0 with
        | 0 => bp9_157
        | _ => bp9_215
    | 3 => match m.a3 with
      | 1 => bp9_109
      | 2 => match m.a2 with
        | 0 => bp9_112
        | _ => bp9_146
      | _ => bp9_115
    | _ => match m.a3 with
      | 1 => bp9_60
      | 2 => bp9_62
      | _ => bp9_64
  | 2 => match m.a4 with
    | 2 => match m.a1 with
      | 0 => match m.b0 with
        | 0 => bp9_184
        | _ => match m.b1 with
          | 1 => bp9_257
          | _ => bp9_282
      | _ => match m.b2 with
        | 1 => match m.a0 with
          | 0 => bp9_308
          | _ => bp9_331
        | _ => match m.b0 with
          | 0 => bp9_198
          | _ => bp9_303
    | 3 => match m.b0 with
      | 0 => match m.a2 with
        | 0 => match m.b1 with
          | 0 => bp9_59
          | _ => bp9_107
        | _ => match m.b1 with
          | 1 => bp9_142
          | _ => bp9_174
      | _ => match m.a3 with
        | 1 => bp9_304
        | 2 => match m.b1 with
          | 1 => bp9_244
          | _ => bp9_270
        | _ => bp9_212
    | 4 => match m.b0 with
      | 0 => match m.b1 with
        | 0 => bp9_55
        | 1 => bp9_103
        | _ => bp9_170
      | _ => match m.b1 with
        | 1 => match m.a2 with
          | 0 => bp9_208
          | _ => bp9_240
        | _ => bp9_266
    | 5 => match m.b2 with
      | 1 => bp9_204
      | 2 => bp9_99
      | _ => bp9_52
    | _ => bp9_200
  | 3 => match m.a2 with
    | 0 => match m.a3 with
      | 0 => bp9_79
      | 1 => match m.b1 with
        | 0 => bp9_39
        | _ => bp9_84
      | 2 => match m.b1 with
        | 0 => bp9_44
        | _ => bp9_89
      | _ => match m.b1 with
        | 0 => bp9_49
        | _ => bp9_94
    | 1 => match m.b0 with
      | 0 => match m.a3 with
        | 1 => match m.a1 with
          | 0 => bp9_130
          | _ => bp9_193
        | _ => match m.b1 with
          | 0 => bp9_74
          | _ => bp9_135
      | _ => match m.a1 with
        | 0 => match m.a3 with
          | 1 => bp9_231
          | _ => bp9_236
        | _ => bp9_298
    | _ => match m.b0 with
      | 0 => bp9_154
      | _ => bp9_255
  | 4 => match m.a3 with
    | 0 => bp9_16
    | 1 => match m.b1 with
      | 0 => match m.a2 with
        | 0 => bp9_22
        | _ => bp9_66
      | _ => bp9_124
    | 2 => match m.b1 with
      | 0 => bp9_28
      | _ => bp9_152
    | _ => bp9_34
  | _ => match m.a3 with
    | 0 => bp9_1
    | _ => bp9_7
def orbOracle9_sub2 (m : Mon5) : BitPath 9 :=
  match m.b4 with
  | 0 => match m.a4 with
    | 3 => match m.b2 with
      | 0 => bp9_287
      | 1 => match m.b0 with
        | 0 => bp9_189
        | 1 => bp9_277
        | _ => bp9_326
      | 2 => match m.b0 with
        | 0 => bp9_180
        | _ => match m.a1 with
          | 0 => bp9_250
          | _ => bp9_309
      | _ => bp9_147
    | 4 => match m.b1 with
      | 0 => bp9_63
      | 1 => match m.b0 with
        | 0 => bp9_113
        | _ => match m.a2 with
          | 0 => bp9_219
          | _ => bp9_247
      | 2 => match m.b0 with
        | 0 => match m.a2 with
          | 0 => bp9_161
          | _ => bp9_177
        | _ => bp9_274
      | _ => match m.b0 with
        | 0 => bp9_187
        | _ => bp9_285
    | 5 => match m.b1 with
      | 0 => bp9_61
      | 1 => match m.b0 with
        | 0 => bp9_110
        | _ => bp9_216
      | _ => bp9_158
    | _ => match m.b0 with
      | 0 => bp9_156
      | _ => bp9_213
  | 1 => match m.a4 with
    | 2 => bp9_332
    | 3 => match m.b2 with
      | 0 => bp9_271
      | 1 => match m.b0 with
        | 0 => bp9_175
        | _ => match m.a1 with
          | 0 => bp9_245
          | _ => bp9_305
      | 2 => match m.b0 with
        | 0 => match m.a1 with
          | 0 => bp9_143
          | _ => bp9_197
        | _ => bp9_302
      | _ => bp9_77
    | 4 => match m.b2 with
      | 0 => bp9_267
      | 1 => match m.b0 with
        | 0 => bp9_171
        | _ => match m.a2 with
          | 0 => bp9_209
          | _ => bp9_241
      | 2 => match m.a2 with
        | 0 => bp9_104
        | _ => bp9_139
      | _ => bp9_56
    | 5 => match m.b2 with
      | 1 => bp9_205
      | 2 => bp9_100
      | _ => bp9_53
    | _ => match m.b0 with
      | 0 => bp9_96
      | _ => bp9_201
  | 2 => match m.a4 with
    | 2 => match m.b1 with
      | 0 => match m.b0 with
        | 0 => bp9_78
        | _ => bp9_301
      | 1 => match m.b0 with
        | 0 => match m.a1 with
          | 0 => bp9_155
          | _ => bp9_196
        | _ => bp9_256
      | _ => bp9_183
    | 3 => match m.a3 with
      | 1 => match m.b0 with
        | 0 => bp9_194
        | _ => bp9_299
      | 2 => match m.b2 with
        | 0 => bp9_237
        | 1 => bp9_136
        | _ => bp9_75
      | _ => match m.b1 with
        | 0 => bp9_50
        | _ => bp9_95
    | 4 => match m.b2 with
      | 0 => bp9_232
      | 1 => match m.a2 with
        | 0 => bp9_90
        | _ => bp9_131
      | _ => match m.a2 with
        | 0 => bp9_45
        | _ => bp9_72
    | 5 => match m.b1 with
      | 0 => bp9_40
      | _ => bp9_85
    | _ => match m.b1 with
      | 0 => bp9_36
      | _ => bp9_80
  | 3 => match m.a4 with
    | 2 => bp9_153
    | 3 => match m.b1 with
      | 0 => match m.a2 with
        | 0 => bp9_35
        | _ => bp9_70
      | _ => bp9_128
    | 4 => match m.b1 with
      | 0 => match m.a2 with
        | 0 => bp9_29
        | _ => bp9_67
      | _ => bp9_125
    | 5 => bp9_23
    | _ => bp9_17
  | _ => match m.a3 with
    | 0 => bp9_2
    | 1 => bp9_8
    | _ => bp9_12
def orbOracle9_sub3 (m : Mon5) : BitPath 9 :=
  match m.a4 with
  | 3 => match m.b4 with
    | 0 => match m.b0 with
      | 0 => match m.b1 with
        | 1 => bp9_144
        | _ => bp9_176
      | _ => match m.a1 with
        | 0 => match m.b1 with
          | 1 => bp9_246
          | _ => bp9_272
        | _ => bp9_306
    | 1 => match m.b0 with
      | 0 => match m.a1 with
        | 0 => match m.b1 with
          | 0 => bp9_76
          | _ => bp9_137
        | _ => bp9_195
      | _ => match m.a1 with
        | 0 => bp9_238
        | _ => bp9_300
    | 2 => match m.b1 with
      | 0 => bp9_71
      | _ => bp9_129
    | _ => bp9_15
  | 4 => match m.b2 with
    | 0 => match m.b4 with
      | 0 => bp9_268
      | 1 => bp9_233
      | 2 => bp9_126
      | _ => bp9_13
    | 1 => match m.b4 with
      | 0 => match m.b0 with
        | 0 => bp9_172
        | _ => match m.a2 with
          | 0 => bp9_210
          | _ => bp9_242
      | 1 => match m.a2 with
        | 0 => bp9_91
        | _ => bp9_132
      | _ => match m.a2 with
        | 0 => bp9_30
        | _ => bp9_68
    | 2 => match m.b1 with
      | 0 => match m.a2 with
        | 0 => bp9_46
        | _ => bp9_73
      | _ => match m.a2 with
        | 0 => bp9_105
        | _ => bp9_140
    | _ => bp9_57
  | 5 => match m.b2 with
    | 0 => bp9_9
    | 1 => match m.b4 with
      | 0 => bp9_206
      | 1 => bp9_86
      | _ => bp9_24
    | 2 => match m.b1 with
      | 0 => bp9_41
      | _ => bp9_101
    | _ => bp9_54
  | _ => match m.b2 with
    | 0 => bp9_3
    | 1 => match m.b4 with
      | 0 => bp9_202
      | 1 => bp9_81
      | _ => bp9_18
    | 2 => match m.b1 with
      | 0 => bp9_37
      | _ => bp9_97
    | _ => bp9_51
def orbOracle9_sub4 (m : Mon5) : BitPath 9 :=
  match m.a3 with
  | 0 => match m.b2 with
    | 0 => bp9_4
    | 1 => match m.b1 with
      | 0 => bp9_19
      | _ => bp9_82
    | _ => bp9_38
  | 1 => match m.b1 with
    | 0 => match m.b2 with
      | 0 => bp9_10
      | 1 => match m.a2 with
        | 0 => bp9_25
        | _ => bp9_69
      | _ => bp9_42
    | _ => match m.b2 with
      | 0 => match m.b0 with
        | 0 => bp9_127
        | _ => bp9_234
      | _ => match m.a2 with
        | 0 => bp9_87
        | _ => bp9_133
  | _ => match m.b1 with
    | 0 => match m.b2 with
      | 0 => bp9_14
      | 1 => bp9_31
      | _ => bp9_47
    | _ => match m.b0 with
      | 0 => match m.a2 with
        | 0 => bp9_92
        | _ => bp9_138
      | _ => bp9_239
def orbOracle9_sub5 (m : Mon5) : BitPath 9 :=
  match m.a3 with
  | 0 => match m.b2 with
    | 0 => bp9_5
    | _ => bp9_20
  | 1 => match m.b2 with
    | 0 => bp9_11
    | _ => bp9_26
  | _ => bp9_32
def orbOracle9_sub6 (_m : Mon5) : BitPath 9 :=
  bp9_6
def orbOracle9 (m : Mon5) : BitPath 9 :=
  match m.b3 with
  | 0 => orbOracle9_sub0 m
  | 1 => orbOracle9_sub1 m
  | 2 => orbOracle9_sub2 m
  | 3 => orbOracle9_sub3 m
  | 4 => orbOracle9_sub4 m
  | 5 => orbOracle9_sub5 m
  | _ => orbOracle9_sub6 m

def youngOp_5 : YoungOp := [(1, ⟨0,1,2,3,4⟩, ⟨0,1,2,3,4⟩), (1, ⟨0,1,2,4,3⟩, ⟨0,1,2,4,3⟩), (1, ⟨0,1,3,2,4⟩, ⟨0,1,3,2,4⟩), (1, ⟨0,1,4,2,3⟩, ⟨0,1,3,4,2⟩), (1, ⟨0,1,3,4,2⟩, ⟨0,1,4,2,3⟩), (1, ⟨0,1,4,3,2⟩, ⟨0,1,4,3,2⟩), (1, ⟨0,2,1,3,4⟩, ⟨0,2,1,3,4⟩), (1, ⟨0,2,1,4,3⟩, ⟨0,2,1,4,3⟩), (1, ⟨0,3,1,2,4⟩, ⟨0,2,3,1,4⟩), (1, ⟨0,4,1,2,3⟩, ⟨0,2,3,4,1⟩), (1, ⟨0,3,1,4,2⟩, ⟨0,2,4,1,3⟩), (1, ⟨0,4,1,3,2⟩, ⟨0,2,4,3,1⟩), (1, ⟨0,2,3,1,4⟩, ⟨0,3,1,2,4⟩), (1, ⟨0,2,4,1,3⟩, ⟨0,3,1,4,2⟩), (1, ⟨0,3,2,1,4⟩, ⟨0,3,2,1,4⟩), (1, ⟨0,4,2,1,3⟩, ⟨0,3,2,4,1⟩), (1, ⟨0,3,4,1,2⟩, ⟨0,3,4,1,2⟩), (1, ⟨0,4,3,1,2⟩, ⟨0,3,4,2,1⟩), (1, ⟨0,2,3,4,1⟩, ⟨0,4,1,2,3⟩), (1, ⟨0,2,4,3,1⟩, ⟨0,4,1,3,2⟩), (1, ⟨0,3,2,4,1⟩, ⟨0,4,2,1,3⟩), (1, ⟨0,4,2,3,1⟩, ⟨0,4,2,3,1⟩), (1, ⟨0,3,4,2,1⟩, ⟨0,4,3,1,2⟩), (1, ⟨0,4,3,2,1⟩, ⟨0,4,3,2,1⟩), (1, ⟨1,0,2,3,4⟩, ⟨1,0,2,3,4⟩), (1, ⟨1,0,2,4,3⟩, ⟨1,0,2,4,3⟩), (1, ⟨1,0,3,2,4⟩, ⟨1,0,3,2,4⟩), (1, ⟨1,0,4,2,3⟩, ⟨1,0,3,4,2⟩), (1, ⟨1,0,3,4,2⟩, ⟨1,0,4,2,3⟩), (1, ⟨1,0,4,3,2⟩, ⟨1,0,4,3,2⟩), (1, ⟨2,0,1,3,4⟩, ⟨1,2,0,3,4⟩), (1, ⟨2,0,1,4,3⟩, ⟨1,2,0,4,3⟩), (1, ⟨3,0,1,2,4⟩, ⟨1,2,3,0,4⟩), (1, ⟨4,0,1,2,3⟩, ⟨1,2,3,4,0⟩), (1, ⟨3,0,1,4,2⟩, ⟨1,2,4,0,3⟩), (1, ⟨4,0,1,3,2⟩, ⟨1,2,4,3,0⟩), (1, ⟨2,0,3,1,4⟩, ⟨1,3,0,2,4⟩), (1, ⟨2,0,4,1,3⟩, ⟨1,3,0,4,2⟩), (1, ⟨3,0,2,1,4⟩, ⟨1,3,2,0,4⟩), (1, ⟨4,0,2,1,3⟩, ⟨1,3,2,4,0⟩), (1, ⟨3,0,4,1,2⟩, ⟨1,3,4,0,2⟩), (1, ⟨4,0,3,1,2⟩, ⟨1,3,4,2,0⟩), (1, ⟨2,0,3,4,1⟩, ⟨1,4,0,2,3⟩), (1, ⟨2,0,4,3,1⟩, ⟨1,4,0,3,2⟩), (1, ⟨3,0,2,4,1⟩, ⟨1,4,2,0,3⟩), (1, ⟨4,0,2,3,1⟩, ⟨1,4,2,3,0⟩), (1, ⟨3,0,4,2,1⟩, ⟨1,4,3,0,2⟩), (1, ⟨4,0,3,2,1⟩, ⟨1,4,3,2,0⟩), (1, ⟨1,2,0,3,4⟩, ⟨2,0,1,3,4⟩), (1, ⟨1,2,0,4,3⟩, ⟨2,0,1,4,3⟩), (1, ⟨1,3,0,2,4⟩, ⟨2,0,3,1,4⟩), (1, ⟨1,4,0,2,3⟩, ⟨2,0,3,4,1⟩), (1, ⟨1,3,0,4,2⟩, ⟨2,0,4,1,3⟩), (1, ⟨1,4,0,3,2⟩, ⟨2,0,4,3,1⟩), (1, ⟨2,1,0,3,4⟩, ⟨2,1,0,3,4⟩), (1, ⟨2,1,0,4,3⟩, ⟨2,1,0,4,3⟩), (1, ⟨3,1,0,2,4⟩, ⟨2,1,3,0,4⟩), (1, ⟨4,1,0,2,3⟩, ⟨2,1,3,4,0⟩), (1, ⟨3,1,0,4,2⟩, ⟨2,1,4,0,3⟩), (1, ⟨4,1,0,3,2⟩, ⟨2,1,4,3,0⟩), (1, ⟨2,3,0,1,4⟩, ⟨2,3,0,1,4⟩), (1, ⟨2,4,0,1,3⟩, ⟨2,3,0,4,1⟩), (1, ⟨3,2,0,1,4⟩, ⟨2,3,1,0,4⟩), (1, ⟨4,2,0,1,3⟩, ⟨2,3,1,4,0⟩), (1, ⟨3,4,0,1,2⟩, ⟨2,3,4,0,1⟩), (1, ⟨4,3,0,1,2⟩, ⟨2,3,4,1,0⟩), (1, ⟨2,3,0,4,1⟩, ⟨2,4,0,1,3⟩), (1, ⟨2,4,0,3,1⟩, ⟨2,4,0,3,1⟩), (1, ⟨3,2,0,4,1⟩, ⟨2,4,1,0,3⟩), (1, ⟨4,2,0,3,1⟩, ⟨2,4,1,3,0⟩), (1, ⟨3,4,0,2,1⟩, ⟨2,4,3,0,1⟩), (1, ⟨4,3,0,2,1⟩, ⟨2,4,3,1,0⟩), (1, ⟨1,2,3,0,4⟩, ⟨3,0,1,2,4⟩), (1, ⟨1,2,4,0,3⟩, ⟨3,0,1,4,2⟩), (1, ⟨1,3,2,0,4⟩, ⟨3,0,2,1,4⟩), (1, ⟨1,4,2,0,3⟩, ⟨3,0,2,4,1⟩), (1, ⟨1,3,4,0,2⟩, ⟨3,0,4,1,2⟩), (1, ⟨1,4,3,0,2⟩, ⟨3,0,4,2,1⟩), (1, ⟨2,1,3,0,4⟩, ⟨3,1,0,2,4⟩), (1, ⟨2,1,4,0,3⟩, ⟨3,1,0,4,2⟩), (1, ⟨3,1,2,0,4⟩, ⟨3,1,2,0,4⟩), (1, ⟨4,1,2,0,3⟩, ⟨3,1,2,4,0⟩), (1, ⟨3,1,4,0,2⟩, ⟨3,1,4,0,2⟩), (1, ⟨4,1,3,0,2⟩, ⟨3,1,4,2,0⟩), (1, ⟨2,3,1,0,4⟩, ⟨3,2,0,1,4⟩), (1, ⟨2,4,1,0,3⟩, ⟨3,2,0,4,1⟩), (1, ⟨3,2,1,0,4⟩, ⟨3,2,1,0,4⟩), (1, ⟨4,2,1,0,3⟩, ⟨3,2,1,4,0⟩), (1, ⟨3,4,1,0,2⟩, ⟨3,2,4,0,1⟩), (1, ⟨4,3,1,0,2⟩, ⟨3,2,4,1,0⟩), (1, ⟨2,3,4,0,1⟩, ⟨3,4,0,1,2⟩), (1, ⟨2,4,3,0,1⟩, ⟨3,4,0,2,1⟩), (1, ⟨3,2,4,0,1⟩, ⟨3,4,1,0,2⟩), (1, ⟨4,2,3,0,1⟩, ⟨3,4,1,2,0⟩), (1, ⟨3,4,2,0,1⟩, ⟨3,4,2,0,1⟩), (1, ⟨4,3,2,0,1⟩, ⟨3,4,2,1,0⟩), (1, ⟨1,2,3,4,0⟩, ⟨4,0,1,2,3⟩), (1, ⟨1,2,4,3,0⟩, ⟨4,0,1,3,2⟩), (1, ⟨1,3,2,4,0⟩, ⟨4,0,2,1,3⟩), (1, ⟨1,4,2,3,0⟩, ⟨4,0,2,3,1⟩), (1, ⟨1,3,4,2,0⟩, ⟨4,0,3,1,2⟩), (1, ⟨1,4,3,2,0⟩, ⟨4,0,3,2,1⟩), (1, ⟨2,1,3,4,0⟩, ⟨4,1,0,2,3⟩), (1, ⟨2,1,4,3,0⟩, ⟨4,1,0,3,2⟩), (1, ⟨3,1,2,4,0⟩, ⟨4,1,2,0,3⟩), (1, ⟨4,1,2,3,0⟩, ⟨4,1,2,3,0⟩), (1, ⟨3,1,4,2,0⟩, ⟨4,1,3,0,2⟩), (1, ⟨4,1,3,2,0⟩, ⟨4,1,3,2,0⟩), (1, ⟨2,3,1,4,0⟩, ⟨4,2,0,1,3⟩), (1, ⟨2,4,1,3,0⟩, ⟨4,2,0,3,1⟩), (1, ⟨3,2,1,4,0⟩, ⟨4,2,1,0,3⟩), (1, ⟨4,2,1,3,0⟩, ⟨4,2,1,3,0⟩), (1, ⟨3,4,1,2,0⟩, ⟨4,2,3,0,1⟩), (1, ⟨4,3,1,2,0⟩, ⟨4,2,3,1,0⟩), (1, ⟨2,3,4,1,0⟩, ⟨4,3,0,1,2⟩), (1, ⟨2,4,3,1,0⟩, ⟨4,3,0,2,1⟩), (1, ⟨3,2,4,1,0⟩, ⟨4,3,1,0,2⟩), (1, ⟨4,2,3,1,0⟩, ⟨4,3,1,2,0⟩), (1, ⟨3,4,2,1,0⟩, ⟨4,3,2,0,1⟩), (1, ⟨4,3,2,1,0⟩, ⟨4,3,2,1,0⟩)]
lemma youngOp_5_isS5 : checkS5Op youngOp_5 = true := by decide +kernel
lemma youngOp_5_valid : youngOp_5.isValid = true := by decide +kernel

def youngOp_41 : YoungOp := [(1, ⟨0,1,2,3,4⟩, ⟨0,1,2,3,4⟩), (1, ⟨0,1,3,2,4⟩, ⟨0,1,3,2,4⟩), (1, ⟨0,2,1,3,4⟩, ⟨0,2,1,3,4⟩), (1, ⟨0,3,1,2,4⟩, ⟨0,2,3,1,4⟩), (1, ⟨0,2,3,1,4⟩, ⟨0,3,1,2,4⟩), (1, ⟨0,3,2,1,4⟩, ⟨0,3,2,1,4⟩), (1, ⟨1,0,2,3,4⟩, ⟨1,0,2,3,4⟩), (1, ⟨1,0,3,2,4⟩, ⟨1,0,3,2,4⟩), (1, ⟨2,0,1,3,4⟩, ⟨1,2,0,3,4⟩), (1, ⟨3,0,1,2,4⟩, ⟨1,2,3,0,4⟩), (-1, ⟨4,0,1,2,3⟩, ⟨1,2,3,4,0⟩), (-1, ⟨4,0,1,3,2⟩, ⟨1,2,4,3,0⟩), (1, ⟨2,0,3,1,4⟩, ⟨1,3,0,2,4⟩), (1, ⟨3,0,2,1,4⟩, ⟨1,3,2,0,4⟩), (-1, ⟨4,0,2,1,3⟩, ⟨1,3,2,4,0⟩), (-1, ⟨4,0,3,1,2⟩, ⟨1,3,4,2,0⟩), (-1, ⟨4,0,2,3,1⟩, ⟨1,4,2,3,0⟩), (-1, ⟨4,0,3,2,1⟩, ⟨1,4,3,2,0⟩), (1, ⟨1,2,0,3,4⟩, ⟨2,0,1,3,4⟩), (1, ⟨1,3,0,2,4⟩, ⟨2,0,3,1,4⟩), (1, ⟨2,1,0,3,4⟩, ⟨2,1,0,3,4⟩), (1, ⟨3,1,0,2,4⟩, ⟨2,1,3,0,4⟩), (-1, ⟨4,1,0,2,3⟩, ⟨2,1,3,4,0⟩), (-1, ⟨4,1,0,3,2⟩, ⟨2,1,4,3,0⟩), (1, ⟨2,3,0,1,4⟩, ⟨2,3,0,1,4⟩), (1, ⟨3,2,0,1,4⟩, ⟨2,3,1,0,4⟩), (-1, ⟨4,2,0,1,3⟩, ⟨2,3,1,4,0⟩), (-1, ⟨4,3,0,1,2⟩, ⟨2,3,4,1,0⟩), (-1, ⟨4,2,0,3,1⟩, ⟨2,4,1,3,0⟩), (-1, ⟨4,3,0,2,1⟩, ⟨2,4,3,1,0⟩), (1, ⟨1,2,3,0,4⟩, ⟨3,0,1,2,4⟩), (1, ⟨1,3,2,0,4⟩, ⟨3,0,2,1,4⟩), (1, ⟨2,1,3,0,4⟩, ⟨3,1,0,2,4⟩), (1, ⟨3,1,2,0,4⟩, ⟨3,1,2,0,4⟩), (-1, ⟨4,1,2,0,3⟩, ⟨3,1,2,4,0⟩), (-1, ⟨4,1,3,0,2⟩, ⟨3,1,4,2,0⟩), (1, ⟨2,3,1,0,4⟩, ⟨3,2,0,1,4⟩), (1, ⟨3,2,1,0,4⟩, ⟨3,2,1,0,4⟩), (-1, ⟨4,2,1,0,3⟩, ⟨3,2,1,4,0⟩), (-1, ⟨4,3,1,0,2⟩, ⟨3,2,4,1,0⟩), (-1, ⟨4,2,3,0,1⟩, ⟨3,4,1,2,0⟩), (-1, ⟨4,3,2,0,1⟩, ⟨3,4,2,1,0⟩), (-1, ⟨4,1,2,3,0⟩, ⟨4,1,2,3,0⟩), (-1, ⟨4,1,3,2,0⟩, ⟨4,1,3,2,0⟩), (-1, ⟨4,2,1,3,0⟩, ⟨4,2,1,3,0⟩), (-1, ⟨4,3,1,2,0⟩, ⟨4,2,3,1,0⟩), (-1, ⟨4,2,3,1,0⟩, ⟨4,3,1,2,0⟩), (-1, ⟨4,3,2,1,0⟩, ⟨4,3,2,1,0⟩)]
lemma youngOp_41_valid : youngOp_41.isValid = true := by decide +kernel

def youngOp_32 : YoungOp := [(1, ⟨0,1,2,3,4⟩, ⟨0,1,2,3,4⟩), (1, ⟨0,1,2,4,3⟩, ⟨0,1,2,4,3⟩), (1, ⟨0,2,1,3,4⟩, ⟨0,2,1,3,4⟩), (1, ⟨0,2,1,4,3⟩, ⟨0,2,1,4,3⟩), (-1, ⟨0,3,1,4,2⟩, ⟨0,2,4,1,3⟩), (-1, ⟨0,4,1,3,2⟩, ⟨0,2,4,3,1⟩), (-1, ⟨0,3,2,4,1⟩, ⟨0,4,2,1,3⟩), (-1, ⟨0,4,2,3,1⟩, ⟨0,4,2,3,1⟩), (1, ⟨1,0,2,3,4⟩, ⟨1,0,2,3,4⟩), (1, ⟨1,0,2,4,3⟩, ⟨1,0,2,4,3⟩), (1, ⟨2,0,1,3,4⟩, ⟨1,2,0,3,4⟩), (1, ⟨2,0,1,4,3⟩, ⟨1,2,0,4,3⟩), (-1, ⟨3,0,1,2,4⟩, ⟨1,2,3,0,4⟩), (-1, ⟨4,0,1,2,3⟩, ⟨1,2,3,4,0⟩), (-1, ⟨3,0,2,1,4⟩, ⟨1,3,2,0,4⟩), (-1, ⟨4,0,2,1,3⟩, ⟨1,3,2,4,0⟩), (1, ⟨1,2,0,3,4⟩, ⟨2,0,1,3,4⟩), (1, ⟨1,2,0,4,3⟩, ⟨2,0,1,4,3⟩), (-1, ⟨1,3,0,4,2⟩, ⟨2,0,4,1,3⟩), (-1, ⟨1,4,0,3,2⟩, ⟨2,0,4,3,1⟩), (1, ⟨2,1,0,3,4⟩, ⟨2,1,0,3,4⟩), (1, ⟨2,1,0,4,3⟩, ⟨2,1,0,4,3⟩), (-1, ⟨3,1,0,2,4⟩, ⟨2,1,3,0,4⟩), (-1, ⟨4,1,0,2,3⟩, ⟨2,1,3,4,0⟩), (-1, ⟨3,2,0,1,4⟩, ⟨2,3,1,0,4⟩), (-1, ⟨4,2,0,1,3⟩, ⟨2,3,1,4,0⟩), (1, ⟨3,4,0,1,2⟩, ⟨2,3,4,0,1⟩), (1, ⟨4,3,0,1,2⟩, ⟨2,3,4,1,0⟩), (-1, ⟨2,3,0,4,1⟩, ⟨2,4,0,1,3⟩), (-1, ⟨2,4,0,3,1⟩, ⟨2,4,0,3,1⟩), (1, ⟨3,4,0,2,1⟩, ⟨2,4,3,0,1⟩), (1, ⟨4,3,0,2,1⟩, ⟨2,4,3,1,0⟩), (-1, ⟨3,1,2,0,4⟩, ⟨3,1,2,0,4⟩), (-1, ⟨4,1,2,0,3⟩, ⟨3,1,2,4,0⟩), (-1, ⟨3,2,1,0,4⟩, ⟨3,2,1,0,4⟩), (-1, ⟨4,2,1,0,3⟩, ⟨3,2,1,4,0⟩), (1, ⟨3,4,1,0,2⟩, ⟨3,2,4,0,1⟩), (1, ⟨4,3,1,0,2⟩, ⟨3,2,4,1,0⟩), (1, ⟨3,4,2,0,1⟩, ⟨3,4,2,0,1⟩), (1, ⟨4,3,2,0,1⟩, ⟨3,4,2,1,0⟩), (-1, ⟨1,3,2,4,0⟩, ⟨4,0,2,1,3⟩), (-1, ⟨1,4,2,3,0⟩, ⟨4,0,2,3,1⟩), (-1, ⟨2,3,1,4,0⟩, ⟨4,2,0,1,3⟩), (-1, ⟨2,4,1,3,0⟩, ⟨4,2,0,3,1⟩), (1, ⟨3,4,1,2,0⟩, ⟨4,2,3,0,1⟩), (1, ⟨4,3,1,2,0⟩, ⟨4,2,3,1,0⟩), (1, ⟨3,4,2,1,0⟩, ⟨4,3,2,0,1⟩), (1, ⟨4,3,2,1,0⟩, ⟨4,3,2,1,0⟩)]
lemma youngOp_32_valid : youngOp_32.isValid = true := by decide +kernel

def youngOp_311 : YoungOp := [(1, ⟨0,1,2,3,4⟩, ⟨0,1,2,3,4⟩), (-1, ⟨0,1,2,4,3⟩, ⟨0,1,2,4,3⟩), (1, ⟨0,2,1,3,4⟩, ⟨0,2,1,3,4⟩), (-1, ⟨0,2,1,4,3⟩, ⟨0,2,1,4,3⟩), (1, ⟨1,0,2,3,4⟩, ⟨1,0,2,3,4⟩), (-1, ⟨1,0,2,4,3⟩, ⟨1,0,2,4,3⟩), (1, ⟨2,0,1,3,4⟩, ⟨1,2,0,3,4⟩), (-1, ⟨2,0,1,4,3⟩, ⟨1,2,0,4,3⟩), (-1, ⟨3,0,1,2,4⟩, ⟨1,2,3,0,4⟩), (1, ⟨4,0,1,2,3⟩, ⟨1,2,3,4,0⟩), (1, ⟨3,0,1,4,2⟩, ⟨1,2,4,0,3⟩), (-1, ⟨4,0,1,3,2⟩, ⟨1,2,4,3,0⟩), (-1, ⟨3,0,2,1,4⟩, ⟨1,3,2,0,4⟩), (1, ⟨4,0,2,1,3⟩, ⟨1,3,2,4,0⟩), (1, ⟨3,0,2,4,1⟩, ⟨1,4,2,0,3⟩), (-1, ⟨4,0,2,3,1⟩, ⟨1,4,2,3,0⟩), (1, ⟨1,2,0,3,4⟩, ⟨2,0,1,3,4⟩), (-1, ⟨1,2,0,4,3⟩, ⟨2,0,1,4,3⟩), (1, ⟨2,1,0,3,4⟩, ⟨2,1,0,3,4⟩), (-1, ⟨2,1,0,4,3⟩, ⟨2,1,0,4,3⟩), (-1, ⟨3,1,0,2,4⟩, ⟨2,1,3,0,4⟩), (1, ⟨4,1,0,2,3⟩, ⟨2,1,3,4,0⟩), (1, ⟨3,1,0,4,2⟩, ⟨2,1,4,0,3⟩), (-1, ⟨4,1,0,3,2⟩, ⟨2,1,4,3,0⟩), (-1, ⟨3,2,0,1,4⟩, ⟨2,3,1,0,4⟩), (1, ⟨4,2,0,1,3⟩, ⟨2,3,1,4,0⟩), (1, ⟨3,2,0,4,1⟩, ⟨2,4,1,0,3⟩), (-1, ⟨4,2,0,3,1⟩, ⟨2,4,1,3,0⟩), (-1, ⟨3,1,2,0,4⟩, ⟨3,1,2,0,4⟩), (1, ⟨4,1,2,0,3⟩, ⟨3,1,2,4,0⟩), (-1, ⟨3,2,1,0,4⟩, ⟨3,2,1,0,4⟩), (1, ⟨4,2,1,0,3⟩, ⟨3,2,1,4,0⟩), (1, ⟨3,1,2,4,0⟩, ⟨4,1,2,0,3⟩), (-1, ⟨4,1,2,3,0⟩, ⟨4,1,2,3,0⟩), (1, ⟨3,2,1,4,0⟩, ⟨4,2,1,0,3⟩), (-1, ⟨4,2,1,3,0⟩, ⟨4,2,1,3,0⟩)]
lemma youngOp_311_valid : youngOp_311.isValid = true := by decide +kernel

def lhsVec : List ℤ := [
  200, -2400, 0, 0, 0, 0, 0, 2599, -2398, 0, 0, 0, 1799, 0, 0,
  0, 6000, 0, 0, 0, 0, 5400, -25200, 12000, 0, 0, 0, 0, 10800, -18000,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 12900, -18000, 0, 0, 15000, 0, 0, 0, 0,
  0, 0, 0, 0, -8000, 0, 0, 0, -18000, 48000, -24000, 0, 0, 0, -18000,
  36000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40800, -36000, 0, 0, 30000, 0, -96000, 72000, 0, 0, 0,
  60000, -120000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35000, -60000,
  0, 60000, 0, 0, 0, 6000, 0, 0, 12000, -44000, 24000, 0, 0, 12000, -36000,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 7500, -78000, 36000, 0, 0, 0, 30000, -60000, 0, 0,
  126000, -108000, 0, 0, -60000, 180000, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90000, -120000,
  0, 120000, 0, 0, -180000, 180000, 0, 0, -240000, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 220000, -120000
]
lemma lhsVec_ok : checkLHSKron orbOracle9 orbReps9 lhsVec = true := by decide +kernel

end U6L2
end DualSmaleLp
