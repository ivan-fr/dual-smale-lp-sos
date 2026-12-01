/-
  DualSmaleLp/Degree7L2Global.lean

  **Unconditional Pure Algebraic Sum-of-Squares Proof of the Global Weighted L^2
  Dual Smale Inequality and the Classical Dual Smale Mean Value Conjecture in Degree 7**,
  with strict uniqueness of the extremal septic `P_7(z) = (1 - (1 - c*z)^7) / (7*c)`.

  Main results (100% pure algebraic SOS over ALL `w : Fin 6 → ℂ`, zero case splits,
  zero numerical interval arithmetic, zero analytic approximations, pure kernel reduction):
  1. Exact 311-square rational formal multisymmetric power-sum SOS identity (`H7_exact_sos`):
       `∑ j : Fin 6, ‖P7 w j‖^2 - 3600 * ∑ j : Fin 6, ‖w j‖^10`
         `= deg7GlobalSosRest w + deg7GlobalUniqSq w ≥ 0`,
     where `P7 w j = 60 * w j ^ 5 * (7 * Q_j(w))` is a pure degree-5 homogeneous polynomial
     in `w : Fin 6 → ℂ`, `q_{a,b} = (1 / 6) * ∑ k : Fin 6, w k ^ a * conj(w k) ^ b`,
     `deg7GlobalSosRest` consists of 13 low-rank single-index squares (5-digit denominators)
     in the three `U(1)`-graded blocks `s50` (dim 19), `s41` (dim 38), `s32` (dim 52),
     296 sparse 2- and 3-term integer-coefficient single-index squares, and 1 explicit
     7-term integer symmetric distinct-pair square (encoding the discrete `m = 6` constraint),
     and
     `deg7GlobalUniqSq w = (3 / 2) * ∑ j, ∑ l ∈ univ.erase j, ‖(w l - w j) * q_(1,1)^2‖^2`.
     The exact polynomial identity across all 339 bidegree-(5,5) multisymmetric power-sum
     monomials is verified inside Lean's pure kernel via sound integer reflection (`rfl`).
  2. Global weighted `L^2` Dual Smale inequality for ALL complex septics (`degree7_weighted_L2_global`):
       `∑ j : Fin 6, ‖w j‖^10 ≤ ∑ j : Fin 6, ‖w j‖^10 * ‖7 * Q_j(w)‖^2`,
     with strict equality iff `w 0 = w 1 = w 2 = w 3 = w 4 = w 5`.
  3. **Unconditional Global Classical Dual Smale Conjecture in Degree 7**
     (`degree7_dual_smale_global_polynomial`):
     For EVERY normalized septic polynomial `P : ℂ[X]` (`P.natDegree = 7`, `P(0) = 0`, `P'(0) = 1`):
       - `∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 / 7 ≤ ‖P.eval ζ / ζ‖`, and
       - `(∀ ζ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 7) ↔`
         `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z) ^ 7) / (7 * c)`.
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Normalized Multisymmetric Power Sums, Newton Identities, and Cleared Septic Quotients -/

/-- Normalized multisymmetric power sum `q_{a,b}(w) = (1 / 6) * ∑ j : Fin 6, w j ^ a * conj(w j) ^ b`. -/
noncomputable def qsum6 (w : Fin 6 → ℂ) (a b : ℕ) : ℂ :=
  (1 / 6 : ℂ) * ∑ j : Fin 6, w j ^ a * (starRingEnd ℂ (w j)) ^ b

private lemma qsum6_zero_zero (w : Fin 6 → ℂ) : qsum6 w 0 0 = 1 := by
  unfold qsum6
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma qsum6_conj (w : Fin 6 → ℂ) (a b : ℕ) :
    starRingEnd ℂ (qsum6 w a b) = qsum6 w b a := by
  unfold qsum6
  rw [map_mul, map_div₀, map_one, map_ofNat, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, starRingEnd_self_apply]
  ring

private lemma ofReal_norm_pow_two_eq_mul_conj_deg7 (z : ℂ) :
    ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma qsum6_one_one_eq_sum_norm_sq (w : Fin 6 → ℂ) :
    qsum6 w 1 1 = ((1 / 6 : ℝ) * ∑ j : Fin 6, ‖w j‖ ^ 2 : ℝ) := by
  unfold qsum6
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_one, pow_one, ofReal_norm_pow_two_eq_mul_conj_deg7]

private lemma qsum6_five_five_eq_sum_norm_pow_ten (w : Fin 6 → ℂ) :
    6 * qsum6 w 5 5 = ((∑ j : Fin 6, ‖w j‖ ^ 10 : ℝ) : ℂ) := by
  unfold qsum6
  have h6 : (6 : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6, w j ^ 5 * starRingEnd ℂ (w j) ^ 5) =
      ∑ j : Fin 6, w j ^ 5 * starRingEnd ℂ (w j) ^ 5 := by ring
  rw [h6]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have h10 : ((‖w j‖ : ℂ) ^ 10) = ((‖w j‖ : ℂ) ^ 2) ^ 5 := by ring
  rw [h10, ofReal_norm_pow_two_eq_mul_conj_deg7]
  ring

/-- Cleared homogeneous degree-5 septic numerator `P7 w j = 60 * w j ^ 5 * (7 * Q_j(w))`. -/
noncomputable def P7 (w : Fin 6 → ℂ) (j : Fin 6) : ℂ :=
  360 * w j ^ 5 - 150 * elemSym 6 w 1 * w j ^ 4 + 80 * elemSym 6 w 2 * w j ^ 3 -
    45 * elemSym 6 w 3 * w j ^ 2 + 24 * elemSym 6 w 4 * w j - 10 * elemSym 6 w 5

/-- Exact cleared identity `60 * w j ^ 5 * (7 * Q_j(w)) = P7 w j` for all `j : Fin 6` with `w j ≠ 0`. -/
theorem sixty_mul_pow_five_mul_seven_quotient (w : Fin 6 → ℂ) (j : Fin 6) (hwj : w j ≠ 0) :
    60 * w j ^ 5 * ((7 : ℂ) * dualSmaleQuotient 7 w j) = P7 w j := by
  have hprod0 : (∏ k : Fin 6, (1 - w k * (w j)⁻¹)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [mul_inv_cancel₀ hwj, sub_self]
  have hsum0 := prod_one_sub_eq_sum_elemSym 6 w (w j)⁻¹
  rw [hprod0] at hsum0
  have hvanish :
      1 - elemSym 6 w 1 * (w j)⁻¹ + elemSym 6 w 2 * (w j)⁻¹ ^ 2 -
      elemSym 6 w 3 * (w j)⁻¹ ^ 3 + elemSym 6 w 4 * (w j)⁻¹ ^ 4 -
      elemSym 6 w 5 * (w j)⁻¹ ^ 5 + elemSym 6 w 6 * (w j)⁻¹ ^ 6 = 0 := by
    have h := hsum0.symm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, elemSym_zero_right] at h
    linear_combination h
  have hq : dualSmaleQuotient 7 w j =
      1 - (1 / 2 : ℂ) * elemSym 6 w 1 * (w j)⁻¹ + (1 / 3 : ℂ) * elemSym 6 w 2 * (w j)⁻¹ ^ 2 -
      (1 / 4 : ℂ) * elemSym 6 w 3 * (w j)⁻¹ ^ 3 + (1 / 5 : ℂ) * elemSym 6 w 4 * (w j)⁻¹ ^ 4 -
      (1 / 6 : ℂ) * elemSym 6 w 5 * (w j)⁻¹ ^ 5 + (1 / 7 : ℂ) * elemSym 6 w 6 * (w j)⁻¹ ^ 6 := by
    unfold dualSmaleQuotient
    have hfun : (fun k : Fin 6 => w k / w j) = (fun k : Fin 6 => w k * (w j)⁻¹) := by
      ext k; exact div_eq_mul_inv _ _
    simp only [hfun, elemSym_mul_scale, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      elemSym_zero_right]
    ring
  rw [hq]
  unfold P7
  have hcomb : 60 * w j ^ 5 * ((7 : ℂ) *
      (1 - (1 / 2 : ℂ) * elemSym 6 w 1 * (w j)⁻¹ + (1 / 3 : ℂ) * elemSym 6 w 2 * (w j)⁻¹ ^ 2 -
      (1 / 4 : ℂ) * elemSym 6 w 3 * (w j)⁻¹ ^ 3 + (1 / 5 : ℂ) * elemSym 6 w 4 * (w j)⁻¹ ^ 4 -
      (1 / 6 : ℂ) * elemSym 6 w 5 * (w j)⁻¹ ^ 5 + (1 / 7 : ℂ) * elemSym 6 w 6 * (w j)⁻¹ ^ 6)) -
      (360 * w j ^ 5 - 150 * elemSym 6 w 1 * w j ^ 4 + 80 * elemSym 6 w 2 * w j ^ 3 -
      45 * elemSym 6 w 3 * w j ^ 2 + 24 * elemSym 6 w 4 * w j - 10 * elemSym 6 w 5) =
      60 * w j ^ 5 *
      (1 - elemSym 6 w 1 * (w j)⁻¹ + elemSym 6 w 2 * (w j)⁻¹ ^ 2 -
      elemSym 6 w 3 * (w j)⁻¹ ^ 3 + elemSym 6 w 4 * (w j)⁻¹ ^ 4 -
      elemSym 6 w 5 * (w j)⁻¹ ^ 5 + elemSym 6 w 6 * (w j)⁻¹ ^ 6) := by
    field_simp [hwj]
    ring
  linear_combination hcomb + 60 * w j ^ 5 * hvanish

set_option maxHeartbeats 800000 in
private lemma elemSym6_newton_rec (w : Fin 6 → ℂ) :
    elemSym 6 w 1 = 6 * qsum6 w 1 0 ∧
    2 * elemSym 6 w 2 = elemSym 6 w 1 * (6 * qsum6 w 1 0) - 6 * qsum6 w 2 0 ∧
    3 * elemSym 6 w 3 = elemSym 6 w 2 * (6 * qsum6 w 1 0) - elemSym 6 w 1 * (6 * qsum6 w 2 0) +
      6 * qsum6 w 3 0 ∧
    4 * elemSym 6 w 4 = elemSym 6 w 3 * (6 * qsum6 w 1 0) - elemSym 6 w 2 * (6 * qsum6 w 2 0) +
      elemSym 6 w 1 * (6 * qsum6 w 3 0) - 6 * qsum6 w 4 0 ∧
    5 * elemSym 6 w 5 = elemSym 6 w 4 * (6 * qsum6 w 1 0) - elemSym 6 w 3 * (6 * qsum6 w 2 0) +
      elemSym 6 w 2 * (6 * qsum6 w 3 0) - elemSym 6 w 1 * (6 * qsum6 w 4 0) + 6 * qsum6 w 5 0 := by
  dsimp only [qsum6]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_six, elemSym]
  · simp [Fin.sum_univ_six, elemSym]; ring
  · simp [Fin.sum_univ_six, elemSym]; ring
  · simp [Fin.sum_univ_six, elemSym]; ring
  · simp [Fin.sum_univ_six, elemSym]; ring

private lemma elemSym6_newton (w : Fin 6 → ℂ) :
    elemSym 6 w 1 = 6 * qsum6 w 1 0 ∧
    elemSym 6 w 2 = 18 * qsum6 w 1 0 ^ 2 - 3 * qsum6 w 2 0 ∧
    elemSym 6 w 3 = 36 * qsum6 w 1 0 ^ 3 - 18 * qsum6 w 1 0 * qsum6 w 2 0 + 2 * qsum6 w 3 0 ∧
    elemSym 6 w 4 = 54 * qsum6 w 1 0 ^ 4 - 54 * qsum6 w 1 0 ^ 2 * qsum6 w 2 0 +
      (9 / 2 : ℂ) * qsum6 w 2 0 ^ 2 + 12 * qsum6 w 1 0 * qsum6 w 3 0 - (3 / 2 : ℂ) * qsum6 w 4 0 ∧
    elemSym 6 w 5 = (324 / 5 : ℂ) * qsum6 w 1 0 ^ 5 - 108 * qsum6 w 1 0 ^ 3 * qsum6 w 2 0 +
      27 * qsum6 w 1 0 * qsum6 w 2 0 ^ 2 + 36 * qsum6 w 1 0 ^ 2 * qsum6 w 3 0 -
      6 * qsum6 w 2 0 * qsum6 w 3 0 - 9 * qsum6 w 1 0 * qsum6 w 4 0 + (6 / 5 : ℂ) * qsum6 w 5 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := elemSym6_newton_rec w
  have he1 : elemSym 6 w 1 = 6 * qsum6 w 1 0 := h1
  have he2 : elemSym 6 w 2 = 18 * qsum6 w 1 0 ^ 2 - 3 * qsum6 w 2 0 := by
    rw [he1] at h2; linear_combination h2 / 2
  have he3 : elemSym 6 w 3 = 36 * qsum6 w 1 0 ^ 3 - 18 * qsum6 w 1 0 * qsum6 w 2 0 + 2 * qsum6 w 3 0 := by
    rw [he1, he2] at h3; linear_combination h3 / 3
  have he4 : elemSym 6 w 4 = 54 * qsum6 w 1 0 ^ 4 - 54 * qsum6 w 1 0 ^ 2 * qsum6 w 2 0 +
      (9 / 2 : ℂ) * qsum6 w 2 0 ^ 2 + 12 * qsum6 w 1 0 * qsum6 w 3 0 - (3 / 2 : ℂ) * qsum6 w 4 0 := by
    rw [he1, he2, he3] at h4; linear_combination h4 / 4
  have he5 : elemSym 6 w 5 = (324 / 5 : ℂ) * qsum6 w 1 0 ^ 5 - 108 * qsum6 w 1 0 ^ 3 * qsum6 w 2 0 +
      27 * qsum6 w 1 0 * qsum6 w 2 0 ^ 2 + 36 * qsum6 w 1 0 ^ 2 * qsum6 w 3 0 -
      6 * qsum6 w 2 0 * qsum6 w 3 0 - 9 * qsum6 w 1 0 * qsum6 w 4 0 + (6 / 5 : ℂ) * qsum6 w 5 0 := by
    rw [he1, he2, he3, he4] at h5; linear_combination h5 / 5
  exact ⟨he1, he2, he3, he4, he5⟩

/-! ### Part 2: Pure-Kernel Polynomial Reflection Engine and Soundness Proofs -/

private def n7AbToIdx (a b : ℕ) : Option ℕ :=
  if a == 0 && b == 0 then none else some (a * 6 + b - 1)

private def n7ConjIdx (i : ℕ) : ℕ :=
  let n := i + 1
  (n % 6) * 6 + (n / 6) - 1

private def n7InsertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: n7InsertNat x ys

private def n7MulMon (m1 m2 : List ℕ) : List ℕ := m1.foldr n7InsertNat m2

private def n7ConjMon (m : List ℕ) : List ℕ :=
  m.foldr (fun x acc => n7InsertNat (n7ConjIdx x) acc) []

private def n7MonKey (m : List ℕ) : ℕ :=
  m.foldl (fun acc x => acc * 36 + (x + 1)) 0

private inductive N7MTree
  | leaf
  | node (k : ℕ) (m : List ℕ) (c : ℤ) (l r : N7MTree)

private def n7TreeAdd (k : ℕ) (mon : List ℕ) (val : ℤ) : N7MTree → N7MTree
  | .leaf => .node k mon val .leaf .leaf
  | .node nk nm c l r =>
    if k < nk then .node nk nm c (n7TreeAdd k mon val l) r
    else if nk < k then .node nk nm c l (n7TreeAdd k mon val r)
    else if mon == nm then .node nk nm (c + val) l r
    else .node nk nm c (n7TreeAdd k mon val l) r

private def n7TreeIsZero : N7MTree → Bool
  | .leaf => true
  | .node _ _ c l r => c == 0 && n7TreeIsZero l && n7TreeIsZero r

private structure N7BaseTerm where
  a : ℕ
  b : ℕ
  pm : List ℕ

private structure N7SqTerm where
  a : ℕ
  b : ℕ
  pm : List ℕ
  c : ℤ

private structure N7PairTerm where
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  pm : List ℕ
  c : ℤ

private def n7ZeroMat (d : ℕ) : List (List ℤ) :=
  List.replicate d (List.replicate d 0)

private def n7AddOuter (wt : ℤ) (u : List ℤ) (mat : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (fun ui row =>
    let wui := wt * ui
    List.zipWith (fun uj g => g + wui * uj) u row) u mat

private def n7DenseGram (d : ℕ) (sqs : List (ℤ × List ℤ)) : List (List ℤ) :=
  sqs.foldl (fun mat (wt, u) => n7AddOuter wt u mat) (n7ZeroMat d)

private def n7AddGram (bs : List N7BaseTerm) (rows : List (List ℤ)) (t : N7MTree) : N7MTree :=
  let cbs := bs.map fun s => (s.a, s.b, n7ConjMon s.pm)
  (bs.zip rows).foldl (fun acc (b1, row) =>
    (cbs.zip row).foldl (fun acc2 ((a2, b2, cm2), g) =>
      if g == 0 then acc2
      else
        let base := n7MulMon b1.pm cm2
        let mon := match n7AbToIdx (b1.a + b2) (b1.b + a2) with
          | none => base
          | some idx => n7InsertNat idx base
        n7TreeAdd (n7MonKey mon) mon g acc2) acc) t

private def n7AddSingleSq (wt : ℤ) (ts : List N7SqTerm) (t : N7MTree) : N7MTree :=
  let cts := ts.map fun s => (s.a, s.b, n7ConjMon s.pm, s.c)
  ts.foldl (fun acc t1 =>
    cts.foldl (fun acc2 (a2, b2, cm2, c2) =>
      let base := n7MulMon t1.pm cm2
      let mon := match n7AbToIdx (t1.a + b2) (t1.b + a2) with
        | none => base
        | some idx => n7InsertNat idx base
      n7TreeAdd (n7MonKey mon) mon (wt * t1.c * c2) acc2) acc) t

private def n7AddPairSq (wt : ℤ) (ts : List N7PairTerm) (t : N7MTree) : N7MTree :=
  let cts := ts.map fun s => (s.a1, s.b1, s.a2, s.b2, n7ConjMon s.pm, s.c)
  ts.foldl (fun acc t1 =>
    cts.foldl (fun acc2 (a1', b1', a2', b2', cm2, c2) =>
      let base := n7MulMon t1.pm cm2
      let pa := t1.a1 + b1'; let pb := t1.b1 + a1'
      let qa := t1.a2 + b2'; let qb := t1.b2 + a2'
      let mProd := match n7AbToIdx pa pb with
        | none => base | some idx => n7InsertNat idx base
      let mProd := match n7AbToIdx qa qb with
        | none => mProd | some idx => n7InsertNat idx mProd
      let mDiag := match n7AbToIdx (pa + qa) (pb + qb) with
        | none => base | some idx => n7InsertNat idx base
      let acc3 := n7TreeAdd (n7MonKey mProd) mProd (wt * 36 * t1.c * c2) acc2
      n7TreeAdd (n7MonKey mDiag) mDiag (-(wt * 6 * t1.c * c2)) acc3) acc) t

/-! #### Evaluators and Soundness Lemmas -/

private noncomputable def n7QVar (w : Fin 6 → ℂ) (i : ℕ) : ℂ :=
  qsum6 w ((i + 1) / 6) ((i + 1) % 6)

private lemma n7QVar_abToIdx (w : Fin 6 → ℂ) (a b : ℕ) (ha : a < 6) (hb : b < 6) :
    (match n7AbToIdx a b with
      | none => (1 : ℂ)
      | some idx => n7QVar w idx) = qsum6 w a b := by
  unfold n7AbToIdx
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · subst ha0; subst hb0; simp [qsum6_zero_zero]
    · have hcond : (a == 0 && b == 0) = false := by simp [ha0, hb0]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, n7QVar]
      have h1 : (a * 6 + b - 1 + 1) / 6 = a := by omega
      have h2 : (a * 6 + b - 1 + 1) % 6 = b := by omega
      rw [h1, h2]
  · have hcond : (a == 0 && b == 0) = false := by simp [ha0]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, n7QVar]
    have h1 : (a * 6 + b - 1 + 1) / 6 = a := by omega
    have h2 : (a * 6 + b - 1 + 1) % 6 = b := by omega
    rw [h1, h2]

private lemma n7QVar_conjIdx (w : Fin 6 → ℂ) (i : ℕ) (hi : i < 35) :
    starRingEnd ℂ (n7QVar w i) = n7QVar w (n7ConjIdx i) := by
  unfold n7QVar n7ConjIdx
  rw [qsum6_conj]
  have h1 : (((i + 1) % 6 * 6 + (i + 1) / 6 - 1) + 1) / 6 = (i + 1) % 6 := by omega
  have h2 : (((i + 1) % 6 * 6 + (i + 1) / 6 - 1) + 1) % 6 = (i + 1) / 6 := by omega
  rw [h1, h2]

private noncomputable def n7EvalMon (w : Fin 6 → ℂ) : List ℕ → ℂ
  | [] => 1
  | i :: is => n7QVar w i * n7EvalMon w is

private lemma n7EvalMon_insertNat (w : Fin 6 → ℂ) (x : ℕ) (m : List ℕ) :
    n7EvalMon w (n7InsertNat x m) = n7QVar w x * n7EvalMon w m := by
  induction m with
  | nil => simp [n7InsertNat, n7EvalMon]
  | cons y ys ih =>
    unfold n7InsertNat
    split_ifs
    · rfl
    · simp only [n7EvalMon, ih]; ring

private lemma n7EvalMon_mulMon (w : Fin 6 → ℂ) (m1 m2 : List ℕ) :
    n7EvalMon w (n7MulMon m1 m2) = n7EvalMon w m1 * n7EvalMon w m2 := by
  induction m1 with
  | nil => simp [n7MulMon, n7EvalMon]
  | cons x xs ih =>
    simp only [n7MulMon, List.foldr_cons] at ih ⊢
    rw [n7EvalMon_insertNat, ih, n7EvalMon]
    ring

private lemma n7EvalMon_conjMon (w : Fin 6 → ℂ) (m : List ℕ) (hm : m.all (· < 35) = true) :
    n7EvalMon w (n7ConjMon m) = starRingEnd ℂ (n7EvalMon w m) := by
  induction m with
  | nil => simp [n7ConjMon, n7EvalMon]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [n7ConjMon, List.foldr_cons] at ih ⊢
    rw [n7EvalMon_insertNat, ih hm.2, n7EvalMon, map_mul, n7QVar_conjIdx w x hm.1]

private noncomputable def n7EvalTree (w : Fin 6 → ℂ) : N7MTree → ℂ
  | .leaf => 0
  | .node _ m c l r => (c : ℂ) * n7EvalMon w m + n7EvalTree w l + n7EvalTree w r

private lemma n7EvalTree_treeAdd (w : Fin 6 → ℂ) (k : ℕ) (mon : List ℕ) (val : ℤ) (t : N7MTree) :
    n7EvalTree w (n7TreeAdd k mon val t) = n7EvalTree w t + (val : ℂ) * n7EvalMon w mon := by
  induction t with
  | leaf => simp [n7TreeAdd, n7EvalTree]
  | node nk nm c l r ihl ihr =>
    unfold n7TreeAdd
    split_ifs with h1 h2 h3
    · simp only [n7EvalTree, ihl]; ring
    · simp only [n7EvalTree, ihr]; ring
    · have heq : mon = nm := beq_iff_eq.mp h3
      subst heq
      simp only [n7EvalTree, Int.cast_add]; ring
    · simp only [n7EvalTree, ihl]; ring

private lemma n7EvalTree_eq_zero_of_isZero (w : Fin 6 → ℂ) (t : N7MTree)
    (h : n7TreeIsZero t = true) : n7EvalTree w t = 0 := by
  induction t with
  | leaf => rfl
  | node nk nm c l r ihl ihr =>
    simp only [n7TreeIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hc, hl⟩, hr⟩
    simp [n7EvalTree, hc, ihl hl, ihr hr]

private lemma n7EvalTree_foldl_add {α : Type*} (w : Fin 6 → ℂ)
    (step : N7MTree → α → N7MTree) (val : α → ℂ) (xs : List α)
    (hstep : ∀ t x, x ∈ xs → n7EvalTree w (step t x) = n7EvalTree w t + val x) :
    ∀ t, n7EvalTree w (xs.foldl step t) = n7EvalTree w t + (xs.map val).sum := by
  induction xs with
  | nil => intro t; simp
  | cons x xs ih =>
    intro t
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun t' y hy => hstep t' y (List.mem_cons_of_mem x hy))]
    rw [hstep t x List.mem_cons_self]
    ring

private lemma n7Zip_map_left {α β γ : Type*} (f : α → β) (xs : List α) (ys : List γ) :
    (xs.map f).zip ys = (xs.zip ys).map (fun p => (f p.1, p.2)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

private lemma n7Sum_fin_list_sum {α : Type*} (xs : List α) (f : α → Fin 6 → ℂ) :
    ∑ j : Fin 6, (xs.map fun x => f x j).sum = (xs.map fun x => ∑ j : Fin 6, f x j).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib, ih]

private lemma n7List_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma n7List_sum_mul (xs : List ℂ) (c : ℂ) :
    xs.sum * c = (xs.map (· * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma n7Norm_list_sum_sq (xs : List ℂ) :
    ((‖xs.sum‖ : ℂ) ^ 2) =
      (xs.map fun x => (xs.map fun y => x * starRingEnd ℂ y).sum).sum := by
  rw [ofReal_norm_pow_two_eq_mul_conj_deg7, n7List_sum_mul, map_list_sum]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [n7List_mul_sum, List.map_map]
  rfl

private noncomputable def n7EvalBase (w : Fin 6 → ℂ) (bt : N7BaseTerm) (j : Fin 6) : ℂ :=
  w j ^ bt.a * starRingEnd ℂ (w j) ^ bt.b * n7EvalMon w bt.pm

private lemma n7Avg_evalBase_mul_conj (w : Fin 6 → ℂ) (b1 b2 : N7BaseTerm)
    (ha : b1.a + b2.b < 6) (hb : b1.b + b2.a < 6) (hm2 : b2.pm.all (· < 35) = true) :
    (1 / 6 : ℂ) * ∑ j : Fin 6, n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j) =
      n7EvalMon w (match n7AbToIdx (b1.a + b2.b) (b1.b + b2.a) with
        | none => n7MulMon b1.pm (n7ConjMon b2.pm)
        | some idx => n7InsertNat idx (n7MulMon b1.pm (n7ConjMon b2.pm))) := by
  have hsum : ∑ j : Fin 6, n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j) =
      (∑ j : Fin 6, w j ^ (b1.a + b2.b) * starRingEnd ℂ (w j) ^ (b1.b + b2.a)) *
        (n7EvalMon w b1.pm * starRingEnd ℂ (n7EvalMon w b2.pm)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold n7EvalBase
    simp only [map_mul, map_pow, starRingEnd_self_apply, pow_add]
    ring
  rw [hsum, ← mul_assoc]
  have hq : (1 / 6 : ℂ) * ∑ j : Fin 6, w j ^ (b1.a + b2.b) * starRingEnd ℂ (w j) ^ (b1.b + b2.a) =
      qsum6 w (b1.a + b2.b) (b1.b + b2.a) := rfl
  rw [hq, ← n7QVar_abToIdx w (b1.a + b2.b) (b1.b + b2.a) ha hb]
  rw [← n7EvalMon_conjMon w b2.pm hm2, ← n7EvalMon_mulMon w b1.pm (n7ConjMon b2.pm)]
  cases n7AbToIdx (b1.a + b2.b) (b1.b + b2.a) with
  | none => simp
  | some idx => rw [n7EvalMon_insertNat]

private noncomputable def n7EvalGram (w : Fin 6 → ℂ) (bs : List N7BaseTerm)
    (rows : List (List ℤ)) : ℂ :=
  ((bs.zip rows).map fun (b1, row) =>
    ((bs.zip row).map fun (b2, g) =>
      (g : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
        n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum

private def n7ValidBlock (maxA maxB : ℕ) (bs : List N7BaseTerm) : Bool :=
  maxA + maxB < 6 && bs.all fun b => b.a ≤ maxA && b.b ≤ maxB && b.pm.all (· < 35)

private lemma n7EvalTree_addGram (w : Fin 6 → ℂ) (maxA maxB : ℕ)
    (bs : List N7BaseTerm) (rows : List (List ℤ)) (t : N7MTree)
    (hvalid : n7ValidBlock maxA maxB bs = true) :
    n7EvalTree w (n7AddGram bs rows t) = n7EvalTree w t + n7EvalGram w bs rows := by
  simp only [n7ValidBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨hsum_max, hb_all⟩
  unfold n7AddGram n7EvalGram
  apply n7EvalTree_foldl_add
  intro t1 p1 hp1
  rcases p1 with ⟨b1, row⟩
  have hb1 : b1 ∈ bs := (List.of_mem_zip hp1).1
  have hb1v := hb_all b1 hb1
  dsimp only
  rw [n7Zip_map_left, List.foldl_map]
  apply n7EvalTree_foldl_add
  intro t2 p2 hp2
  rcases p2 with ⟨b2, g⟩
  have hb2 : b2 ∈ bs := (List.of_mem_zip hp2).1
  have hb2v := hb_all b2 hb2
  dsimp only
  split_ifs with hg0
  · have hg : g = 0 := beq_iff_eq.mp hg0
    subst hg; simp
  · rw [n7EvalTree_treeAdd]
    congr 1
    have hm2 : b2.pm.all (· < 35) = true :=
      List.all_eq_true.mpr (fun x hx => decide_eq_true (hb2v.2 x hx))
    have ha : b1.a + b2.b < 6 := by have := hb1v.1.1; have := hb2v.1.2; omega
    have hb : b1.b + b2.a < 6 := by have := hb1v.1.2; have := hb2v.1.1; omega
    rw [n7Avg_evalBase_mul_conj w b1 b2 ha hb hm2]

private noncomputable def n7EvalDenseSqR (w : Fin 6 → ℂ) (bs : List N7BaseTerm) (u : List ℤ) : ℝ :=
  (1 / 6 : ℝ) * ∑ j : Fin 6, ‖((bs.zip u).map fun (b, c) => (c : ℂ) * n7EvalBase w b j).sum‖ ^ 2

private lemma n7EvalDenseSqR_nonneg (w : Fin 6 → ℂ) (bs : List N7BaseTerm) (u : List ℤ) :
    0 ≤ n7EvalDenseSqR w bs u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma n7EvalDenseSqR_cast (w : Fin 6 → ℂ) (bs : List N7BaseTerm) (u : List ℤ) :
    (n7EvalDenseSqR w bs u : ℂ) =
      ((bs.zip u).map fun (b1, c1) =>
        ((bs.zip u).map fun (b2, c2) =>
          (c1 : ℂ) * (c2 : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum := by
  unfold n7EvalDenseSqR
  push_cast
  have h1 : ∑ j : Fin 6, ((‖((bs.zip u).map fun (b, c) => (c : ℂ) * n7EvalBase w b j).sum‖ : ℂ) ^ 2) =
      ((bs.zip u).map fun (b1, c1) =>
        ((bs.zip u).map fun (b2, c2) =>
          ∑ j : Fin 6, (c1 : ℂ) * (c2 : ℂ) *
            (n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum := by
    have hstep : ∀ j : Fin 6,
        ((‖((bs.zip u).map fun (b, c) => (c : ℂ) * n7EvalBase w b j).sum‖ : ℂ) ^ 2) =
        ((bs.zip u).map fun (b1, c1) =>
          ((bs.zip u).map fun (b2, c2) =>
            (c1 : ℂ) * (c2 : ℂ) * (n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum := by
      intro j
      rw [n7Norm_list_sum_sq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p1 _
      rcases p1 with ⟨b1, c1⟩
      simp only [Function.comp_apply]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p2 _
      rcases p2 with ⟨b2, c2⟩
      simp only [Function.comp_apply, map_mul, map_intCast]
      ring
    simp_rw [hstep]
    rw [n7Sum_fin_list_sum]
    congr 1
    apply List.map_congr_left
    intro p1 _
    rw [n7Sum_fin_list_sum]
  rw [h1, n7List_mul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p1 _
  rcases p1 with ⟨b1, c1⟩
  simp only [Function.comp_apply]
  rw [n7List_mul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p2 _
  rcases p2 with ⟨b2, c2⟩
  simp only [Function.comp_apply, ← Finset.mul_sum]
  ring

private lemma n7Sum_zip_zipWith_add (f : N7BaseTerm → ℂ) (wui : ℤ) :
    ∀ (bs : List N7BaseTerm) (u row : List ℤ), u.length = bs.length → row.length = bs.length →
      ((bs.zip (List.zipWith (fun uj g => g + wui * uj) u row)).map fun (b, g) => (g : ℂ) * f b).sum =
      ((bs.zip row).map fun (b, g) => (g : ℂ) * f b).sum +
      (wui : ℂ) * ((bs.zip u).map fun (b, uj) => (uj : ℂ) * f b).sum
  | [], [], [], _, _ => by simp
  | b :: bs, uj :: u, g :: row, hu, hr => by
    simp only [List.length_cons, Nat.succ.injEq] at hu hr
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [n7Sum_zip_zipWith_add f wui bs u row hu hr]
    push_cast
    ring

private lemma n7EvalGram_zeroMat_aux (w : Fin 6 → ℂ) (bs : List N7BaseTerm) :
    ∀ (bs1 : List N7BaseTerm) (n : ℕ),
      ((bs1.zip (List.replicate n (List.replicate bs.length (0 : ℤ)))).map fun (b1, row) =>
        ((bs.zip row).map fun (b2, g) =>
          (g : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum = (0 : ℂ) := by
  intro bs1 n
  have hrow : ∀ (b1 : N7BaseTerm) (bs2 : List N7BaseTerm) (k : ℕ),
      ((bs2.zip (List.replicate k (0 : ℤ))).map fun (b2, g) =>
        (g : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
          n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum = (0 : ℂ) := by
    intro b1 bs2
    induction bs2 with
    | nil => intro k; simp
    | cons b2 bs2 ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
          Int.cast_zero, zero_mul, zero_add]
        exact ih k
  induction bs1 generalizing n with
  | nil => simp
  | cons b1 bs1 ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [hrow, ih n, add_zero]

private lemma n7EvalGram_zeroMat (w : Fin 6 → ℂ) (bs : List N7BaseTerm) :
    n7EvalGram w bs (n7ZeroMat bs.length) = 0 := by
  unfold n7EvalGram n7ZeroMat
  exact n7EvalGram_zeroMat_aux w bs bs bs.length

private lemma n7AddOuter_shape (wt : ℤ) (d : ℕ) (u : List ℤ) (mat : List (List ℤ))
    (hu : u.length = d) (hm : mat.length = d) (hr : ∀ r ∈ mat, r.length = d) :
    (n7AddOuter wt u mat).length = d ∧ ∀ r ∈ n7AddOuter wt u mat, r.length = d := by
  unfold n7AddOuter
  constructor
  · simp [hu, hm]
  · intro r hr_mem
    rw [List.mem_iff_getElem] at hr_mem
    obtain ⟨i, hi, rfl⟩ := hr_mem
    simp only [List.length_zipWith, hu, hm, min_self] at hi
    simp only [List.getElem_zipWith, List.length_zipWith, hu]
    have hri : mat[i].length = d := hr mat[i] (List.getElem_mem _)
    simp [hri]

private lemma n7EvalGram_addOuter_aux (w : Fin 6 → ℂ) (bs : List N7BaseTerm) (wt : ℤ)
    (uFull : List ℤ) (huFull : uFull.length = bs.length) :
    ∀ (bs1 : List N7BaseTerm) (u1 : List ℤ) (mat1 : List (List ℤ)),
      u1.length = bs1.length → mat1.length = bs1.length →
      (∀ r ∈ mat1, r.length = bs.length) →
      ((bs1.zip (List.zipWith (fun ui row =>
          let wui := wt * ui
          List.zipWith (fun uj g => g + wui * uj) uFull row) u1 mat1)).map fun (b1, row) =>
        ((bs.zip row).map fun (b2, g) =>
          (g : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum =
      ((bs1.zip mat1).map fun (b1, row) =>
        ((bs.zip row).map fun (b2, g) =>
          (g : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum +
      (wt : ℂ) * ((bs1.zip u1).map fun (b1, ui) =>
        ((bs.zip uFull).map fun (b2, uj) =>
          (ui : ℂ) * (uj : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum).sum
  | [], [], [], _, _, _ => by simp
  | b1 :: bs1, ui :: u1, row :: mat1, hu1, hm1, hrows => by
    simp only [List.length_cons, Nat.succ.injEq] at hu1 hm1
    have hrow_len : row.length = bs.length := hrows row List.mem_cons_self
    have hmat_len : ∀ r ∈ mat1, r.length = bs.length := fun r hr => hrows r (List.mem_cons_of_mem _ hr)
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [n7EvalGram_addOuter_aux w bs wt uFull huFull bs1 u1 mat1 hu1 hm1 hmat_len]
    rw [n7Sum_zip_zipWith_add
      (fun b2 => (1 / 6 : ℂ) * ∑ j : Fin 6, n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))
      (wt * ui) bs uFull row huFull hrow_len]
    have hterm : ((wt * ui : ℤ) : ℂ) *
        ((bs.zip uFull).map fun (b2, uj) =>
          (uj : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum =
        (wt : ℂ) * ((bs.zip uFull).map fun (b2, uj) =>
          (ui : ℂ) * (uj : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6,
            n7EvalBase w b1 j * starRingEnd ℂ (n7EvalBase w b2 j))).sum := by
      rw [Int.cast_mul, mul_assoc, n7List_mul_sum, List.map_map]
      congr 2
      apply List.map_congr_left
      intro p _
      rcases p with ⟨b2, uj⟩
      simp only [Function.comp_apply]
      ring
    rw [hterm]
    ring

private lemma n7EvalGram_denseGram_fold (w : Fin 6 → ℂ) (bs : List N7BaseTerm)
    (sqs : List (ℤ × List ℤ))
    (hsqs : sqs.all (fun p => p.2.length == bs.length) = true) :
    ∀ (mat : List (List ℤ)), mat.length = bs.length → (∀ r ∈ mat, r.length = bs.length) →
      n7EvalGram w bs (sqs.foldl (fun m (wt, u) => n7AddOuter wt u m) mat) =
      n7EvalGram w bs mat +
      (sqs.map fun (wt, u) => (wt : ℂ) * (n7EvalDenseSqR w bs u : ℂ)).sum := by
  induction sqs with
  | nil => intro mat _ _; simp
  | cons sq sqs ih =>
    rcases sq with ⟨wt, u⟩
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hsqs
    intro mat hm hrows
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hshape := n7AddOuter_shape wt bs.length u mat hsqs.1 hm hrows
    rw [ih hsqs.2 (n7AddOuter wt u mat) hshape.1 hshape.2]
    unfold n7EvalGram n7AddOuter
    rw [n7EvalGram_addOuter_aux w bs wt u hsqs.1 bs u mat hsqs.1 hm hrows]
    rw [← n7EvalDenseSqR_cast w bs u]
    ring

private lemma n7EvalGram_denseGram (w : Fin 6 → ℂ) (bs : List N7BaseTerm)
    (sqs : List (ℤ × List ℤ))
    (hsqs : sqs.all (fun p => p.2.length == bs.length) = true) :
    n7EvalGram w bs (n7DenseGram bs.length sqs) =
      (sqs.map fun (wt, u) => (wt : ℂ) * (n7EvalDenseSqR w bs u : ℂ)).sum := by
  unfold n7DenseGram
  have hm : (n7ZeroMat bs.length).length = bs.length := by simp [n7ZeroMat]
  have hr : ∀ r ∈ n7ZeroMat bs.length, r.length = bs.length := by
    intro r hr; simp only [n7ZeroMat, List.mem_replicate] at hr; rw [hr.2]; simp
  rw [n7EvalGram_denseGram_fold w bs sqs hsqs (n7ZeroMat bs.length) hm hr, n7EvalGram_zeroMat, zero_add]

/-! #### Single-Index Squares Soundness -/

private noncomputable def n7EvalSingleSqR (w : Fin 6 → ℂ) (ts : List N7SqTerm) : ℝ :=
  (1 / 6 : ℝ) * ∑ j : Fin 6,
    ‖(ts.map fun s => (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b * n7EvalMon w s.pm).sum‖ ^ 2

private lemma n7EvalSingleSqR_nonneg (w : Fin 6 → ℂ) (ts : List N7SqTerm) :
    0 ≤ n7EvalSingleSqR w ts :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private def n7ValidSqTerms (ts : List N7SqTerm) : Bool :=
  ts.all fun t1 => t1.pm.all (· < 35) && ts.all fun t2 => t1.a + t2.b < 6 && t1.b + t2.a < 6

private lemma n7EvalTree_addSingleSq (w : Fin 6 → ℂ) (wt : ℤ) (ts : List N7SqTerm) (t : N7MTree)
    (hvalid : n7ValidSqTerms ts = true) :
    n7EvalTree w (n7AddSingleSq wt ts t) = n7EvalTree w t + (wt : ℂ) * (n7EvalSingleSqR w ts : ℂ) := by
  simp only [n7ValidSqTerms, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have hrhs : (wt : ℂ) * (n7EvalSingleSqR w ts : ℂ) =
      (ts.map fun t1 =>
        (ts.map fun t2 =>
          ((wt * t1.c * t2.c : ℤ) : ℂ) *
            ((1 / 6 : ℂ) * ∑ j : Fin 6,
              n7EvalBase w ⟨t1.a, t1.b, t1.pm⟩ j *
                starRingEnd ℂ (n7EvalBase w ⟨t2.a, t2.b, t2.pm⟩ j))).sum).sum := by
    unfold n7EvalSingleSqR
    push_cast
    have h1 : ∑ j : Fin 6,
        ((‖(ts.map fun s => (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b * n7EvalMon w s.pm).sum‖ : ℂ) ^ 2) =
        (ts.map fun t1 =>
          (ts.map fun t2 =>
            ∑ j : Fin 6, (t1.c : ℂ) * (t2.c : ℂ) *
              (n7EvalBase w ⟨t1.a, t1.b, t1.pm⟩ j *
                starRingEnd ℂ (n7EvalBase w ⟨t2.a, t2.b, t2.pm⟩ j))).sum).sum := by
      have hstep : ∀ j : Fin 6,
          ((‖(ts.map fun s => (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b * n7EvalMon w s.pm).sum‖ : ℂ) ^ 2) =
          (ts.map fun t1 =>
            (ts.map fun t2 =>
              (t1.c : ℂ) * (t2.c : ℂ) *
                (n7EvalBase w ⟨t1.a, t1.b, t1.pm⟩ j *
                  starRingEnd ℂ (n7EvalBase w ⟨t2.a, t2.b, t2.pm⟩ j))).sum).sum := by
        intro j
        rw [n7Norm_list_sum_sq, List.map_map]
        congr 1
        apply List.map_congr_left
        intro t1 _
        simp only [Function.comp_apply]
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro t2 _
        simp only [Function.comp_apply, n7EvalBase, map_mul, map_intCast]
        ring
      simp_rw [hstep]
      rw [n7Sum_fin_list_sum]
      congr 1
      apply List.map_congr_left
      intro t1 _
      rw [n7Sum_fin_list_sum]
    rw [h1, ← mul_assoc, n7List_mul_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t1 _
    simp only [Function.comp_apply]
    rw [n7List_mul_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t2 _
    simp only [Function.comp_apply, ← Finset.mul_sum]
    ring
  rw [hrhs]
  unfold n7AddSingleSq
  apply n7EvalTree_foldl_add
  intro acc1 t1 ht1
  rw [List.foldl_map]
  apply n7EvalTree_foldl_add
  intro acc2 t2 ht2
  dsimp only
  rw [n7EvalTree_treeAdd]
  congr 1
  have hv1 := (hvalid t1 ht1).2 t2 ht2
  have hm2 : t2.pm.all (· < 35) = true := List.all_eq_true.mpr (by
    intro x hx; exact decide_eq_true ((hvalid t2 ht2).1 x hx))
  rw [n7Avg_evalBase_mul_conj w ⟨t1.a, t1.b, t1.pm⟩ ⟨t2.a, t2.b, t2.pm⟩ hv1.1 hv1.2 hm2]

/-! #### Distinct-Pair Squares Soundness -/

private noncomputable def n7EvalPairSqR (w : Fin 6 → ℂ) (ts : List N7PairTerm) : ℝ :=
  ∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j,
    ‖(ts.map fun s => (s.c : ℂ) * w j ^ s.a1 * starRingEnd ℂ (w j) ^ s.b1 *
        w l ^ s.a2 * starRingEnd ℂ (w l) ^ s.b2 * n7EvalMon w s.pm).sum‖ ^ 2

private lemma n7EvalPairSqR_nonneg (w : Fin 6 → ℂ) (ts : List N7PairTerm) :
    0 ≤ n7EvalPairSqR w ts :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private def n7ValidPairTerms (ts : List N7PairTerm) : Bool :=
  ts.all fun t1 => t1.pm.all (· < 35) &&
    ts.all fun t2 => t1.a1 + t2.b1 + (t1.a2 + t2.b2) < 6 && t1.b1 + t2.a1 + (t1.b2 + t2.a2) < 6

private lemma n7Sum_erase_mul_eq (f g : Fin 6 → ℂ) :
    ∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j, f j * g l =
      (∑ j : Fin 6, f j) * (∑ l : Fin 6, g l) - ∑ j : Fin 6, f j * g j := by
  have h1 : ∀ j : Fin 6, ∑ l ∈ Finset.univ.erase j, f j * g l =
      f j * (∑ l : Fin 6, g l) - f j * g j := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j), mul_sub]
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma n7Pair_inner_eval (w : Fin 6 → ℂ) (t1 t2 : N7PairTerm)
    (hsa : t1.a1 + t2.b1 + (t1.a2 + t2.b2) < 6)
    (hsb : t1.b1 + t2.a1 + (t1.b2 + t2.a2) < 6)
    (hm2 : t2.pm.all (· < 35) = true) :
    (∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j,
      (w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
        n7EvalMon w t1.pm) *
      starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
        starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm)) =
    let base := n7MulMon t1.pm (n7ConjMon t2.pm)
    let pa := t1.a1 + t2.b1; let pb := t1.b1 + t2.a1
    let qa := t1.a2 + t2.b2; let qb := t1.b2 + t2.a2
    let mProd := match n7AbToIdx pa pb with
      | none => base | some idx => n7InsertNat idx base
    let mProd := match n7AbToIdx qa qb with
      | none => mProd | some idx => n7InsertNat idx mProd
    let mDiag := match n7AbToIdx (pa + qa) (pb + qb) with
      | none => base | some idx => n7InsertNat idx base
    (36 : ℂ) * n7EvalMon w mProd - (6 : ℂ) * n7EvalMon w mDiag := by
  set pa := t1.a1 + t2.b1
  set pb := t1.b1 + t2.a1
  set qa := t1.a2 + t2.b2
  set qb := t1.b2 + t2.a2
  set M := n7EvalMon w t1.pm * starRingEnd ℂ (n7EvalMon w t2.pm)
  have hM : M = n7EvalMon w (n7MulMon t1.pm (n7ConjMon t2.pm)) := by
    rw [n7EvalMon_mulMon, n7EvalMon_conjMon w t2.pm hm2]
  have hsum : (∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j,
      (w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
        n7EvalMon w t1.pm) *
      starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
        starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm)) =
      (∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j,
        (w j ^ pa * starRingEnd ℂ (w j) ^ pb) * (w l ^ qa * starRingEnd ℂ (w l) ^ qb)) * M := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    simp only [map_mul, map_pow, starRingEnd_self_apply, pow_add, pa, pb, qa, qb, M]
    ring
  rw [hsum, n7Sum_erase_mul_eq]
  have hq1 : ∑ j : Fin 6, w j ^ pa * starRingEnd ℂ (w j) ^ pb = 6 * qsum6 w pa pb := by
    unfold qsum6; ring
  have hq2 : ∑ l : Fin 6, w l ^ qa * starRingEnd ℂ (w l) ^ qb = 6 * qsum6 w qa qb := by
    unfold qsum6; ring
  have hqd : ∑ j : Fin 6, (w j ^ pa * starRingEnd ℂ (w j) ^ pb) *
      (w j ^ qa * starRingEnd ℂ (w j) ^ qb) = 6 * qsum6 w (pa + qa) (pb + qb) := by
    unfold qsum6
    have h6 : (6 : ℂ) * ((1 / 6 : ℂ) * ∑ j : Fin 6, w j ^ (pa + qa) * starRingEnd ℂ (w j) ^ (pb + qb)) =
        ∑ j : Fin 6, w j ^ (pa + qa) * starRingEnd ℂ (w j) ^ (pb + qb) := by ring
    rw [h6]
    apply Finset.sum_congr rfl; intro j _
    simp only [pow_add]; ring
  rw [hq1, hq2, hqd, hM]
  have hpv := n7QVar_abToIdx w pa pb (by omega) (by omega)
  have hqv := n7QVar_abToIdx w qa qb (by omega) (by omega)
  have hdv := n7QVar_abToIdx w (pa + qa) (pb + qb) hsa hsb
  rw [← hpv, ← hqv, ← hdv]
  dsimp only
  cases n7AbToIdx pa pb <;> cases n7AbToIdx qa qb <;> cases n7AbToIdx (pa + qa) (pb + qb) <;>
    simp only [n7EvalMon_insertNat] <;> ring

private lemma n7EvalTree_addPairSq (w : Fin 6 → ℂ) (wt : ℤ) (ts : List N7PairTerm) (t : N7MTree)
    (hvalid : n7ValidPairTerms ts = true) :
    n7EvalTree w (n7AddPairSq wt ts t) = n7EvalTree w t + (wt : ℂ) * (n7EvalPairSqR w ts : ℂ) := by
  simp only [n7ValidPairTerms, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have hrhs : (wt : ℂ) * (n7EvalPairSqR w ts : ℂ) =
      (ts.map fun t1 =>
        (ts.map fun t2 =>
          ((wt * t1.c * t2.c : ℤ) : ℂ) *
            (∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j,
              (w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
                n7EvalMon w t1.pm) *
              starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
                starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum).sum := by
    unfold n7EvalPairSqR
    push_cast
    have hstep : ∀ (j l : Fin 6),
        ((‖(ts.map fun s => (s.c : ℂ) * w j ^ s.a1 * starRingEnd ℂ (w j) ^ s.b1 *
            w l ^ s.a2 * starRingEnd ℂ (w l) ^ s.b2 * n7EvalMon w s.pm).sum‖ : ℂ) ^ 2) =
        (ts.map fun t1 =>
          (ts.map fun t2 =>
            (t1.c : ℂ) * (t2.c : ℂ) *
              ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
                n7EvalMon w t1.pm) *
              starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
                starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum).sum := by
      intro j l
      rw [n7Norm_list_sum_sq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t1 _
      simp only [Function.comp_apply]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t2 _
      simp only [Function.comp_apply, map_mul, map_intCast]
      ring
    simp_rw [hstep]
    have hswap : ∀ (s : Finset (Fin 6)) (xs : List N7PairTerm) (f : N7PairTerm → Fin 6 → ℂ),
        ∑ l ∈ s, (xs.map fun x => f x l).sum = (xs.map fun x => ∑ l ∈ s, f x l).sum := by
      intro s xs f
      induction xs with
      | nil => simp
      | cons x xs ih => simp [Finset.sum_add_distrib, ih]
    have hinner : ∀ j : Fin 6,
        ∑ l ∈ Finset.univ.erase j,
          (ts.map fun t1 =>
            (ts.map fun t2 =>
              (t1.c : ℂ) * (t2.c : ℂ) *
                ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
                  n7EvalMon w t1.pm) *
                starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
                  starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum).sum =
        (ts.map fun t1 =>
          (ts.map fun t2 =>
            ∑ l ∈ Finset.univ.erase j,
              (t1.c : ℂ) * (t2.c : ℂ) *
                ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
                  n7EvalMon w t1.pm) *
                starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
                  starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum).sum := by
      intro j
      rw [hswap (Finset.univ.erase j) ts (fun t1 l =>
        (ts.map fun t2 =>
          (t1.c : ℂ) * (t2.c : ℂ) *
            ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
              n7EvalMon w t1.pm) *
            starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
              starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum)]
      congr 1; apply List.map_congr_left; intro t1 _
      exact hswap (Finset.univ.erase j) ts (fun t2 l =>
        (t1.c : ℂ) * (t2.c : ℂ) *
          ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
            n7EvalMon w t1.pm) *
          starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
            starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm)))
    simp_rw [hinner]
    rw [n7Sum_fin_list_sum]
    have houter : (ts.map fun t1 =>
        ∑ j : Fin 6, (ts.map fun t2 =>
          ∑ l ∈ Finset.univ.erase j,
            (t1.c : ℂ) * (t2.c : ℂ) *
              ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
                n7EvalMon w t1.pm) *
              starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
                starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum).sum =
      (ts.map fun t1 =>
        (ts.map fun t2 =>
          ∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j,
            (t1.c : ℂ) * (t2.c : ℂ) *
              ((w j ^ t1.a1 * starRingEnd ℂ (w j) ^ t1.b1 * w l ^ t1.a2 * starRingEnd ℂ (w l) ^ t1.b2 *
                n7EvalMon w t1.pm) *
              starRingEnd ℂ (w j ^ t2.a1 * starRingEnd ℂ (w j) ^ t2.b1 * w l ^ t2.a2 *
                starRingEnd ℂ (w l) ^ t2.b2 * n7EvalMon w t2.pm))).sum).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro t1 _
      rw [n7Sum_fin_list_sum]
    rw [houter, n7List_mul_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t1 _
    simp only [Function.comp_apply]
    rw [n7List_mul_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t2 _
    simp only [Function.comp_apply, ← Finset.mul_sum]
    ring
  rw [hrhs]
  unfold n7AddPairSq
  apply n7EvalTree_foldl_add
  intro acc1 t1 ht1
  rw [List.foldl_map]
  apply n7EvalTree_foldl_add
  intro acc2 t2 ht2
  dsimp only
  rw [n7EvalTree_treeAdd, n7EvalTree_treeAdd]
  have hv1 := (hvalid t1 ht1).2 t2 ht2
  have hm2 : t2.pm.all (· < 35) = true := List.all_eq_true.mpr (by
    intro x hx; exact decide_eq_true ((hvalid t2 ht2).1 x hx))
  rw [n7Pair_inner_eval w t1 t2 hv1.1 hv1.2 hm2]
  dsimp only
  push_cast
  ring

/-! ### Part 3: Exact 311-Square Degree-7 Rational Certificate & Kernel Verification -/

private def n7SeedTree : N7MTree := (.node 1727670 [0, 0, 0, 1, 29] 0 (.node 48300 [0, 0, 8, 23] 0 (.node 4130 [2, 5, 25] 0 (.node 1470 [0, 3, 29] 0 (.node 385 [9, 24] 0 (.node 210 [4, 29] 0 (.node 105 [1, 32] 0 (.node 70 [0, 33] 0 (.node 35 [34] 0 .leaf .leaf) .leaf) (.node 175 [3, 30] 0 (.node 140 [2, 31] 0 .leaf .leaf) .leaf)) (.node 315 [7, 26] 0 (.node 280 [6, 27] 0 (.node 245 [5, 28] 0 .leaf .leaf) .leaf) (.node 350 [8, 25] 0 .leaf .leaf))) (.node 595 [15, 18] 0 (.node 490 [12, 21] 0 (.node 455 [11, 22] 0 (.node 420 [10, 23] 0 .leaf .leaf) .leaf) (.node 560 [14, 19] 0 (.node 525 [13, 20] 0 .leaf .leaf) .leaf)) (.node 1400 [0, 1, 31] 0 (.node 1365 [0, 0, 32] 0 (.node 630 [16, 17] 0 .leaf .leaf) .leaf) (.node 1435 [0, 2, 30] 0 .leaf .leaf)))) (.node 2695 [1, 1, 30] 0 (.node 1750 [0, 11, 21] 0 (.node 1610 [0, 7, 25] 0 (.node 1575 [0, 6, 26] 0 (.node 1540 [0, 5, 27] 0 .leaf .leaf) .leaf) (.node 1680 [0, 9, 23] 0 (.node 1645 [0, 8, 24] 0 .leaf .leaf) .leaf)) (.node 1855 [0, 14, 18] 0 (.node 1820 [0, 13, 19] 0 (.node 1785 [0, 12, 20] 0 .leaf .leaf) .leaf) (.node 1890 [0, 15, 17] 0 .leaf .leaf))) (.node 2940 [1, 8, 23] 0 (.node 2870 [1, 6, 25] 0 (.node 2835 [1, 5, 26] 0 (.node 2730 [1, 2, 29] 0 .leaf .leaf) .leaf) (.node 2905 [1, 7, 24] 0 .leaf .leaf)) (.node 3115 [1, 13, 18] 0 (.node 3080 [1, 12, 19] 0 (.node 3045 [1, 11, 20] 0 .leaf .leaf) .leaf) (.node 3150 [1, 14, 17] 0 .leaf .leaf))))) (.node 9345 [6, 6, 20] 0 (.node 6930 [4, 11, 17] 0 (.node 5425 [3, 5, 24] 0 (.node 4340 [2, 11, 19] 0 (.node 4200 [2, 7, 23] 0 (.node 4165 [2, 6, 24] 0 .leaf .leaf) .leaf) (.node 4410 [2, 13, 17] 0 (.node 4375 [2, 12, 18] 0 .leaf .leaf) .leaf)) (.node 5670 [3, 12, 17] 0 (.node 5635 [3, 11, 18] 0 (.node 5460 [3, 6, 23] 0 .leaf .leaf) .leaf) (.node 6720 [4, 5, 23] 0 .leaf .leaf))) (.node 8155 [5, 9, 18] 0 (.node 8085 [5, 7, 20] 0 (.node 8050 [5, 6, 21] 0 (.node 8015 [5, 5, 22] 0 .leaf .leaf) .leaf) (.node 8120 [5, 8, 19] 0 .leaf .leaf)) (.node 8260 [5, 12, 15] 0 (.node 8225 [5, 11, 16] 0 (.node 8190 [5, 10, 17] 0 .leaf .leaf) .leaf) (.node 8295 [5, 13, 14] 0 .leaf .leaf)))) (.node 12110 [8, 11, 13] 0 (.node 9590 [6, 13, 13] 0 (.node 9450 [6, 9, 17] 0 (.node 9415 [6, 8, 18] 0 (.node 9380 [6, 7, 19] 0 .leaf .leaf) .leaf) (.node 9555 [6, 12, 14] 0 (.node 9520 [6, 11, 15] 0 .leaf .leaf) .leaf)) (.node 10815 [7, 11, 14] 0 (.node 10710 [7, 8, 17] 0 (.node 10675 [7, 7, 18] 0 .leaf .leaf) .leaf) (.node 10850 [7, 12, 13] 0 .leaf .leaf))) (.node 48055 [0, 0, 1, 30] 0 (.node 14700 [10, 11, 11] 0 (.node 13405 [9, 11, 12] 0 (.node 12145 [8, 12, 12] 0 .leaf .leaf) .leaf) (.node 48020 [0, 0, 0, 31] 0 .leaf .leaf)) (.node 48230 [0, 0, 6, 25] 0 (.node 48195 [0, 0, 5, 26] 0 (.node 48090 [0, 0, 2, 29] 0 .leaf .leaf) .leaf) (.node 48265 [0, 0, 7, 24] 0 .leaf .leaf)))))) (.node 101360 [1, 5, 6, 19] 0 (.node 54810 [0, 5, 9, 17] 0 (.node 49770 [0, 1, 13, 17] 0 (.node 49490 [0, 1, 5, 25] 0 (.node 48475 [0, 0, 13, 18] 0 (.node 48440 [0, 0, 12, 19] 0 (.node 48405 [0, 0, 11, 20] 0 .leaf .leaf) .leaf) (.node 49350 [0, 1, 1, 29] 0 (.node 48510 [0, 0, 14, 17] 0 .leaf .leaf) .leaf)) (.node 49700 [0, 1, 11, 19] 0 (.node 49560 [0, 1, 7, 23] 0 (.node 49525 [0, 1, 6, 24] 0 .leaf .leaf) .leaf) (.node 49735 [0, 1, 12, 18] 0 .leaf .leaf))) (.node 52290 [0, 3, 11, 17] 0 (.node 50995 [0, 2, 11, 18] 0 (.node 50820 [0, 2, 6, 23] 0 (.node 50785 [0, 2, 5, 24] 0 .leaf .leaf) .leaf) (.node 52080 [0, 3, 5, 23] 0 (.node 51030 [0, 2, 12, 17] 0 .leaf .leaf) .leaf)) (.node 54740 [0, 5, 7, 19] 0 (.node 54705 [0, 5, 6, 20] 0 (.node 54670 [0, 5, 5, 21] 0 .leaf .leaf) .leaf) (.node 54775 [0, 5, 8, 18] 0 .leaf .leaf)))) (.node 57505 [0, 7, 12, 12] 0 (.node 56070 [0, 6, 8, 17] 0 (.node 54950 [0, 5, 13, 13] 0 (.node 54915 [0, 5, 12, 14] 0 (.node 54880 [0, 5, 11, 15] 0 .leaf .leaf) .leaf) (.node 56035 [0, 6, 7, 18] 0 (.node 56000 [0, 6, 6, 19] 0 .leaf .leaf) .leaf)) (.node 57330 [0, 7, 7, 17] 0 (.node 56210 [0, 6, 12, 13] 0 (.node 56175 [0, 6, 11, 14] 0 .leaf .leaf) .leaf) (.node 57470 [0, 7, 11, 13] 0 .leaf .leaf))) (.node 96355 [1, 1, 11, 18] 0 (.node 96145 [1, 1, 5, 24] 0 (.node 60060 [0, 9, 11, 11] 0 (.node 58765 [0, 8, 11, 12] 0 .leaf .leaf) .leaf) (.node 96180 [1, 1, 6, 23] 0 .leaf .leaf)) (.node 97650 [1, 2, 11, 17] 0 (.node 97440 [1, 2, 5, 23] 0 (.node 96390 [1, 1, 12, 17] 0 .leaf .leaf) .leaf) (.node 101325 [1, 5, 5, 20] 0 .leaf .leaf))))) (.node 194845 [3, 5, 11, 12] 0 (.node 147980 [2, 5, 5, 19] 0 (.node 102690 [1, 6, 7, 17] 0 (.node 101535 [1, 5, 11, 14] 0 (.node 101430 [1, 5, 8, 17] 0 (.node 101395 [1, 5, 7, 18] 0 .leaf .leaf) .leaf) (.node 102655 [1, 6, 6, 18] 0 (.node 101570 [1, 5, 12, 13] 0 .leaf .leaf) .leaf)) (.node 104125 [1, 7, 11, 12] 0 (.node 102865 [1, 6, 12, 12] 0 (.node 102830 [1, 6, 11, 13] 0 .leaf .leaf) .leaf) (.node 105420 [1, 8, 11, 11] 0 .leaf .leaf))) (.node 149310 [2, 6, 6, 17] 0 (.node 148190 [2, 5, 11, 13] 0 (.node 148050 [2, 5, 7, 17] 0 (.node 148015 [2, 5, 6, 18] 0 .leaf .leaf) .leaf) (.node 148225 [2, 5, 12, 12] 0 .leaf .leaf)) (.node 194635 [3, 5, 5, 18] 0 (.node 150780 [2, 7, 11, 11] 0 (.node 149485 [2, 6, 11, 12] 0 .leaf .leaf) .leaf) (.node 194670 [3, 5, 6, 17] 0 .leaf .leaf)))) (.node 289310 [5, 6, 7, 13] 0 (.node 288015 [5, 5, 7, 14] 0 (.node 241500 [4, 5, 11, 11] 0 (.node 241290 [4, 5, 5, 17] 0 (.node 196140 [3, 6, 11, 11] 0 .leaf .leaf) .leaf) (.node 287980 [5, 5, 6, 15] 0 (.node 287945 [5, 5, 5, 16] 0 .leaf .leaf) .leaf)) (.node 288120 [5, 5, 10, 11] 0 (.node 288085 [5, 5, 9, 12] 0 (.node 288050 [5, 5, 8, 13] 0 .leaf .leaf) .leaf) (.node 289275 [5, 6, 6, 14] 0 .leaf .leaf))) (.node 335930 [6, 6, 6, 13] 0 (.node 290605 [5, 7, 7, 12] 0 (.node 289380 [5, 6, 9, 11] 0 (.node 289345 [5, 6, 8, 12] 0 .leaf .leaf) .leaf) (.node 290640 [5, 7, 8, 11] 0 .leaf .leaf)) (.node 337260 [6, 7, 7, 11] 0 (.node 336000 [6, 6, 8, 11] 0 (.node 335965 [6, 6, 7, 12] 0 .leaf .leaf) .leaf) (.node 1727635 [0, 0, 0, 0, 30] 0 .leaf .leaf))))))) (.node 62195490 [0, 0, 0, 1, 11, 17] 0 (.node 1967630 [0, 5, 5, 7, 13] 0 (.node 1735825 [0, 0, 6, 12, 12] 0 (.node 1730400 [0, 0, 2, 5, 23] 0 (.node 1728090 [0, 0, 0, 13, 17] 0 (.node 1727880 [0, 0, 0, 7, 23] 0 (.node 1727845 [0, 0, 0, 6, 24] 0 (.node 1727810 [0, 0, 0, 5, 25] 0 .leaf .leaf) .leaf) (.node 1728055 [0, 0, 0, 12, 18] 0 (.node 1728020 [0, 0, 0, 11, 19] 0 .leaf .leaf) .leaf)) (.node 1729315 [0, 0, 1, 11, 18] 0 (.node 1729140 [0, 0, 1, 6, 23] 0 (.node 1729105 [0, 0, 1, 5, 24] 0 .leaf .leaf) .leaf) (.node 1729350 [0, 0, 1, 12, 17] 0 .leaf .leaf))) (.node 1734495 [0, 0, 5, 11, 14] 0 (.node 1734320 [0, 0, 5, 6, 19] 0 (.node 1734285 [0, 0, 5, 5, 20] 0 (.node 1730610 [0, 0, 2, 11, 17] 0 .leaf .leaf) .leaf) (.node 1734390 [0, 0, 5, 8, 17] 0 (.node 1734355 [0, 0, 5, 7, 18] 0 .leaf .leaf) .leaf)) (.node 1735650 [0, 0, 6, 7, 17] 0 (.node 1735615 [0, 0, 6, 6, 18] 0 (.node 1734530 [0, 0, 5, 12, 13] 0 .leaf .leaf) .leaf) (.node 1735790 [0, 0, 6, 11, 13] 0 .leaf .leaf)))) (.node 1782445 [0, 1, 6, 11, 12] 0 (.node 1780975 [0, 1, 5, 6, 18] 0 (.node 1775760 [0, 1, 1, 5, 23] 0 (.node 1738380 [0, 0, 8, 11, 11] 0 (.node 1737085 [0, 0, 7, 11, 12] 0 .leaf .leaf) .leaf) (.node 1780940 [0, 1, 5, 5, 19] 0 (.node 1775970 [0, 1, 1, 11, 17] 0 .leaf .leaf) .leaf)) (.node 1781185 [0, 1, 5, 12, 12] 0 (.node 1781150 [0, 1, 5, 11, 13] 0 (.node 1781010 [0, 1, 5, 7, 17] 0 .leaf .leaf) .leaf) (.node 1782270 [0, 1, 6, 6, 17] 0 .leaf .leaf))) (.node 1829100 [0, 2, 6, 11, 11] 0 (.node 1827630 [0, 2, 5, 6, 17] 0 (.node 1827595 [0, 2, 5, 5, 18] 0 (.node 1783740 [0, 1, 7, 11, 11] 0 .leaf .leaf) .leaf) (.node 1827805 [0, 2, 5, 11, 12] 0 .leaf .leaf)) (.node 1967560 [0, 5, 5, 5, 15] 0 (.node 1874460 [0, 3, 5, 11, 11] 0 (.node 1874250 [0, 3, 5, 5, 17] 0 .leaf .leaf) .leaf) (.node 1967595 [0, 5, 5, 6, 14] 0 .leaf .leaf))))) (.node 3695160 [1, 6, 6, 6, 11] 0 (.node 3460765 [1, 1, 5, 11, 12] 0 (.node 1970220 [0, 5, 7, 7, 11] 0 (.node 1968890 [0, 5, 6, 6, 13] 0 (.node 1967700 [0, 5, 5, 9, 11] 0 (.node 1967665 [0, 5, 5, 8, 12] 0 .leaf .leaf) .leaf) (.node 1968960 [0, 5, 6, 8, 11] 0 (.node 1968925 [0, 5, 6, 7, 12] 0 .leaf .leaf) .leaf)) (.node 3460555 [1, 1, 5, 5, 18] 0 (.node 2015580 [0, 6, 6, 7, 11] 0 (.node 2015545 [0, 6, 6, 6, 12] 0 .leaf .leaf) .leaf) (.node 3460590 [1, 1, 5, 6, 17] 0 .leaf .leaf))) (.node 3647210 [1, 5, 5, 6, 13] 0 (.node 3507420 [1, 2, 5, 11, 11] 0 (.node 3507210 [1, 2, 5, 5, 17] 0 (.node 3462060 [1, 1, 6, 11, 11] 0 .leaf .leaf) .leaf) (.node 3647175 [1, 5, 5, 5, 14] 0 .leaf .leaf)) (.node 3648505 [1, 5, 6, 6, 12] 0 (.node 3647280 [1, 5, 5, 8, 11] 0 (.node 3647245 [1, 5, 5, 7, 12] 0 .leaf .leaf) .leaf) (.node 3648540 [1, 5, 6, 7, 11] 0 .leaf .leaf)))) (.node 10366965 [5, 5, 6, 6, 8] 0 (.node 7006440 [3, 5, 5, 6, 11] 0 (.node 5326860 [2, 5, 5, 7, 11] 0 (.node 5326825 [2, 5, 5, 6, 12] 0 (.node 5326790 [2, 5, 5, 5, 13] 0 .leaf .leaf) .leaf) (.node 7006405 [3, 5, 5, 5, 12] 0 (.node 5328120 [2, 5, 6, 6, 11] 0 .leaf .leaf) .leaf)) (.node 10365670 [5, 5, 5, 6, 9] 0 (.node 10365635 [5, 5, 5, 5, 10] 0 (.node 8686020 [4, 5, 5, 5, 11] 0 .leaf .leaf) .leaf) (.node 10365705 [5, 5, 5, 7, 8] 0 .leaf .leaf))) (.node 62193985 [0, 0, 0, 0, 5, 24] 0 (.node 12093235 [6, 6, 6, 6, 6] 0 (.node 10413620 [5, 6, 6, 6, 7] 0 (.node 10367000 [5, 5, 6, 7, 7] 0 .leaf .leaf) .leaf) (.node 62193810 [0, 0, 0, 0, 0, 29] 0 .leaf .leaf)) (.node 62194230 [0, 0, 0, 0, 12, 17] 0 (.node 62194195 [0, 0, 0, 0, 11, 18] 0 (.node 62194020 [0, 0, 0, 0, 6, 23] 0 .leaf .leaf) .leaf) (.node 62195280 [0, 0, 0, 1, 5, 23] 0 .leaf .leaf)))))) (.node 191764195 [2, 5, 5, 5, 6, 6] 0 (.node 63926730 [0, 1, 1, 5, 5, 17] 0 (.node 62247325 [0, 0, 1, 5, 11, 12] 0 (.node 62201790 [0, 0, 0, 6, 6, 17] 0 (.node 62200530 [0, 0, 0, 5, 7, 17] 0 (.node 62200495 [0, 0, 0, 5, 6, 18] 0 (.node 62200460 [0, 0, 0, 5, 5, 19] 0 .leaf .leaf) .leaf) (.node 62200705 [0, 0, 0, 5, 12, 12] 0 (.node 62200670 [0, 0, 0, 5, 11, 13] 0 .leaf .leaf) .leaf)) (.node 62247115 [0, 0, 1, 5, 5, 18] 0 (.node 62203260 [0, 0, 0, 7, 11, 11] 0 (.node 62201965 [0, 0, 0, 6, 11, 12] 0 .leaf .leaf) .leaf) (.node 62247150 [0, 0, 1, 5, 6, 17] 0 .leaf .leaf))) (.node 62433805 [0, 0, 5, 5, 7, 12] 0 (.node 62293980 [0, 0, 2, 5, 11, 11] 0 (.node 62293770 [0, 0, 2, 5, 5, 17] 0 (.node 62248620 [0, 0, 1, 6, 11, 11] 0 .leaf .leaf) .leaf) (.node 62433770 [0, 0, 5, 5, 6, 13] 0 (.node 62433735 [0, 0, 5, 5, 5, 14] 0 .leaf .leaf) .leaf)) (.node 62435100 [0, 0, 5, 6, 7, 11] 0 (.node 62435065 [0, 0, 5, 6, 6, 12] 0 (.node 62433840 [0, 0, 5, 5, 8, 11] 0 .leaf .leaf) .leaf) (.node 62481720 [0, 0, 6, 6, 6, 11] 0 .leaf .leaf)))) (.node 70831880 [0, 5, 5, 5, 7, 7] 0 (.node 65792965 [0, 2, 5, 5, 5, 12] 0 (.node 64113385 [0, 1, 5, 5, 6, 12] 0 (.node 64113350 [0, 1, 5, 5, 5, 13] 0 (.node 63926940 [0, 1, 1, 5, 11, 11] 0 .leaf .leaf) .leaf) (.node 64114680 [0, 1, 5, 6, 6, 11] 0 (.node 64113420 [0, 1, 5, 5, 7, 11] 0 .leaf .leaf) .leaf)) (.node 70831810 [0, 5, 5, 5, 5, 9] 0 (.node 67472580 [0, 3, 5, 5, 5, 11] 0 (.node 65793000 [0, 2, 5, 5, 6, 11] 0 .leaf .leaf) .leaf) (.node 70831845 [0, 5, 5, 5, 6, 8] 0 .leaf .leaf))) (.node 126259140 [1, 2, 5, 5, 5, 11] 0 (.node 124579525 [1, 1, 5, 5, 5, 12] 0 (.node 70879795 [0, 5, 6, 6, 6, 6] 0 (.node 70833140 [0, 5, 5, 6, 6, 7] 0 .leaf .leaf) .leaf) (.node 124579560 [1, 1, 5, 5, 6, 11] 0 .leaf .leaf)) (.node 131299315 [1, 5, 5, 6, 6, 6] 0 (.node 131298020 [1, 5, 5, 5, 6, 7] 0 (.node 131297985 [1, 5, 5, 5, 5, 8] 0 .leaf .leaf) .leaf) (.node 191764160 [2, 5, 5, 5, 5, 7] 0 .leaf .leaf))))) (.node 2301361860 [0, 1, 1, 5, 5, 5, 11] 0 (.node 2239216070 [0, 0, 0, 5, 5, 5, 13] 0 (.node 2238982830 [0, 0, 0, 0, 5, 6, 17] 0 (.node 2238976320 [0, 0, 0, 0, 0, 5, 23] 0 (.node 312696510 [4, 5, 5, 5, 5, 5] 0 (.node 252230335 [3, 5, 5, 5, 5, 6] 0 .leaf .leaf) .leaf) (.node 2238982795 [0, 0, 0, 0, 5, 5, 18] 0 (.node 2238976530 [0, 0, 0, 0, 0, 11, 17] 0 .leaf .leaf) .leaf)) (.node 2239029450 [0, 0, 0, 1, 5, 5, 17] 0 (.node 2238984300 [0, 0, 0, 0, 6, 11, 11] 0 (.node 2238983005 [0, 0, 0, 0, 5, 11, 12] 0 .leaf .leaf) .leaf) (.node 2239029660 [0, 0, 0, 1, 5, 11, 11] 0 .leaf .leaf))) (.node 2240895720 [0, 0, 1, 5, 5, 6, 11] 0 (.node 2239217400 [0, 0, 0, 5, 6, 6, 11] 0 (.node 2239216140 [0, 0, 0, 5, 5, 7, 11] 0 (.node 2239216105 [0, 0, 0, 5, 5, 6, 12] 0 .leaf .leaf) .leaf) (.node 2240895685 [0, 0, 1, 5, 5, 5, 12] 0 .leaf .leaf)) (.node 2247614180 [0, 0, 5, 5, 5, 6, 7] 0 (.node 2247614145 [0, 0, 5, 5, 5, 5, 8] 0 (.node 2242575300 [0, 0, 2, 5, 5, 5, 11] 0 .leaf .leaf) .leaf) (.node 2247615475 [0, 0, 5, 5, 6, 6, 6] 0 .leaf .leaf)))) (.node 80605059780 [0, 0, 0, 1, 5, 5, 5, 11] 0 (.node 4545328830 [1, 2, 5, 5, 5, 5, 5] 0 (.node 2368546495 [0, 2, 5, 5, 5, 5, 6] 0 (.node 2308080355 [0, 1, 5, 5, 5, 6, 6] 0 (.node 2308080320 [0, 1, 5, 5, 5, 5, 7] 0 .leaf .leaf) .leaf) (.node 4484862655 [1, 1, 5, 5, 5, 5, 6] 0 (.node 2429012670 [0, 3, 5, 5, 5, 5, 5] 0 .leaf .leaf) .leaf)) (.node 80603380165 [0, 0, 0, 0, 5, 5, 5, 12] 0 (.node 80603147100 [0, 0, 0, 0, 0, 5, 11, 11] 0 (.node 80603146890 [0, 0, 0, 0, 0, 5, 5, 17] 0 .leaf .leaf) .leaf) (.node 80603380200 [0, 0, 0, 0, 5, 5, 6, 11] 0 .leaf .leaf))) (.node 82849026750 [0, 1, 1, 5, 5, 5, 5, 5] 0 (.node 80672244415 [0, 0, 1, 5, 5, 5, 5, 6] 0 (.node 80611778275 [0, 0, 0, 5, 5, 5, 6, 6] 0 (.node 80611778240 [0, 0, 0, 5, 5, 5, 5, 7] 0 .leaf .leaf) .leaf) (.node 80732710590 [0, 0, 2, 5, 5, 5, 5, 5] 0 .leaf .leaf)) (.node 2901782151870 [0, 0, 0, 1, 5, 5, 5, 5, 5] 0 (.node 2901721685695 [0, 0, 0, 0, 5, 5, 5, 5, 6] 0 (.node 2901713287620 [0, 0, 0, 0, 0, 5, 5, 5, 11] 0 .leaf .leaf) .leaf) (.node 104461678354110 [0, 0, 0, 0, 0, 5, 5, 5, 5, 5] 0 .leaf .leaf))))))))

private def n7Basis_s50 : List N7BaseTerm := [⟨0, 0, [5, 5, 5, 5, 5]⟩, ⟨0, 0, [5, 5, 5, 11]⟩, ⟨0, 0, [5, 5, 17]⟩, ⟨0, 0, [5, 11, 11]⟩, ⟨0, 0, [5, 23]⟩, ⟨0, 0, [11, 17]⟩, ⟨0, 0, [29]⟩, ⟨1, 0, [5, 5, 5, 5]⟩, ⟨1, 0, [5, 5, 11]⟩, ⟨1, 0, [5, 17]⟩, ⟨1, 0, [11, 11]⟩, ⟨1, 0, [23]⟩, ⟨2, 0, [5, 5, 5]⟩, ⟨2, 0, [5, 11]⟩, ⟨2, 0, [17]⟩, ⟨3, 0, [5, 5]⟩, ⟨3, 0, [11]⟩, ⟨4, 0, [5]⟩, ⟨5, 0, []⟩]
private def n7Dense_s50 : List (ℤ × List ℤ) := [
  (18482598511200, [153289, -253502, 434502, -125063, -384463, 48436, 163359, -441498, 422357, -250842, -19937, 62771, 494014, 60433, -15052, -667679, 17960, 458476, -157561])
]

private def n7Basis_s41 : List N7BaseTerm := [⟨0, 0, [0, 5, 5, 5, 5]⟩, ⟨0, 0, [0, 5, 5, 11]⟩, ⟨0, 0, [0, 5, 17]⟩, ⟨0, 0, [0, 11, 11]⟩, ⟨0, 0, [0, 23]⟩, ⟨0, 0, [5, 5, 5, 6]⟩, ⟨0, 0, [5, 5, 12]⟩, ⟨0, 0, [5, 6, 11]⟩, ⟨0, 0, [5, 18]⟩, ⟨0, 0, [6, 17]⟩, ⟨0, 0, [11, 12]⟩, ⟨0, 0, [24]⟩, ⟨0, 1, [5, 5, 5, 5]⟩, ⟨0, 1, [5, 5, 11]⟩, ⟨0, 1, [5, 17]⟩, ⟨0, 1, [11, 11]⟩, ⟨0, 1, [23]⟩, ⟨1, 0, [0, 5, 5, 5]⟩, ⟨1, 0, [0, 5, 11]⟩, ⟨1, 0, [0, 17]⟩, ⟨1, 0, [5, 5, 6]⟩, ⟨1, 0, [5, 12]⟩, ⟨1, 0, [6, 11]⟩, ⟨1, 0, [18]⟩, ⟨1, 1, [5, 5, 5]⟩, ⟨1, 1, [5, 11]⟩, ⟨1, 1, [17]⟩, ⟨2, 0, [0, 5, 5]⟩, ⟨2, 0, [0, 11]⟩, ⟨2, 0, [5, 6]⟩, ⟨2, 0, [12]⟩, ⟨2, 1, [5, 5]⟩, ⟨2, 1, [11]⟩, ⟨3, 0, [0, 5]⟩, ⟨3, 0, [6]⟩, ⟨3, 1, [5]⟩, ⟨4, 0, [0]⟩, ⟨4, 1, []⟩]
private def n7Dense_s41 : List (ℤ × List ℤ) := [
  (18482598511200, [12035, -9854, -13017, -3777, 42284, -10895, -9226, 5161, 280, 30334, -15151, -22568, 10066, 10416, 2033, 21012, -36522, -7468, 19966, 2661, 63, -1134, -20005, -3942, 1972, -14249, -17095, -18675, 6350, -40906, 25060, 37843, 339, -26836, 31958, 7884, -162, 3765]),
  (18482598511200, [-58448, -7909, 57300, 23648, -21376, -56112, -32887, 45538, -68418, 34872, -18744, 98733, 50824, 37677, -36326, -29234, 3936, -32591, 49673, -36331, -22212, 37130, 24714, -12947, 17782, -32408, -70257, 35416, -80680, -5430, -23854, 107379, 17455, 75539, -15933, -36418, -12068, -7033]),
  (18482598511200, [4767, 38054, 134622, -15014, -52860, -44995, 2710, -86475, 71899, 148877, -56743, -116851, 112015, -68879, -130594, 7991, 67963, 11221, -19525, -52142, -86786, 866, -7214, 31312, -11937, 32901, -12529, 43997, 58375, 80421, 19087, 47654, -4975, -136030, -72139, -80735, 34742, 106949]),
  (18482598511200, [-496527, 774140, -369759, -25257, 56704, -113969, -9617, 135586, -51454, -55494, 80862, 2045, 626925, -1100385, 593768, 103247, -152310, 702296, -540807, 148009, 28866, 113633, -49470, -74514, -560955, 238850, -6416, -557884, 74935, -76982, -55572, 603578, -19088, 424836, 56653, -455233, -216448, 223208])
]

private def n7Basis_s32 : List N7BaseTerm := [⟨0, 0, [0, 0, 5, 5, 5]⟩, ⟨0, 0, [0, 0, 5, 11]⟩, ⟨0, 0, [0, 0, 17]⟩, ⟨0, 0, [0, 5, 5, 6]⟩, ⟨0, 0, [0, 5, 12]⟩, ⟨0, 0, [0, 6, 11]⟩, ⟨0, 0, [0, 18]⟩, ⟨0, 0, [1, 5, 5, 5]⟩, ⟨0, 0, [1, 5, 11]⟩, ⟨0, 0, [1, 17]⟩, ⟨0, 0, [5, 5, 7]⟩, ⟨0, 0, [5, 6, 6]⟩, ⟨0, 0, [5, 13]⟩, ⟨0, 0, [6, 12]⟩, ⟨0, 0, [7, 11]⟩, ⟨0, 0, [19]⟩, ⟨0, 1, [0, 5, 5, 5]⟩, ⟨0, 1, [0, 5, 11]⟩, ⟨0, 1, [0, 17]⟩, ⟨0, 1, [5, 5, 6]⟩, ⟨0, 1, [5, 12]⟩, ⟨0, 1, [6, 11]⟩, ⟨0, 1, [18]⟩, ⟨0, 2, [5, 5, 5]⟩, ⟨0, 2, [5, 11]⟩, ⟨0, 2, [17]⟩, ⟨1, 0, [0, 0, 5, 5]⟩, ⟨1, 0, [0, 0, 11]⟩, ⟨1, 0, [0, 5, 6]⟩, ⟨1, 0, [0, 12]⟩, ⟨1, 0, [1, 5, 5]⟩, ⟨1, 0, [1, 11]⟩, ⟨1, 0, [5, 7]⟩, ⟨1, 0, [6, 6]⟩, ⟨1, 0, [13]⟩, ⟨1, 1, [0, 5, 5]⟩, ⟨1, 1, [0, 11]⟩, ⟨1, 1, [5, 6]⟩, ⟨1, 1, [12]⟩, ⟨1, 2, [5, 5]⟩, ⟨1, 2, [11]⟩, ⟨2, 0, [0, 0, 5]⟩, ⟨2, 0, [0, 6]⟩, ⟨2, 0, [1, 5]⟩, ⟨2, 0, [7]⟩, ⟨2, 1, [0, 5]⟩, ⟨2, 1, [6]⟩, ⟨2, 2, [5]⟩, ⟨3, 0, [0, 0]⟩, ⟨3, 0, [1]⟩, ⟨3, 1, [0]⟩, ⟨3, 2, []⟩]
private def n7Dense_s32 : List (ℤ × List ℤ) := [
  (18482598511200, [10731, 6630, 4308, 2071, -1528, 1502, -11368, -5990, -8672, 16415, -64, -13458, 4975, -15953, 2507, 7273, 24, -12631, -7365, 20978, 636, 558, 129, -6254, 13310, -4708, 2620, -13407, -4047, 16019, 11804, -10568, -18232, 1095, 10175, 5714, -3808, -4413, 2637, -14848, 7420, 15577, -11053, -12457, 8207, 15325, -4569, 2723, -539, 3174, -6328, -2277]),
  (18482598511200, [-28404, -7276, 22957, 23706, 7991, 13747, -4112, -3183, 22736, -11447, 19085, -40862, -207, 7481, -15153, -139, -24204, 14725, -3405, 19684, -253, 10277, -26115, -4205, 9208, -4867, -20196, -6162, 14368, 7541, -7375, 1378, -6712, 3676, -4328, 493, -2858, -6513, 4443, 17669, -10734, 6803, -2453, 13498, -4919, 1479, 8551, 2293, 11003, -13023, -7704, 2017]),
  (18482598511200, [14244, 48286, 41312, -19335, -452, 1668, -1464, -22098, -39887, 1401, -2845, -48763, 12256, -43580, 54731, 2172, 69500, 12760, -25461, -28266, -2935, 35562, -54841, 28605, -28128, 1553, -18331, -11564, 7045, 62313, -2386, 16633, -33033, -16388, -8495, 16983, -79886, 52379, 7509, 4296, -23490, -62048, 84998, 18056, -43347, -36335, -1530, 18866, -16185, 20958, -700, 37687]),
  (18482598511200, [-44926, -4991, 43350, 46902, 48107, 34482, -52236, -13344, -63728, -46066, 11462, -6772, 36659, 11531, -29317, 46472, 33456, -9779, 9167, -62123, -28728, 1020, 31520, 9863, 30972, -19985, -61192, -20445, -52067, -34117, 12803, 43043, 56526, -32917, 66904, 77628, 56934, -59406, -54967, -28597, -2839, -6740, 53239, 12498, -19893, 52024, -64623, 24118, -34738, 36307, -20425, -12026]),
  (18482598511200, [-45558, 46288, -98895, -35561, -49887, -23916, -9649, -83743, 103558, 17640, 5508, -66252, 62460, 12468, 39443, 70672, -53859, -25239, 97863, 20408, 270, -20162, 32772, 82289, -76884, -26440, 25701, -62158, 36015, -8780, 63607, 4131, -31752, 14055, 40159, 59645, 64545, 61618, -90099, -4636, -11128, -48205, 44324, -12624, -42906, 26163, -21610, -71623, 43304, -43099, 29527, -39768]),
  (18482598511200, [-2573, 27213, 21859, -33104, 5671, -67506, -108842, -21917, -64033, 24245, 84215, 20723, 137737, -6652, -18051, 5493, -47086, 113755, -51712, -90481, 152777, 5599, -45731, 13075, -80963, 71615, 110855, -95856, 2067, 45612, 1340, 52812, -23610, 22134, -135830, -43716, 109690, -158357, 43012, -29900, -5667, -54514, 7922, -11568, 14598, 82637, 82588, 28705, 7010, -7847, 27721, -117164]),
  (18482598511200, [34033, -105542, 44017, -87155, 12457, 35552, -136807, -98366, 86169, -3410, -77003, 84990, 177785, -6263, 50658, -49364, 29980, 171566, -146439, -23138, -35179, 5244, 78761, -149975, 34551, 36317, -155958, 218028, -89029, 46394, 287723, -119256, 31750, -3543, -86608, 24501, -94321, -35992, -29343, 240583, -9798, -55830, 62025, -138463, -11988, 107609, 9607, -357408, 93345, 1015, -179483, 281001]),
  (18482598511200, [819831, -832489, 139818, -102040, -3781, 71193, -27434, -324171, 304164, -65835, 9042, 26218, 87586, -2796, -18308, -30112, -884401, 1000087, -229898, 22537, -25764, -30173, 27885, 800044, -903476, 226616, -942383, 301596, 11887, 67230, 446720, -87099, 3338, 16590, -25379, 768576, -192349, -2348, -48748, -761545, 259908, 842288, -45651, -500810, -5917, -748242, -2705, 674544, -568400, 310139, 585559, -411142])
]

private def n7SparseSqs : List (ℤ × List N7SqTerm) := [
  (49064441846802286200, [⟨0, 0, [5, 5, 5, 5, 5], 1⟩, ⟨1, 0, [5, 5, 5, 5], 1⟩, ⟨5, 0, [], -2⟩]),
  (28951271686133258400, [⟨0, 0, [5, 5, 5, 5, 5], 1⟩, ⟨1, 0, [5, 5, 11], -1⟩]),
  (15570354305601925830, [⟨0, 0, [5, 5, 5, 5, 5], 1⟩, ⟨1, 0, [5, 17], -1⟩]),
  (428060531921626830, [⟨0, 0, [5, 5, 5, 5, 5], 1⟩, ⟨2, 0, [17], 1⟩, ⟨5, 0, [], -2⟩]),
  (6186233515538276100, [⟨0, 0, [5, 5, 5, 11], 1⟩, ⟨0, 0, [5, 5, 17], 1⟩, ⟨5, 0, [], -2⟩]),
  (325501692360313980, [⟨0, 0, [5, 5, 5, 11], 1⟩, ⟨1, 0, [5, 5, 11], -1⟩]),
  (12639787056846900000, [⟨0, 0, [5, 5, 17], 1⟩, ⟨0, 0, [5, 23], 1⟩, ⟨5, 0, [], -2⟩]),
  (27774469386357637800, [⟨0, 0, [5, 5, 17], 1⟩, ⟨1, 0, [5, 17], -1⟩]),
  (3957813039607006380, [⟨0, 0, [5, 11, 11], 1⟩, ⟨1, 0, [11, 11], 1⟩, ⟨5, 0, [], -2⟩]),
  (13398734559907937970, [⟨0, 0, [5, 23], 1⟩, ⟨0, 0, [11, 17], 1⟩, ⟨5, 0, [], -2⟩]),
  (9216522228340327110, [⟨0, 0, [5, 23], 1⟩, ⟨1, 0, [5, 5, 5, 5], -1⟩]),
  (3728633217153210000, [⟨0, 0, [5, 23], 1⟩, ⟨1, 0, [23], -1⟩]),
  (12085306765861941660, [⟨0, 0, [5, 23], 1⟩, ⟨2, 0, [5, 5, 5], -1⟩]),
  (9525391726913420370, [⟨0, 0, [11, 17], 1⟩, ⟨1, 0, [5, 5, 5, 5], 1⟩, ⟨5, 0, [], -2⟩]),
  (2731339925386624800, [⟨0, 0, [11, 17], 1⟩, ⟨2, 0, [5, 11], -1⟩]),
  (11444962251515979780, [⟨0, 0, [11, 17], 1⟩, ⟨2, 0, [17], -1⟩]),
  (5641601638929459360, [⟨0, 0, [11, 17], 1⟩, ⟨3, 0, [5, 5], -1⟩]),
  (13745755118342511300, [⟨0, 0, [29], 1⟩, ⟨1, 0, [5, 17], -1⟩]),
  (6367241546724060780, [⟨0, 0, [29], 1⟩, ⟨1, 0, [11, 11], 1⟩, ⟨5, 0, [], -2⟩]),
  (8746992889285465320, [⟨0, 0, [29], 1⟩, ⟨2, 0, [5, 5, 5], 1⟩, ⟨5, 0, [], -2⟩]),
  (1848943707264914400, [⟨1, 0, [5, 5, 5, 5], 1⟩, ⟨1, 0, [23], 1⟩, ⟨5, 0, [], -2⟩]),
  (9844830027384724800, [⟨1, 0, [5, 5, 5, 5], 1⟩, ⟨2, 0, [17], -1⟩]),
  (14974564348577217600, [⟨1, 0, [5, 17], 1⟩, ⟨2, 0, [5, 5, 5], 1⟩, ⟨5, 0, [], -2⟩]),
  (21926038604383826850, [⟨1, 0, [11, 11], 1⟩, ⟨2, 0, [5, 11], -1⟩]),
  (9123670582592679660, [⟨1, 0, [23], 1⟩, ⟨2, 0, [5, 5, 5], -1⟩]),
  (1981131251817016800, [⟨1, 0, [23], 1⟩, ⟨2, 0, [17], -1⟩]),
  (53846659719140902740, [⟨0, 0, [5, 5, 5, 5, 5], 1⟩, ⟨5, 0, [], -1⟩]),
  (141349052881701409920, [⟨0, 0, [5, 5, 5, 11], 1⟩, ⟨5, 0, [], -1⟩]),
  (101260298130857186100, [⟨0, 0, [5, 5, 17], 1⟩, ⟨5, 0, [], -1⟩]),
  (143902975049992993620, [⟨0, 0, [5, 11, 11], 1⟩, ⟨5, 0, [], -1⟩]),
  (96791804261489683260, [⟨0, 0, [5, 23], 1⟩, ⟨5, 0, [], -1⟩]),
  (105118757986946577720, [⟨0, 0, [11, 17], 1⟩, ⟨5, 0, [], -1⟩]),
  (119000798535247962600, [⟨0, 0, [29], 1⟩, ⟨5, 0, [], -1⟩]),
  (68360658552894327120, [⟨1, 0, [5, 5, 5, 5], 1⟩, ⟨5, 0, [], -1⟩]),
  (118584014711106427620, [⟨1, 0, [5, 5, 11], 1⟩, ⟨5, 0, [], -1⟩]),
  (75795644930720707470, [⟨1, 0, [5, 17], 1⟩, ⟨5, 0, [], -1⟩]),
  (115609694898885105990, [⟨1, 0, [11, 11], 1⟩, ⟨5, 0, [], -1⟩]),
  (131178409330772179140, [⟨1, 0, [23], 1⟩, ⟨5, 0, [], -1⟩]),
  (102930253503282695760, [⟨2, 0, [5, 5, 5], 1⟩, ⟨5, 0, [], -1⟩]),
  (123203409559829548350, [⟨2, 0, [5, 11], 1⟩, ⟨5, 0, [], -1⟩]),
  (124161804026960651790, [⟨2, 0, [17], 1⟩, ⟨5, 0, [], -1⟩]),
  (142219186450670540640, [⟨3, 0, [5, 5], 1⟩, ⟨5, 0, [], -1⟩]),
  (147860788089600000000, [⟨3, 0, [11], 1⟩, ⟨5, 0, [], -1⟩]),
  (147860788089600000000, [⟨4, 0, [5], 1⟩, ⟨5, 0, [], -1⟩]),
  (25667970832824333030, [⟨0, 0, [0, 5, 5, 5, 5], 1⟩, ⟨0, 0, [0, 5, 17], 1⟩, ⟨4, 1, [], -2⟩]),
  (12219012219140920800, [⟨0, 0, [0, 5, 5, 5, 5], 1⟩, ⟨0, 0, [0, 11, 11], -1⟩]),
  (10322021893090732710, [⟨0, 0, [0, 5, 5, 5, 5], 1⟩, ⟨0, 0, [0, 23], 1⟩, ⟨4, 1, [], -2⟩]),
  (24750032879493718320, [⟨0, 0, [0, 5, 5, 5, 5], 1⟩, ⟨0, 0, [6, 17], 1⟩, ⟨4, 1, [], -2⟩]),
  (29234773009202376060, [⟨0, 0, [0, 5, 5, 5, 5], 1⟩, ⟨1, 0, [18], -1⟩]),
  (8538198075655870020, [⟨0, 0, [0, 5, 5, 11], 1⟩, ⟨1, 0, [0, 5, 11], -1⟩]),
  (12388054065124356000, [⟨0, 0, [0, 5, 17], 1⟩, ⟨0, 0, [0, 11, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (27194596806380563920, [⟨0, 0, [0, 5, 17], 1⟩, ⟨0, 0, [5, 5, 5, 6], -1⟩]),
  (1724870023459228800, [⟨0, 0, [0, 5, 17], 1⟩, ⟨0, 0, [5, 18], -1⟩]),
  (26259792993752804520, [⟨0, 0, [0, 5, 17], 1⟩, ⟨0, 0, [6, 17], -1⟩]),
  (39548264112275424210, [⟨0, 0, [0, 5, 17], 1⟩, ⟨0, 1, [5, 5, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (6051295165559436000, [⟨0, 0, [0, 11, 11], 1⟩, ⟨0, 0, [0, 23], -1⟩]),
  (26702484732172527540, [⟨0, 0, [0, 11, 11], 1⟩, ⟨0, 0, [5, 5, 5, 6], -1⟩]),
  (18467775642255111540, [⟨0, 0, [0, 11, 11], 1⟩, ⟨0, 0, [5, 18], -1⟩]),
  (4838830542358545600, [⟨0, 0, [0, 11, 11], 1⟩, ⟨0, 0, [6, 17], -1⟩]),
  (22826307495265867650, [⟨0, 0, [0, 11, 11], 1⟩, ⟨0, 0, [11, 12], 1⟩, ⟨4, 1, [], -2⟩]),
  (30572196266898217830, [⟨0, 0, [0, 11, 11], 1⟩, ⟨1, 1, [5, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (8223742515827686770, [⟨0, 0, [0, 23], 1⟩, ⟨0, 0, [6, 17], -1⟩]),
  (1615613967577482060, [⟨0, 0, [0, 23], 1⟩, ⟨1, 0, [5, 12], 1⟩, ⟨4, 1, [], -2⟩]),
  (82450871958463200, [⟨0, 0, [0, 23], 1⟩, ⟨1, 1, [5, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (32720481576990999690, [⟨0, 0, [5, 5, 5, 6], 1⟩, ⟨0, 0, [5, 18], 1⟩, ⟨4, 1, [], -2⟩]),
  (17890745115642444570, [⟨0, 0, [5, 5, 5, 6], 1⟩, ⟨0, 0, [6, 17], 1⟩, ⟨4, 1, [], -2⟩]),
  (19988930289862800000, [⟨0, 0, [5, 5, 5, 6], 1⟩, ⟨0, 0, [11, 12], 1⟩, ⟨4, 1, [], -2⟩]),
  (13793008790953224000, [⟨0, 0, [5, 5, 5, 6], 1⟩, ⟨0, 1, [5, 5, 5, 5], -1⟩]),
  (2845043958178761300, [⟨0, 0, [5, 5, 12], 1⟩, ⟨0, 0, [5, 6, 11], -1⟩]),
  (10785502251004312230, [⟨0, 0, [5, 5, 12], 1⟩, ⟨1, 0, [5, 12], -1⟩]),
  (2973101498431245150, [⟨0, 0, [5, 6, 11], 1⟩, ⟨1, 0, [6, 11], -1⟩]),
  (907994617059722400, [⟨0, 0, [5, 18], 1⟩, ⟨0, 0, [6, 17], 1⟩, ⟨4, 1, [], -2⟩]),
  (5029115054897520000, [⟨0, 0, [5, 18], 1⟩, ⟨0, 0, [11, 12], 1⟩, ⟨4, 1, [], -2⟩]),
  (6212777628751790400, [⟨0, 0, [5, 18], 1⟩, ⟨0, 1, [23], 1⟩, ⟨4, 1, [], -2⟩]),
  (1048064989876851600, [⟨0, 0, [5, 18], 1⟩, ⟨1, 0, [18], -1⟩]),
  (29754310821159229350, [⟨0, 0, [5, 18], 1⟩, ⟨2, 0, [5, 6], -1⟩]),
  (3321932878213509600, [⟨0, 0, [6, 17], 1⟩, ⟨0, 1, [5, 5, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (1719778067569393200, [⟨0, 0, [6, 17], 1⟩, ⟨3, 0, [6], -1⟩]),
  (4955184660852720000, [⟨0, 0, [11, 12], 1⟩, ⟨0, 1, [23], 1⟩, ⟨4, 1, [], -2⟩]),
  (35072939479821662250, [⟨0, 0, [11, 12], 1⟩, ⟨1, 0, [0, 5, 5, 5], -1⟩]),
  (19577334540377746200, [⟨0, 0, [11, 12], 1⟩, ⟨1, 1, [5, 11], -1⟩]),
  (2138381199950306400, [⟨0, 0, [11, 12], 1⟩, ⟨2, 0, [12], -1⟩]),
  (21246324599157817980, [⟨0, 0, [24], 1⟩, ⟨1, 0, [0, 5, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (14383896924499585530, [⟨0, 0, [24], 1⟩, ⟨1, 0, [5, 12], -1⟩]),
  (4241698800121678350, [⟨0, 0, [24], 1⟩, ⟨1, 0, [6, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (45609871076589983385, [⟨0, 1, [5, 5, 5, 5], 1⟩, ⟨2, 1, [5, 5], -1⟩]),
  (33166386217634432970, [⟨0, 1, [5, 5, 11], 1⟩, ⟨1, 0, [0, 5, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (12205770430576184160, [⟨0, 1, [5, 17], 1⟩, ⟨1, 0, [0, 17], 1⟩, ⟨4, 1, [], -2⟩]),
  (5772044305915517970, [⟨0, 1, [5, 17], 1⟩, ⟨3, 0, [6], 1⟩, ⟨4, 1, [], -2⟩]),
  (247553870836956000, [⟨0, 1, [11, 11], 1⟩, ⟨3, 0, [6], 1⟩, ⟨4, 1, [], -2⟩]),
  (5692249871231906460, [⟨0, 1, [23], 1⟩, ⟨1, 0, [0, 5, 5, 5], 1⟩, ⟨4, 1, [], -2⟩]),
  (897447214175997600, [⟨0, 1, [23], 1⟩, ⟨1, 0, [18], 1⟩, ⟨4, 1, [], -2⟩]),
  (1061012050133947200, [⟨0, 1, [23], 1⟩, ⟨3, 0, [6], 1⟩, ⟨4, 1, [], -2⟩]),
  (3713459003775514800, [⟨1, 0, [0, 5, 5, 5], 1⟩, ⟨2, 1, [5, 5], 1⟩, ⟨4, 1, [], -2⟩]),
  (1799485186897709100, [⟨1, 0, [0, 5, 11], 1⟩, ⟨1, 0, [5, 12], -1⟩]),
  (18393706771440417960, [⟨1, 0, [0, 17], 1⟩, ⟨1, 0, [5, 5, 6], -1⟩]),
  (4323116756966702400, [⟨1, 0, [0, 17], 1⟩, ⟨2, 0, [12], -1⟩]),
  (12567152454977540640, [⟨1, 0, [5, 5, 6], 1⟩, ⟨3, 0, [6], -1⟩]),
  (8796115066126896000, [⟨1, 0, [5, 12], 1⟩, ⟨1, 0, [6, 11], 1⟩, ⟨4, 1, [], -2⟩]),
  (3919150815795631200, [⟨1, 0, [6, 11], 1⟩, ⟨3, 0, [6], -1⟩]),
  (7884584111885364000, [⟨1, 0, [18], 1⟩, ⟨1, 1, [5, 5, 5], 1⟩, ⟨4, 1, [], -2⟩]),
  (2424695133487305600, [⟨1, 0, [18], 1⟩, ⟨1, 1, [17], 1⟩, ⟨4, 1, [], -2⟩]),
  (1306008134699158800, [⟨1, 0, [18], 1⟩, ⟨3, 0, [6], 1⟩, ⟨4, 1, [], -2⟩]),
  (2863765975998993390, [⟨3, 0, [0, 5], 1⟩, ⟨3, 0, [6], -1⟩]),
  (5256843068281390995, [⟨3, 1, [5], 1⟩, ⟨4, 0, [0], -1⟩]),
  (45666977255847919080, [⟨0, 0, [0, 5, 5, 5, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (139322590013944129980, [⟨0, 0, [0, 5, 5, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (15077239255783289520, [⟨0, 0, [0, 5, 17], 1⟩, ⟨4, 1, [], -1⟩]),
  (13794831960825017040, [⟨0, 0, [0, 11, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (121565663675586199260, [⟨0, 0, [0, 23], 1⟩, ⟨4, 1, [], -1⟩]),
  (9570540777597440280, [⟨0, 0, [5, 5, 5, 6], 1⟩, ⟨4, 1, [], -1⟩]),
  (134230241880416926470, [⟨0, 0, [5, 5, 12], 1⟩, ⟨4, 1, [], -1⟩]),
  (142042642632989993550, [⟨0, 0, [5, 6, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (51995397735149546220, [⟨0, 0, [5, 18], 1⟩, ⟨4, 1, [], -1⟩]),
  (59947938479682175020, [⟨0, 0, [6, 17], 1⟩, ⟨4, 1, [], -1⟩]),
  (38272595368571377500, [⟨0, 0, [11, 12], 1⟩, ⟨4, 1, [], -1⟩]),
  (107988867765820918140, [⟨0, 0, [24], 1⟩, ⟨4, 1, [], -1⟩]),
  (88457908222056792615, [⟨0, 1, [5, 5, 5, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (71824204881476633220, [⟨0, 1, [5, 5, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (129882973353108297870, [⟨0, 1, [5, 17], 1⟩, ⟨4, 1, [], -1⟩]),
  (147613234218763044000, [⟨0, 1, [11, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (129042116664453638340, [⟨0, 1, [23], 1⟩, ⟨4, 1, [], -1⟩]),
  (103382139734770916490, [⟨1, 0, [0, 5, 5, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (83110394010254169930, [⟨1, 0, [0, 5, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (112938194130616695480, [⟨1, 0, [0, 17], 1⟩, ⟨4, 1, [], -1⟩]),
  (116899928863182041400, [⟨1, 0, [5, 5, 6], 1⟩, ⟨4, 1, [], -1⟩]),
  (110480174693494015080, [⟨1, 0, [5, 12], 1⟩, ⟨4, 1, [], -1⟩]),
  (127930721909124549300, [⟨1, 0, [6, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (105065215496272946340, [⟨1, 0, [18], 1⟩, ⟨4, 1, [], -1⟩]),
  (139976203977714636000, [⟨1, 1, [5, 5, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (97628806410365572770, [⟨1, 1, [5, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (145436092956112694400, [⟨1, 1, [17], 1⟩, ⟨4, 1, [], -1⟩]),
  (147860788089600000000, [⟨2, 0, [0, 5, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (147860788089600000000, [⟨2, 0, [0, 11], 1⟩, ⟨4, 1, [], -1⟩]),
  (118106477268440770650, [⟨2, 0, [5, 6], 1⟩, ⟨4, 1, [], -1⟩]),
  (141399290132682991200, [⟨2, 0, [12], 1⟩, ⟨4, 1, [], -1⟩]),
  (98537458009234501815, [⟨2, 1, [5, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (147860788089600000000, [⟨2, 1, [11], 1⟩, ⟨4, 1, [], -1⟩]),
  (144997022113601006610, [⟨3, 0, [0, 5], 1⟩, ⟨4, 1, [], -1⟩]),
  (118404322413672861600, [⟨3, 0, [6], 1⟩, ⟨4, 1, [], -1⟩]),
  (142603945021318609005, [⟨3, 1, [5], 1⟩, ⟨4, 1, [], -1⟩]),
  (142603945021318609005, [⟨4, 0, [0], 1⟩, ⟨4, 1, [], -1⟩]),
  (33127895210914131000, [⟨0, 0, [0, 0, 5, 5, 5], 1⟩, ⟨1, 0, [0, 0, 5, 5], -1⟩]),
  (8877085854952151670, [⟨0, 0, [0, 0, 5, 5, 5], 1⟩, ⟨1, 0, [6, 6], -1⟩]),
  (24196207851695983110, [⟨0, 0, [0, 0, 5, 5, 5], 1⟩, ⟨2, 1, [0, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (36285956324006517960, [⟨0, 0, [0, 0, 5, 5, 5], 1⟩, ⟨2, 1, [6], 1⟩, ⟨3, 2, [], -2⟩]),
  (23347431453734365440, [⟨0, 0, [0, 0, 5, 11], 1⟩, ⟨0, 0, [0, 5, 5, 6], -1⟩]),
  (26127910638403070220, [⟨0, 0, [0, 0, 5, 11], 1⟩, ⟨0, 0, [0, 6, 11], -1⟩]),
  (31530832512545908800, [⟨0, 0, [0, 0, 5, 11], 1⟩, ⟨0, 0, [0, 18], 1⟩, ⟨3, 2, [], -2⟩]),
  (6521885647405006740, [⟨0, 0, [0, 0, 5, 11], 1⟩, ⟨1, 0, [1, 11], -1⟩]),
  (9461931331515506610, [⟨0, 0, [0, 0, 17], 1⟩, ⟨0, 0, [5, 6, 6], -1⟩]),
  (6002759861869024800, [⟨0, 0, [0, 0, 17], 1⟩, ⟨0, 0, [6, 12], -1⟩]),
  (21106816525646704200, [⟨0, 0, [0, 0, 17], 1⟩, ⟨0, 1, [0, 17], 1⟩, ⟨3, 2, [], -2⟩]),
  (25856455812934010790, [⟨0, 0, [0, 5, 5, 6], 1⟩, ⟨0, 0, [0, 6, 11], 1⟩, ⟨3, 2, [], -2⟩]),
  (33036327068620150620, [⟨0, 0, [0, 5, 5, 6], 1⟩, ⟨1, 0, [1, 11], 1⟩, ⟨3, 2, [], -2⟩]),
  (32062368360022627560, [⟨0, 0, [0, 5, 5, 6], 1⟩, ⟨2, 1, [0, 5], -1⟩]),
  (24803055774532252170, [⟨0, 0, [0, 5, 12], 1⟩, ⟨0, 0, [1, 17], -1⟩]),
  (14604320935200859200, [⟨0, 0, [0, 5, 12], 1⟩, ⟨0, 0, [5, 5, 7], -1⟩]),
  (15835539235024447200, [⟨0, 0, [0, 5, 12], 1⟩, ⟨0, 0, [5, 13], 1⟩, ⟨3, 2, [], -2⟩]),
  (3091103705407132800, [⟨0, 0, [0, 5, 12], 1⟩, ⟨0, 0, [6, 12], -1⟩]),
  (5030048917157762310, [⟨0, 0, [0, 5, 12], 1⟩, ⟨0, 1, [0, 5, 5, 5], -1⟩]),
  (22856440894078264650, [⟨0, 0, [0, 5, 12], 1⟩, ⟨1, 0, [1, 5, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (12748612596880845600, [⟨0, 0, [0, 5, 12], 1⟩, ⟨2, 0, [7], 1⟩, ⟨3, 2, [], -2⟩]),
  (7019081361194953830, [⟨0, 0, [0, 5, 12], 1⟩, ⟨2, 1, [0, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (18529440610738734150, [⟨0, 0, [0, 6, 11], 1⟩, ⟨0, 0, [0, 18], 1⟩, ⟨3, 2, [], -2⟩]),
  (29336772949084259040, [⟨0, 0, [0, 6, 11], 1⟩, ⟨0, 1, [0, 5, 5, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (32269822940151937830, [⟨0, 0, [0, 6, 11], 1⟩, ⟨1, 0, [1, 11], -1⟩]),
  (11163911426178517530, [⟨0, 0, [0, 6, 11], 1⟩, ⟨1, 1, [5, 6], -1⟩]),
  (6952654529753637600, [⟨0, 0, [0, 18], 1⟩, ⟨0, 0, [1, 5, 5, 5], -1⟩]),
  (483929876818749600, [⟨0, 0, [0, 18], 1⟩, ⟨0, 0, [1, 17], -1⟩]),
  (9383245612166016000, [⟨0, 0, [0, 18], 1⟩, ⟨0, 0, [7, 11], -1⟩]),
  (1058258142955778400, [⟨0, 0, [0, 18], 1⟩, ⟨1, 0, [0, 12], -1⟩]),
  (1797944267809011120, [⟨0, 0, [0, 18], 1⟩, ⟨1, 0, [13], 1⟩, ⟨3, 2, [], -2⟩]),
  (33379663452892947690, [⟨0, 0, [0, 18], 1⟩, ⟨1, 1, [0, 5, 5], -1⟩]),
  (416120338955815980, [⟨0, 0, [0, 18], 1⟩, ⟨1, 1, [12], -1⟩]),
  (26752465832567821770, [⟨0, 0, [1, 5, 5, 5], 1⟩, ⟨0, 0, [1, 5, 11], 1⟩, ⟨3, 2, [], -2⟩]),
  (245077418195331210, [⟨0, 0, [1, 5, 5, 5], 1⟩, ⟨0, 0, [1, 17], -1⟩]),
  (38576818129253633370, [⟨0, 0, [1, 5, 5, 5], 1⟩, ⟨0, 0, [5, 5, 7], -1⟩]),
  (9313896068043357210, [⟨0, 0, [1, 5, 5, 5], 1⟩, ⟨0, 0, [5, 6, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (2247964526523211200, [⟨0, 0, [1, 5, 5, 5], 1⟩, ⟨0, 0, [7, 11], -1⟩]),
  (15355971251454340800, [⟨0, 0, [1, 5, 11], 1⟩, ⟨0, 0, [5, 13], 1⟩, ⟨3, 2, [], -2⟩]),
  (8374883721951336600, [⟨0, 0, [1, 5, 11], 1⟩, ⟨0, 0, [6, 12], 1⟩, ⟨3, 2, [], -2⟩]),
  (24106189702674937590, [⟨0, 0, [1, 5, 11], 1⟩, ⟨0, 1, [0, 17], -1⟩]),
  (14575820768296588800, [⟨0, 0, [1, 5, 11], 1⟩, ⟨0, 1, [18], 1⟩, ⟨3, 2, [], -2⟩]),
  (20297428183827411180, [⟨0, 0, [1, 5, 11], 1⟩, ⟨0, 2, [5, 11], -1⟩]),
  (2168156666151849600, [⟨0, 0, [1, 17], 1⟩, ⟨0, 0, [5, 5, 7], 1⟩, ⟨3, 2, [], -2⟩]),
  (10037880768834208800, [⟨0, 0, [1, 17], 1⟩, ⟨0, 0, [5, 6, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (817762571128044000, [⟨0, 0, [1, 17], 1⟩, ⟨0, 0, [7, 11], -1⟩]),
  (14477528487005056980, [⟨0, 0, [1, 17], 1⟩, ⟨3, 0, [1], 1⟩, ⟨3, 2, [], -2⟩]),
  (16565121328655556000, [⟨0, 0, [5, 5, 7], 1⟩, ⟨0, 0, [5, 6, 6], -1⟩]),
  (36012299162947348530, [⟨0, 0, [5, 5, 7], 1⟩, ⟨0, 0, [7, 11], 1⟩, ⟨3, 2, [], -2⟩]),
  (15517342819055628000, [⟨0, 0, [5, 5, 7], 1⟩, ⟨0, 2, [5, 11], 1⟩, ⟨3, 2, [], -2⟩]),
  (12046609515310198440, [⟨0, 0, [5, 5, 7], 1⟩, ⟨1, 1, [12], 1⟩, ⟨3, 2, [], -2⟩]),
  (10908802728235877460, [⟨0, 0, [5, 6, 6], 1⟩, ⟨0, 1, [5, 5, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (15850624172623802850, [⟨0, 0, [5, 6, 6], 1⟩, ⟨1, 0, [1, 11], -1⟩]),
  (410553960729285600, [⟨0, 0, [5, 6, 6], 1⟩, ⟨1, 0, [6, 6], -1⟩]),
  (3615418059972854400, [⟨0, 0, [5, 6, 6], 1⟩, ⟨2, 1, [6], -1⟩]),
  (28391829746052497190, [⟨0, 0, [5, 6, 6], 1⟩, ⟨2, 2, [5], 1⟩, ⟨3, 2, [], -2⟩]),
  (34292397436661848080, [⟨0, 0, [5, 13], 1⟩, ⟨0, 0, [6, 12], -1⟩]),
  (4913537416243483920, [⟨0, 0, [5, 13], 1⟩, ⟨0, 1, [18], -1⟩]),
  (1619205007770698400, [⟨0, 0, [5, 13], 1⟩, ⟨0, 2, [17], -1⟩]),
  (16246204091344800, [⟨0, 0, [5, 13], 1⟩, ⟨1, 1, [0, 11], -1⟩]),
  (6733712783864621580, [⟨0, 0, [6, 12], 1⟩, ⟨0, 1, [18], 1⟩, ⟨3, 2, [], -2⟩]),
  (1992479567302893600, [⟨0, 0, [6, 12], 1⟩, ⟨0, 2, [17], 1⟩, ⟨3, 2, [], -2⟩]),
  (29900689242918393900, [⟨0, 0, [6, 12], 1⟩, ⟨2, 0, [7], 1⟩, ⟨3, 2, [], -2⟩]),
  (15085158182540765370, [⟨0, 0, [7, 11], 1⟩, ⟨0, 1, [0, 5, 5, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (12231062873370223200, [⟨0, 0, [7, 11], 1⟩, ⟨1, 0, [13], -1⟩]),
  (31533109308624600300, [⟨0, 0, [7, 11], 1⟩, ⟨2, 1, [6], -1⟩]),
  (14683169767905956010, [⟨0, 0, [19], 1⟩, ⟨0, 1, [0, 17], -1⟩]),
  (11216675245437095610, [⟨0, 0, [19], 1⟩, ⟨0, 1, [5, 5, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (20833788350408263200, [⟨0, 1, [0, 5, 5, 5], 1⟩, ⟨1, 0, [13], -1⟩]),
  (48778156502842582710, [⟨0, 1, [0, 5, 5, 5], 1⟩, ⟨2, 0, [1, 5], -1⟩]),
  (4903710608344817430, [⟨0, 1, [0, 5, 11], 1⟩, ⟨2, 0, [7], -1⟩]),
  (6148787698353975930, [⟨0, 1, [5, 5, 6], 1⟩, ⟨1, 0, [6, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (52130169100839600, [⟨0, 1, [6, 11], 1⟩, ⟨1, 0, [1, 11], -1⟩]),
  (2037651038064266400, [⟨0, 1, [18], 1⟩, ⟨1, 0, [13], 1⟩, ⟨3, 2, [], -2⟩]),
  (14909413188825237600, [⟨0, 2, [5, 5, 5], 1⟩, ⟨1, 0, [13], 1⟩, ⟨3, 2, [], -2⟩]),
  (30328866434183062920, [⟨0, 2, [17], 1⟩, ⟨1, 0, [0, 5, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (1491120600088082400, [⟨0, 2, [17], 1⟩, ⟨1, 0, [0, 12], 1⟩, ⟨3, 2, [], -2⟩]),
  (1430682502956458400, [⟨0, 2, [17], 1⟩, ⟨1, 0, [13], -1⟩]),
  (17899506053764294770, [⟨0, 2, [17], 1⟩, ⟨2, 0, [1, 5], -1⟩]),
  (4420653984995701530, [⟨1, 0, [0, 0, 5, 5], 1⟩, ⟨1, 0, [0, 5, 6], -1⟩]),
  (1260685368194282940, [⟨1, 0, [0, 0, 5, 5], 1⟩, ⟨1, 0, [6, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (3640719330290183190, [⟨1, 0, [0, 0, 5, 5], 1⟩, ⟨1, 0, [13], 1⟩, ⟨3, 2, [], -2⟩]),
  (29097515295049357140, [⟨1, 0, [0, 0, 11], 1⟩, ⟨1, 0, [1, 5, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (41987501470436174130, [⟨1, 0, [0, 0, 11], 1⟩, ⟨1, 1, [12], -1⟩]),
  (14516665804716989190, [⟨1, 0, [0, 5, 6], 1⟩, ⟨1, 0, [13], -1⟩]),
  (16792566778889879190, [⟨1, 0, [0, 5, 6], 1⟩, ⟨2, 1, [0, 5], -1⟩]),
  (11486827054201484040, [⟨1, 0, [0, 12], 1⟩, ⟨1, 0, [5, 7], -1⟩]),
  (35449611412046591280, [⟨1, 0, [0, 12], 1⟩, ⟨1, 0, [13], 1⟩, ⟨3, 2, [], -2⟩]),
  (3355016729548557600, [⟨1, 0, [0, 12], 1⟩, ⟨1, 1, [12], -1⟩]),
  (48001361955643200, [⟨1, 0, [1, 11], 1⟩, ⟨1, 0, [6, 6], -1⟩]),
  (6144373531661839200, [⟨1, 0, [1, 11], 1⟩, ⟨1, 2, [11], 1⟩, ⟨3, 2, [], -2⟩]),
  (2332947514477708800, [⟨1, 0, [1, 11], 1⟩, ⟨2, 1, [6], 1⟩, ⟨3, 2, [], -2⟩]),
  (1396384960985841600, [⟨1, 0, [6, 6], 1⟩, ⟨1, 1, [12], 1⟩, ⟨3, 2, [], -2⟩]),
  (315886091154919200, [⟨1, 0, [6, 6], 1⟩, ⟨2, 1, [6], -1⟩]),
  (661048618351579200, [⟨1, 0, [13], 1⟩, ⟨1, 1, [12], 1⟩, ⟨3, 2, [], -2⟩]),
  (9067775379477598800, [⟨1, 0, [13], 1⟩, ⟨2, 1, [0, 5], -1⟩]),
  (2256133835065161600, [⟨1, 0, [13], 1⟩, ⟨2, 1, [6], 1⟩, ⟨3, 2, [], -2⟩]),
  (50075781134160037845, [⟨1, 1, [0, 5, 5], 1⟩, ⟨2, 0, [0, 0, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (14670562743326093940, [⟨1, 1, [0, 11], 1⟩, ⟨2, 0, [1, 5], 1⟩, ⟨3, 2, [], -2⟩]),
  (24518425752085218240, [⟨1, 1, [5, 6], 1⟩, ⟨2, 0, [0, 6], 1⟩, ⟨3, 2, [], -2⟩]),
  (975992096982427200, [⟨1, 1, [12], 1⟩, ⟨2, 0, [7], -1⟩]),
  (4186765705085920875, [⟨1, 2, [5, 5], 1⟩, ⟨3, 0, [0, 0], 1⟩, ⟨3, 2, [], -2⟩]),
  (9324521378247334890, [⟨1, 2, [11], 1⟩, ⟨3, 0, [1], -1⟩]),
  (45373642848031216260, [⟨0, 0, [0, 0, 5, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (60332727837511648800, [⟨0, 0, [0, 0, 5, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (111289280370568764390, [⟨0, 0, [0, 0, 17], 1⟩, ⟨3, 2, [], -1⟩]),
  (33558205394288845590, [⟨0, 0, [0, 5, 5, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (41872584670123482240, [⟨0, 0, [0, 5, 12], 1⟩, ⟨3, 2, [], -1⟩]),
  (4576473712109470440, [⟨0, 0, [0, 6, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (44328698744963400660, [⟨0, 0, [0, 18], 1⟩, ⟨3, 2, [], -1⟩]),
  (63771911585263007640, [⟨0, 0, [1, 5, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (38398028628827563260, [⟨0, 0, [1, 5, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (94827396526934507640, [⟨0, 0, [1, 17], 1⟩, ⟨3, 2, [], -1⟩]),
  (12370119533024926860, [⟨0, 0, [5, 5, 7], 1⟩, ⟨3, 2, [], -1⟩]),
  (43304729924937053880, [⟨0, 0, [5, 6, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (75827891538353836800, [⟨0, 0, [5, 13], 1⟩, ⟨3, 2, [], -1⟩]),
  (57472761769624748640, [⟨0, 0, [6, 12], 1⟩, ⟨3, 2, [], -1⟩]),
  (40550185852299791400, [⟨0, 0, [7, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (121960943076256948380, [⟨0, 0, [19], 1⟩, ⟨3, 2, [], -1⟩]),
  (28796863187566367370, [⟨0, 1, [0, 5, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (142957077481255182570, [⟨0, 1, [0, 5, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (87964612093372402200, [⟨0, 1, [0, 17], 1⟩, ⟨3, 2, [], -1⟩]),
  (119586522417573051000, [⟨0, 1, [5, 5, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (147860788089600000000, [⟨0, 1, [5, 12], 1⟩, ⟨3, 2, [], -1⟩]),
  (147808657920499160400, [⟨0, 1, [6, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (119600066083131039300, [⟨0, 1, [18], 1⟩, ⟨3, 2, [], -1⟩]),
  (132951374900774762400, [⟨0, 2, [5, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (112046017086716960820, [⟨0, 2, [5, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (93098927923534509510, [⟨0, 2, [17], 1⟩, ⟨3, 2, [], -1⟩]),
  (105410834195205701340, [⟨1, 0, [0, 0, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (76775771324114468730, [⟨1, 0, [0, 0, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (81802035086814367170, [⟨1, 0, [0, 5, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (95019954150759506280, [⟨1, 0, [0, 12], 1⟩, ⟨3, 2, [], -1⟩]),
  (95906831900472378210, [⟨1, 0, [1, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (51604675683603071160, [⟨1, 0, [1, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (136373961035398515960, [⟨1, 0, [5, 7], 1⟩, ⟨3, 2, [], -1⟩]),
  (128564958194411823060, [⟨1, 0, [6, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (29028291488218436820, [⟨1, 0, [13], 1⟩, ⟨3, 2, [], -1⟩]),
  (64405343502547014465, [⟨1, 1, [0, 5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (133173979142182561260, [⟨1, 1, [0, 11], 1⟩, ⟨3, 2, [], -1⟩]),
  (112178450911336264230, [⟨1, 1, [5, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (87022114359029405850, [⟨1, 1, [12], 1⟩, ⟨3, 2, [], -1⟩]),
  (143674022384514079125, [⟨1, 2, [5, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (132391893179690825910, [⟨1, 2, [11], 1⟩, ⟨3, 2, [], -1⟩]),
  (97785006955439962155, [⟨2, 0, [0, 0, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (123342362337514781760, [⟨2, 0, [0, 6], 1⟩, ⟨3, 2, [], -1⟩]),
  (66512562789667028580, [⟨2, 0, [1, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (99331783544473515870, [⟨2, 0, [7], 1⟩, ⟨3, 2, [], -1⟩]),
  (58722788358318957510, [⟨2, 1, [0, 5], 1⟩, ⟨3, 2, [], -1⟩]),
  (71521336956298237740, [⟨2, 1, [6], 1⟩, ⟨3, 2, [], -1⟩]),
  (119468958343547502810, [⟨2, 2, [5], 1⟩, ⟨3, 2, [], -1⟩]),
  (143674022384514079125, [⟨3, 0, [0, 0], 1⟩, ⟨3, 2, [], -1⟩]),
  (124058738224347608130, [⟨3, 0, [1], 1⟩, ⟨3, 2, [], -1⟩]),
  (147860788089600000000, [⟨3, 1, [0], 1⟩, ⟨3, 2, [], -1⟩])
]

private def n7H7Terms : List N7SqTerm := [⟨5, 0, [], 360⟩, ⟨4, 0, [5], -900⟩, ⟨3, 0, [5, 5], 1440⟩, ⟨3, 0, [11], -240⟩, ⟨2, 0, [5, 5, 5], -1620⟩, ⟨2, 0, [5, 11], 810⟩, ⟨2, 0, [17], -90⟩, ⟨1, 0, [5, 5, 5, 5], 1296⟩, ⟨1, 0, [5, 5, 11], -1296⟩, ⟨1, 0, [5, 17], 288⟩, ⟨1, 0, [11, 11], 108⟩, ⟨1, 0, [23], -36⟩, ⟨0, 0, [5, 5, 5, 5, 5], -648⟩, ⟨0, 0, [5, 5, 5, 11], 1080⟩, ⟨0, 0, [5, 5, 17], -360⟩, ⟨0, 0, [5, 11, 11], -270⟩, ⟨0, 0, [5, 23], 90⟩, ⟨0, 0, [11, 17], 60⟩, ⟨0, 0, [29], -12⟩]
private def n7PairTerms : List N7PairTerm := [⟨1, 0, 1, 1, [6], 8⟩, ⟨1, 1, 1, 0, [6], 8⟩, ⟨0, 0, 1, 0, [6, 6], -6⟩, ⟨1, 0, 0, 0, [6, 6], -6⟩, ⟨0, 0, 0, 1, [6, 11], -5⟩, ⟨0, 1, 0, 0, [6, 11], -5⟩, ⟨0, 2, 3, 0, [], 6⟩, ⟨3, 0, 0, 2, [], 6⟩, ⟨0, 0, 3, 0, [1], -10⟩, ⟨3, 0, 0, 0, [1], -10⟩, ⟨1, 1, 2, 1, [], 3⟩, ⟨2, 1, 1, 1, [], 3⟩, ⟨0, 1, 3, 1, [], 4⟩, ⟨3, 1, 0, 1, [], 4⟩]
private def n7UniqTerms : List N7PairTerm := [⟨0, 0, 1, 0, [6, 6], 1⟩, ⟨1, 0, 0, 0, [6, 6], -1⟩]
private def n7LConst : ℤ := 8556758570000000000
private def n7WUniq : ℤ := 12835137855000000000

private def n7DiffTree : N7MTree :=
  let t := n7AddGram n7Basis_s50 (n7DenseGram n7Basis_s50.length n7Dense_s50) n7SeedTree
  let t := n7AddGram n7Basis_s41 (n7DenseGram n7Basis_s41.length n7Dense_s41) t
  let t := n7AddGram n7Basis_s32 (n7DenseGram n7Basis_s32.length n7Dense_s32) t
  let t := n7SparseSqs.foldl (fun acc (wt, ts) => n7AddSingleSq wt ts acc) t
  let t := n7AddPairSq n7LConst n7PairTerms t
  let t := n7AddPairSq n7WUniq n7UniqTerms t
  let t := n7AddSingleSq (-(6 * n7LConst)) n7H7Terms t
  n7TreeAdd (n7MonKey [34]) [34] (21600 * n7LConst) t

/-! #### Pure-Kernel Verification Theorems (`rfl`, pure kernel reduction) -/

private theorem n7SeedTree_isZero : n7TreeIsZero n7SeedTree = true := rfl
private theorem n7Valid_s50 : n7ValidBlock 5 0 n7Basis_s50 = true := rfl
private theorem n7Valid_s41 : n7ValidBlock 4 1 n7Basis_s41 = true := rfl
private theorem n7Valid_s32 : n7ValidBlock 3 2 n7Basis_s32 = true := rfl
private theorem n7Lens_s50 : n7Dense_s50.all (fun p => p.2.length == n7Basis_s50.length) = true := rfl
private theorem n7Lens_s41 : n7Dense_s41.all (fun p => p.2.length == n7Basis_s41.length) = true := rfl
private theorem n7Lens_s32 : n7Dense_s32.all (fun p => p.2.length == n7Basis_s32.length) = true := rfl
set_option maxRecDepth 4000 in
private theorem n7Valid_sparse : n7SparseSqs.all (fun p => n7ValidSqTerms p.2) = true := rfl
private theorem n7Valid_h7 : n7ValidSqTerms n7H7Terms = true := rfl
private theorem n7Valid_pair : n7ValidPairTerms n7PairTerms = true := rfl
private theorem n7Valid_uniq : n7ValidPairTerms n7UniqTerms = true := rfl

private theorem n7Pos_dense_s50 : n7Dense_s50.all (fun p => decide (0 ≤ p.1)) = true := rfl
private theorem n7Pos_dense_s41 : n7Dense_s41.all (fun p => decide (0 ≤ p.1)) = true := rfl
private theorem n7Pos_dense_s32 : n7Dense_s32.all (fun p => decide (0 ≤ p.1)) = true := rfl
set_option maxRecDepth 4000 in
private theorem n7Pos_sparse : n7SparseSqs.all (fun p => decide (0 ≤ p.1)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem n7DiffTree_isZero : n7TreeIsZero n7DiffTree = true := rfl

/-! #### Linking `n7H7Terms` to `P7` and `n7UniqTerms` to `deg7GlobalUniqSq` -/

/-- The 310-square positive SOS remainder (13 dense single-index squares, 296 sparse 2/3-term
    single-index squares, and 1 explicit 7-term integer distinct-pair square). -/
noncomputable def deg7GlobalSosRest (w : Fin 6 → ℂ) : ℝ :=
  (1 / (n7LConst : ℝ)) * (
    (n7Dense_s50.map fun (wt, u) => (wt : ℝ) * n7EvalDenseSqR w n7Basis_s50 u).sum +
    (n7Dense_s41.map fun (wt, u) => (wt : ℝ) * n7EvalDenseSqR w n7Basis_s41 u).sum +
    (n7Dense_s32.map fun (wt, u) => (wt : ℝ) * n7EvalDenseSqR w n7Basis_s32 u).sum +
    (n7SparseSqs.map fun (wt, ts) => (wt : ℝ) * n7EvalSingleSqR w ts).sum +
    (n7LConst : ℝ) * n7EvalPairSqR w n7PairTerms)

/-- The explicit uniqueness distinct-pair square `(3/2) * ∑ j, ∑ l ≠ j, ‖(w l - w j) * q_(1,1)^2‖^2`. -/
noncomputable def deg7GlobalUniqSq (w : Fin 6 → ℂ) : ℝ :=
  (3 / 2 : ℝ) * ∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j, ‖(w l - w j) * qsum6 w 1 1 ^ 2‖ ^ 2

private lemma deg7GlobalUniqSq_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7GlobalUniqSq w :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma list_sum_nonneg_of_pos_weights {α : Type*} (xs : List (ℤ × α)) (f : α → ℝ)
    (hpos : xs.all (fun p => decide (0 ≤ p.1)) = true)
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (xs.map fun (wt, x) => (wt : ℝ) * f x).sum := by
  apply List.sum_nonneg
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨⟨wt, x⟩, hmem, rfl⟩ := hy
  simp only [List.all_eq_true, decide_eq_true_eq] at hpos
  have hwt : (0 : ℝ) ≤ (wt : ℝ) := by exact_mod_cast (hpos (wt, x) hmem)
  exact mul_nonneg hwt (hf x)

private lemma deg7GlobalSosRest_nonneg (w : Fin 6 → ℂ) : 0 ≤ deg7GlobalSosRest w := by
  unfold deg7GlobalSosRest
  have hL : (0 : ℝ) < (n7LConst : ℝ) := by norm_num [n7LConst]
  apply mul_nonneg (by positivity)
  have h1 := list_sum_nonneg_of_pos_weights n7Dense_s50 (n7EvalDenseSqR w n7Basis_s50)
    n7Pos_dense_s50 (n7EvalDenseSqR_nonneg w n7Basis_s50)
  have h2 := list_sum_nonneg_of_pos_weights n7Dense_s41 (n7EvalDenseSqR w n7Basis_s41)
    n7Pos_dense_s41 (n7EvalDenseSqR_nonneg w n7Basis_s41)
  have h3 := list_sum_nonneg_of_pos_weights n7Dense_s32 (n7EvalDenseSqR w n7Basis_s32)
    n7Pos_dense_s32 (n7EvalDenseSqR_nonneg w n7Basis_s32)
  have h4 := list_sum_nonneg_of_pos_weights n7SparseSqs (n7EvalSingleSqR w)
    n7Pos_sparse (n7EvalSingleSqR_nonneg w)
  have h5 : 0 ≤ (n7LConst : ℝ) * n7EvalPairSqR w n7PairTerms :=
    mul_nonneg (le_of_lt hL) (n7EvalPairSqR_nonneg w n7PairTerms)
  linarith

private lemma n7EvalSingleSqR_h7Terms (w : Fin 6 → ℂ) :
    6 * n7EvalSingleSqR w n7H7Terms = ∑ j : Fin 6, ‖P7 w j‖ ^ 2 := by
  unfold n7EvalSingleSqR
  have h6 : (6 : ℝ) * ((1 / 6 : ℝ) * ∑ j : Fin 6,
      ‖(n7H7Terms.map fun s => (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b *
        n7EvalMon w s.pm).sum‖ ^ 2) =
      ∑ j : Fin 6, ‖(n7H7Terms.map fun s => (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b *
        n7EvalMon w s.pm).sum‖ ^ 2 := by ring
  rw [h6]
  apply Finset.sum_congr rfl
  intro j _
  have hinner : (n7H7Terms.map fun s => (s.c : ℂ) * w j ^ s.a * starRingEnd ℂ (w j) ^ s.b *
      n7EvalMon w s.pm).sum = P7 w j := by
    obtain ⟨he1, he2, he3, he4, he5⟩ := elemSym6_newton w
    unfold P7
    rw [he1, he2, he3, he4, he5]
    unfold n7H7Terms
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n7EvalMon, n7QVar,
      Int.cast_ofNat, Int.cast_neg, pow_zero]
    norm_num
    ring
  rw [hinner]

private lemma n7EvalPairSqR_uniqTerms (w : Fin 6 → ℂ) :
    (3 / 2 : ℝ) * n7EvalPairSqR w n7UniqTerms = deg7GlobalUniqSq w := by
  unfold n7EvalPairSqR deg7GlobalUniqSq
  apply congrArg ((3 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  have hinner : (n7UniqTerms.map fun s => (s.c : ℂ) * w j ^ s.a1 * starRingEnd ℂ (w j) ^ s.b1 *
      w l ^ s.a2 * starRingEnd ℂ (w l) ^ s.b2 * n7EvalMon w s.pm).sum =
      (w l - w j) * qsum6 w 1 1 ^ 2 := by
    unfold n7UniqTerms
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n7EvalMon, n7QVar,
      Int.cast_one, Int.cast_neg, pow_zero, pow_one]
    norm_num
    ring
  rw [hinner]

private lemma ofReal_list_sum_map {α : Type*} (xs : List α) (f : α → ℝ) :
    (((xs.map f).sum : ℝ) : ℂ) = (xs.map fun x => (f x : ℂ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- **Exact Global 311-Square Rational Power-Sum SOS Identity for Degree 7**:
    For EVERY `w : Fin 6 → ℂ`:
      `∑ j : Fin 6, ‖P7 w j‖^2 - 3600 * ∑ j : Fin 6, ‖w j‖^10`
        `= deg7GlobalSosRest w + deg7GlobalUniqSq w`. -/
theorem H7_exact_sos (w : Fin 6 → ℂ) :
    ∑ j : Fin 6, ‖P7 w j‖ ^ 2 - 3600 * ∑ j : Fin 6, ‖w j‖ ^ 10 =
      deg7GlobalSosRest w + deg7GlobalUniqSq w := by
  have hzero : n7EvalTree w n7DiffTree = 0 :=
    n7EvalTree_eq_zero_of_isZero w n7DiffTree n7DiffTree_isZero
  have hsparse : ∀ t,
      n7EvalTree w (n7SparseSqs.foldl (fun acc (wt, ts) => n7AddSingleSq wt ts acc) t) =
      n7EvalTree w t + (n7SparseSqs.map fun (wt, ts) => (wt : ℂ) * (n7EvalSingleSqR w ts : ℂ)).sum := by
    intro t
    apply n7EvalTree_foldl_add
    intro acc p hp
    rcases p with ⟨wt, ts⟩
    have hv : n7ValidSqTerms ts = true := (List.all_eq_true.mp n7Valid_sparse) (wt, ts) hp
    exact n7EvalTree_addSingleSq w wt ts acc hv
  have heval : n7EvalTree w n7DiffTree =
      (n7LConst : ℂ) * ((deg7GlobalSosRest w + deg7GlobalUniqSq w : ℝ) : ℂ) -
      (n7LConst : ℂ) * ((∑ j : Fin 6, ‖P7 w j‖ ^ 2 - 3600 * ∑ j : Fin 6, ‖w j‖ ^ 10 : ℝ) : ℂ) := by
    unfold n7DiffTree
    rw [n7EvalTree_treeAdd]
    rw [n7EvalTree_addSingleSq w (-(6 * n7LConst)) n7H7Terms _ n7Valid_h7]
    rw [n7EvalTree_addPairSq w n7WUniq n7UniqTerms _ n7Valid_uniq]
    rw [n7EvalTree_addPairSq w n7LConst n7PairTerms _ n7Valid_pair]
    rw [hsparse]
    rw [n7EvalTree_addGram w 3 2 n7Basis_s32 _ _ n7Valid_s32]
    rw [n7EvalTree_addGram w 4 1 n7Basis_s41 _ _ n7Valid_s41]
    rw [n7EvalTree_addGram w 5 0 n7Basis_s50 _ _ n7Valid_s50]
    rw [n7EvalTree_eq_zero_of_isZero w n7SeedTree n7SeedTree_isZero]
    rw [n7EvalGram_denseGram w n7Basis_s50 n7Dense_s50 n7Lens_s50]
    rw [n7EvalGram_denseGram w n7Basis_s41 n7Dense_s41 n7Lens_s41]
    rw [n7EvalGram_denseGram w n7Basis_s32 n7Dense_s32 n7Lens_s32]
    have hq34 : n7EvalMon w [34] = qsum6 w 5 5 := by
      simp [n7EvalMon, n7QVar]
    rw [hq34]
    have hLne : (n7LConst : ℂ) ≠ 0 := by norm_num [n7LConst]
    have hWuniq : (n7WUniq : ℂ) = (n7LConst : ℂ) * (3 / 2 : ℂ) := by
      norm_num [n7WUniq, n7LConst]
    have hH7 : (6 : ℂ) * (n7EvalSingleSqR w n7H7Terms : ℂ) =
        ((∑ j : Fin 6, ‖P7 w j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← n7EvalSingleSqR_h7Terms w]; push_cast; ring
    have hUniq : (3 / 2 : ℂ) * (n7EvalPairSqR w n7UniqTerms : ℂ) =
        (deg7GlobalUniqSq w : ℂ) := by
      rw [← n7EvalPairSqR_uniqTerms w]; push_cast; ring
    have hRest : (n7LConst : ℂ) * (deg7GlobalSosRest w : ℂ) =
        (n7Dense_s50.map fun (wt, u) => (wt : ℂ) * (n7EvalDenseSqR w n7Basis_s50 u : ℂ)).sum +
        (n7Dense_s41.map fun (wt, u) => (wt : ℂ) * (n7EvalDenseSqR w n7Basis_s41 u : ℂ)).sum +
        (n7Dense_s32.map fun (wt, u) => (wt : ℂ) * (n7EvalDenseSqR w n7Basis_s32 u : ℂ)).sum +
        (n7SparseSqs.map fun (wt, ts) => (wt : ℂ) * (n7EvalSingleSqR w ts : ℂ)).sum +
        (n7LConst : ℂ) * (n7EvalPairSqR w n7PairTerms : ℂ) := by
      unfold deg7GlobalSosRest
      push_cast
      rw [ofReal_list_sum_map, ofReal_list_sum_map, ofReal_list_sum_map, ofReal_list_sum_map]
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
      field_simp [hLne]
    have h55 := qsum6_five_five_eq_sum_norm_pow_ten w
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
    linear_combination -hRest - (n7LConst : ℂ) * hH7 + (n7LConst : ℂ) * hUniq +
      (n7LConst : ℂ) * 3600 * h55 + (n7EvalPairSqR w n7UniqTerms : ℂ) * hWuniq
  rw [heval] at hzero
  have hLne : (n7LConst : ℂ) ≠ 0 := by norm_num [n7LConst]
  have heqC : ((∑ j : Fin 6, ‖P7 w j‖ ^ 2 - 3600 * ∑ j : Fin 6, ‖w j‖ ^ 10 : ℝ) : ℂ) =
      ((deg7GlobalSosRest w + deg7GlobalUniqSq w : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hLne
    linear_combination -hzero
  exact Complex.ofReal_injective heqC

/-! ### Part 4: Unconditional Global Weighted `L^2` & Classical Dual Smale Theorems for Degree 7 -/

private lemma eq_all_of_uniq_sq_zero_deg7 (w : Fin 6 → ℂ)
    (h0 : deg7GlobalUniqSq w = 0) :
    w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5 := by
  by_cases hall0 : ∀ j : Fin 6, w j = 0
  · exact ⟨by rw [hall0 0, hall0 1], by rw [hall0 1, hall0 2],
           by rw [hall0 2, hall0 3], by rw [hall0 3, hall0 4], by rw [hall0 4, hall0 5]⟩
  · push Not at hall0
    obtain ⟨j0, hj0⟩ := hall0
    have hsum_pos : (0 : ℝ) < ∑ j : Fin 6, ‖w j‖ ^ 2 := by
      have hterm_pos : 0 < ‖w j0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj0)
      have hle : ‖w j0‖ ^ 2 ≤ ∑ j : Fin 6, ‖w j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 6 => ‖w j‖ ^ 2)
          (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ j0)
      linarith
    have hq11_ne : qsum6 w 1 1 ≠ 0 := by
      rw [qsum6_one_one_eq_sum_norm_sq]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos (by norm_num) hsum_pos))
    have hq11sq_ne : qsum6 w 1 1 ^ 2 ≠ 0 := pow_ne_zero 2 hq11_ne
    unfold deg7GlobalUniqSq at h0
    have hsum0 : ∑ j : Fin 6, ∑ l ∈ Finset.univ.erase j, ‖(w l - w j) * qsum6 w 1 1 ^ 2‖ ^ 2 = 0 := by
      have h32 : ((3 : ℝ) / (2 : ℝ)) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h32
    have heq_all : ∀ j l : Fin 6, w j = w l := by
      intro j l
      by_cases hjl : j = l
      · rw [hjl]
      · let f : Fin 6 → ℝ := fun i => ∑ m ∈ Finset.univ.erase i, ‖(w m - w i) * qsum6 w 1 1 ^ 2‖ ^ 2
        have hf_nn : ∀ i : Fin 6, 0 ≤ f i := fun i => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have hfj_le : f j ≤ ∑ i : Fin 6, f i :=
          Finset.single_le_sum (fun i _ => hf_nn i) (Finset.mem_univ j)
        have hfj0 : f j = 0 := by
          have : ∑ i : Fin 6, f i = 0 := hsum0
          linarith [hf_nn j]
        have hl_mem : l ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩
        have hterm_le : ‖(w l - w j) * qsum6 w 1 1 ^ 2‖ ^ 2 ≤ f j :=
          Finset.single_le_sum (f := fun m => ‖(w m - w j) * qsum6 w 1 1 ^ 2‖ ^ 2)
            (fun _ _ => sq_nonneg _) hl_mem
        have hterm0 : ‖(w l - w j) * qsum6 w 1 1 ^ 2‖ ^ 2 = 0 := by
          linarith [sq_nonneg ‖(w l - w j) * qsum6 w 1 1 ^ 2‖]
        have hmul0 : (w l - w j) * qsum6 w 1 1 ^ 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
        have hsub0 : w l - w j = 0 := (mul_eq_zero.mp hmul0).resolve_right hq11sq_ne
        exact (sub_eq_zero.mp hsub0).symm
    exact ⟨heq_all 0 1, heq_all 1 2, heq_all 2 3, heq_all 3 4, heq_all 4 5⟩

/-- **Global Polynomial Form of the Degree-7 Weighted `L^2` Dual Smale Inequality**:
    For EVERY `w : Fin 6 → ℂ` (even allowing zero components):
      `3600 * ∑ j, ‖w j‖^10 ≤ ∑ j, ‖P7 w j‖^2`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3 = w 4 = w 5`. -/
theorem degree7_weighted_L2_global_poly (w : Fin 6 → ℂ) :
    3600 * ∑ j : Fin 6, ‖w j‖ ^ 10 ≤ ∑ j : Fin 6, ‖P7 w j‖ ^ 2 ∧
      (∑ j : Fin 6, ‖P7 w j‖ ^ 2 = 3600 * ∑ j : Fin 6, ‖w j‖ ^ 10 ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5) := by
  have hsos := H7_exact_sos w
  have hrest := deg7GlobalSosRest_nonneg w
  have huniq := deg7GlobalUniqSq_nonneg w
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have huniq0 : deg7GlobalUniqSq w = 0 := by linarith
    exact eq_all_of_uniq_sq_zero_deg7 w huniq0
  · rintro ⟨h01, h12, h23, h34, h45⟩
    have hw_eq : ∀ k : Fin 6, w k = w 0 := by
      intro k; fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
      · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
    have hP7_eq : ∀ j : Fin 6, P7 w j = 60 * w 0 ^ 5 := by
      intro j
      unfold P7
      have hfun : w = fun _ : Fin 6 => w 0 := funext hw_eq
      rw [hfun]
      simp only [elemSym_const]
      have hc2 : Nat.choose 6 2 = 15 := by decide
      have hc3 : Nat.choose 6 3 = 20 := by decide
      have hc4 : Nat.choose 6 4 = 15 := by decide
      have hc5 : Nat.choose 6 5 = 6 := by decide
      rw [hc2, hc3, hc4, hc5]
      norm_num
      ring
    have hsum_P7 : ∑ j : Fin 6, ‖P7 w j‖ ^ 2 = 6 * (3600 * ‖w 0‖ ^ 10) := by
      have hterm : ∀ j : Fin 6, ‖P7 w j‖ ^ 2 = 3600 * ‖w 0‖ ^ 10 := by
        intro j
        rw [hP7_eq j, norm_mul, norm_pow, Complex.norm_ofNat]
        ring
      simp_rw [hterm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsum_w10 : ∑ j : Fin 6, ‖w j‖ ^ 10 = 6 * ‖w 0‖ ^ 10 := by
      have hterm : ∀ j : Fin 6, ‖w j‖ ^ 10 = ‖w 0‖ ^ 10 := fun j => by rw [hw_eq j]
      simp_rw [hterm]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hsum_P7, hsum_w10]
    ring

/-- **Unconditional Global Weighted `L^2` Dual Smale Inequality for Degree 7 (`w : Fin 6 → ℂ`)**:
    For EVERY `w : Fin 6 → ℂ` with `∀ j, w j ≠ 0`:
      `∑ j, ‖w j‖^10 ≤ ∑ j, ‖w j‖^10 * ‖7 * Q_j(w)‖^2`,
    with equality if and only if `w 0 = w 1 = w 2 = w 3 = w 4 = w 5`. -/
theorem degree7_weighted_L2_global (w : Fin 6 → ℂ) (hw : ∀ j, w j ≠ 0) :
    ∑ j : Fin 6, ‖w j‖ ^ 10 ≤ ∑ j : Fin 6, ‖w j‖ ^ 10 * ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 ∧
      (∑ j : Fin 6, ‖w j‖ ^ 10 * ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 = ∑ j : Fin 6, ‖w j‖ ^ 10 ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5) := by
  have hP7_norm : ∑ j : Fin 6, ‖P7 w j‖ ^ 2 =
      3600 * ∑ j : Fin 6, ‖w j‖ ^ 10 * ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sixty_mul_pow_five_mul_seven_quotient w j (hw j)]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  have hmain := degree7_weighted_L2_global_poly w
  rw [hP7_norm] at hmain
  refine ⟨by linarith [hmain.1], ?_⟩
  constructor
  · intro heq
    exact hmain.2.mp (by linarith)
  · intro hdiag
    have := hmain.2.mpr hdiag
    linarith

/-- **Unconditional Global Classical Dual Smale Conjecture in Degree 7 (on `w : Fin 6 → ℂ`)**:
    For EVERY `w : Fin 6 → ℂ` with `∀ j, w j ≠ 0`:
      1. `∃ j : Fin 6, 1 ≤ ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖`, and
      2. `(∀ j : Fin 6, ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ≤ 1) ↔`
         `w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5`. -/
theorem degree7_dual_smale_global (w : Fin 6 → ℂ) (hw : ∀ j, w j ≠ 0) :
    (∃ j : Fin 6, 1 ≤ ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖) ∧
      ((∀ j : Fin 6, ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ≤ 1) ↔
        w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3 ∧ w 3 = w 4 ∧ w 4 = w 5) := by
  have hL2 := degree7_weighted_L2_global w hw
  constructor
  · by_contra hno
    push Not at hno
    have hlt : ∑ j : Fin 6, ‖w j‖ ^ 10 * ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 <
        ∑ j : Fin 6, ‖w j‖ ^ 10 := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
      intro j _
      have hwpos : 0 < ‖w j‖ ^ 10 := pow_pos (norm_pos_iff.mpr (hw j)) 10
      have hqlt : ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 < 1 := by
        have hnn : 0 ≤ ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ := norm_nonneg _
        nlinarith [hno j]
      nlinarith
    linarith [hL2.1]
  · constructor
    · intro hle
      have hsum_le : ∑ j : Fin 6, ‖w j‖ ^ 10 * ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 ≤
          ∑ j : Fin 6, ‖w j‖ ^ 10 := by
        apply Finset.sum_le_sum
        intro j _
        have hwnn : 0 ≤ ‖w j‖ ^ 10 := pow_nonneg (norm_nonneg _) 10
        have hqle : ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 ≤ 1 := by
          have hnn : 0 ≤ ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ := norm_nonneg _
          nlinarith [hle j]
        nlinarith
      exact hL2.2.mp (le_antisymm hsum_le hL2.1)
    · rintro ⟨h01, h12, h23, h34, h45⟩ j
      have hw_eq : ∀ k : Fin 6, w k = w 0 := by
        intro k; fin_cases k
        · rfl
        · exact h01.symm
        · exact (h01.trans h12).symm
        · exact (h01.trans (h12.trans h23)).symm
        · exact (h01.trans (h12.trans (h23.trans h34))).symm
        · exact (h01.trans (h12.trans (h23.trans (h34.trans h45)))).symm
      have hP7_eq : P7 w j = 60 * w 0 ^ 5 := by
        unfold P7
        have hfun : w = fun _ : Fin 6 => w 0 := funext hw_eq
        rw [hfun]
        simp only [elemSym_const]
        have hc2 : Nat.choose 6 2 = 15 := by decide
        have hc3 : Nat.choose 6 3 = 20 := by decide
        have hc4 : Nat.choose 6 4 = 15 := by decide
        have hc5 : Nat.choose 6 5 = 6 := by decide
        rw [hc2, hc3, hc4, hc5]
        norm_num
        ring
      have hq_eq : (7 : ℂ) * dualSmaleQuotient 7 w j = 1 := by
        have hmul := sixty_mul_pow_five_mul_seven_quotient w j (hw j)
        rw [hP7_eq, hw_eq j] at hmul
        have hne : (60 : ℂ) * w 0 ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 (hw 0))
        exact mul_left_cancel₀ hne (by rw [hmul, mul_one])
      rw [hq_eq, norm_one]

/-! ### Part 5: Literal `P : ℂ[X]` Lifted Unconditional Global Degree-7 Dual Smale Theorem -/

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global Weighted `L^2` and Classical Dual Smale
    Conjecture for ALL Complex Septics `n = 7`, with Strict Uniqueness of the Extremal Septic)**:
    For EVERY normalized degree-7 polynomial `P : ℂ[X]` (`P.natDegree = 7`, `P(0) = 0`, `P'(0) = 1`):
      1. **Global Weighted `L^2` Inequality**:
         `((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 10)).sum ≤`
         `((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 10 * ‖(7 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum`
      2. **Classical Dual Smale Mean Value Conjecture (`n = 7`)**:
         `∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ 1 / 7 ≤ ‖P.eval ζ / ζ‖`
      3. **Strict Equality Characterization**:
         `(∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 7) ↔`
         `∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 7) / (7 * c)`. -/
theorem degree7_dual_smale_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 7)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    (((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 10)).sum ≤
      ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 10 * ‖(7 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum) ∧
    (∃ ζ : ℂ, (derivative P).eval ζ = 0 ∧ (1 / 7 : ℝ) ≤ ‖P.eval ζ / ζ‖) ∧
    ((∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 7) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 7) / (7 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 7) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  have hL2 := degree7_weighted_L2_global w hw
  have hDS := degree7_dual_smale_global w hw
  have hQne : derivative P ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP'0; exact zero_ne_one hP'0
  have hsum_lhs : ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 10)).sum = ∑ j : Fin 6, ‖w j‖ ^ 10 := by
    rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp only [Function.comp_apply, norm_inv, inv_inv]
  have hsum_rhs : ((derivative P).roots.map (fun ζ => ‖ζ‖⁻¹ ^ 10 * ‖(7 : ℂ) * (P.eval ζ / ζ)‖ ^ 2)).sum =
      ∑ j : Fin 6, ‖w j‖ ^ 10 * ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ^ 2 := by
    rw [hroots, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp only [Function.comp_apply, norm_inv, inv_inv]
    rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
  have hnorm7 : ∀ x : ℂ, ‖(7 : ℂ) * x‖ = 7 * ‖x‖ := fun x => by
    rw [norm_mul, Complex.norm_ofNat]
  refine ⟨by rw [hsum_lhs, hsum_rhs]; exact hL2.1, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hDS.1
    refine ⟨(w j)⁻¹, ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (n := 7) (by omega) w j (hw j)
    · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
      rw [hnorm7] at hj
      linarith
  · have hequiv_le : (∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖P.eval ζ / ζ‖ ≤ 1 / 7) ↔
        (∀ j : Fin 6, ‖(7 : ℂ) * dualSmaleQuotient 7 w j‖ ≤ 1) := by
      constructor
      · intro hall j
        have hcrit : (derivative P).eval (w j)⁻¹ = 0 := by
          rw [hP]; exact is_critical_point_inv (n := 7) (by omega) w j (hw j)
        have hle := hall (w j)⁻¹ hcrit
        rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)] at hle
        rw [hnorm7]; linarith
      · intro hall ζ hζ
        have hmem : ζ ∈ (derivative P).roots := (Polynomial.mem_roots hQne).mpr hζ
        rw [hroots, Multiset.mem_coe, List.mem_ofFn] at hmem
        obtain ⟨j, rfl⟩ := hmem
        have hle := hall j
        rw [hnorm7] at hle
        rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
        linarith
    rw [hequiv_le, hDS.2]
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
        rw [← hP]
        apply Polynomial.funext; intro z
        rw [heval z]
        simpa using (polyFromInvCrits_const_eval (n := 7) (by omega) c hc z).symm
      have hderiv : derivative (polyFromInvCrits 7 w) = derivative (polyFromInvCrits 7 (fun _ => c)) :=
        congrArg derivative hPeq
      have hroot : ∀ j : Fin 6, w j = c := by
        intro j
        have hr : (derivative (polyFromInvCrits 7 (fun _ => c))).eval (w j)⁻¹ = 0 := by
          rw [← hderiv]
          exact is_critical_point_inv (n := 7) (by omega) w j (hw j)
        have hev : (derivative (polyFromInvCrits 7 (fun _ => c))).eval (w j)⁻¹ = (1 - c * (w j)⁻¹) ^ 6 := by
          rw [derivative_polyFromInvCrits]
          have h1 : (∑ m ∈ Finset.range 7, C ((-1 : ℂ) ^ m * elemSym 6 (fun _ => c) m) * X ^ m).eval (w j)⁻¹ =
              ∑ m ∈ Finset.range 7, (-1 : ℂ) ^ m * elemSym 6 (fun _ => c) m * ((w j)⁻¹) ^ m := by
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
             by rw [hroot 2, hroot 3], by rw [hroot 3, hroot 4],
             by rw [hroot 4, hroot 5]⟩

end DualSmaleLp
