import DualSmaleLp.Degree6UnweightedL2.Core

/-!
# Fast Generator-Adjoint Kronecker Delta Verifier (`10x` Faster, `< 2 GB` RAM)

Uses the already-verified Young-projector basis identities
  `24 * v_i = applyYoungL op (expandGen M_orbs gen_i)`
  `applyYoungR op v_j = indexedToSPoly secReps y_j`
together with `pairInner_applyYoung_adj` to evaluate
  `24 * pairInner v_i v_j = pairInner (expandGen M_orbs gen_i) (indexedToSPoly secReps y_j)`
directly, reducing the monomial-pair work per block by ~10x (from ~66,700 ops to ~6,800 ops)
while forcing strict evaluation of each 333-entry integer accumulator vector between steps.
-/

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp.U6L2

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def strictAddScaledVec (s : ℤ) : List ℤ → List ℤ → List ℤ
  | c :: cs, a :: acc =>
    if c == 0 then a :: strictAddScaledVec s cs acc
    else
      match Int.add a (Int.mul s c) with
      | .ofNat n => (.ofNat n) :: strictAddScaledVec s cs acc
      | .negSucc n => (.negSucc n) :: strictAddScaledVec s cs acc
  | _, acc => acc

lemma strictAddScaledVec_eq (s : ℤ) :
    ∀ (cs acc : List ℤ), strictAddScaledVec s cs acc = addScaledVec s cs acc
  | [], acc => rfl
  | _ :: _, [] => rfl
  | c :: cs, a :: acc => by
    simp only [strictAddScaledVec, addScaledVec]
    by_cases hc : (c == 0) = true
    · have hc0 : c = 0 := beq_iff_eq.mp hc
      rw [if_pos hc, hc0, mul_zero, add_zero, strictAddScaledVec_eq s cs acc]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      cases h : Int.add a (Int.mul s c) with
      | ofNat n =>
        dsimp only
        have h' : Int.ofNat n = a + s * c := h.symm
        rw [h', strictAddScaledVec_eq s cs acc]
      | negSucc n =>
        dsimp only
        have h' : Int.negSucc n = a + s * c := h.symm
        rw [h', strictAddScaledVec_eq s cs acc]

def forceListIntAux {α : Type} (k : α) : List ℤ → α
  | [] => k
  | .ofNat _ :: rest => forceListIntAux k rest
  | .negSucc _ :: rest => forceListIntAux k rest

lemma forceListIntAux_eq {α : Type} (k : α) : ∀ (l : List ℤ), forceListIntAux k l = k
  | [] => rfl
  | .ofNat _ :: rest => forceListIntAux_eq k rest
  | .negSucc _ :: rest => forceListIntAux_eq k rest

def checkEqScaled24 : List ℤ → List ℤ → Bool
  | [], [] => true
  | r :: rs, t :: ts => (r == Int.mul 24 t) && checkEqScaled24 rs ts
  | _, _ => false

lemma getD_eq_of_checkEqScaled24 :
    ∀ (rs ts : List ℤ), checkEqScaled24 rs ts = true →
      ∀ k : ℕ, rs.getD k 0 = 24 * ts.getD k 0
  | [], [], _, k => by simp
  | [], _ :: _, h, _ => by simp [checkEqScaled24] at h
  | _ :: _, [], h, _ => by simp [checkEqScaled24] at h
  | r :: rs, t :: ts, h, 0 => by
    simp only [checkEqScaled24, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | r :: rs, t :: ts, h, k + 1 => by
    simp only [checkEqScaled24, Bool.and_eq_true] at h
    simpa only [List.getD_cons_succ] using getD_eq_of_checkEqScaled24 rs ts h.2 k

lemma evalOrbVec_of_checkEqScaled24 (orbReps : FT Mon5 9) (rs ts : List ℤ)
    (h : checkEqScaled24 rs ts = true) (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps rs ζ = (24 : ℂ) * evalOrbVec orbReps ts ζ := by
  unfold evalOrbVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [getD_eq_of_checkEqScaled24 rs ts h k.val]
  push_cast; ring

/-- Fast generator-adjoint Kronecker delta accumulator (`w = 17`, `2^16 = 65536`). -/
def accumDeltasGenYKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11))) :
    List DeltaEntry → List ℤ → Option (List ℤ)
  | [], acc => some acc
  | d :: ds, acc =>
    match packPairInnerAux orbOracle orbReps 17 1
        (expandGen M_orbs (gens.getD d.1 []))
        (indexedToSPoly secReps (yList.getD d.2.1 [])) 0 0 with
    | none => none
    | some (pk, ab) =>
      if ab < 65536 then
        match unpackSignedInt 17 333 pk with
        | none => none
        | some cs =>
          let s : ℤ := if d.1 == d.2.1 then d.2.2.1 else 2 * d.2.2.1
          let acc' := strictAddScaledVec s cs acc
          forceListIntAux (accumDeltasGenYKron orbOracle orbReps secReps M_orbs gens yList ds acc') acc'
      else none

def checkBlockDeltasGenYKron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11)))
    (deltas : List DeltaEntry) (delTarget : List ℤ) : Bool :=
  (delTarget.length == 333) &&
  match accumDeltasGenYKron orbOracle orbReps secReps M_orbs gens yList deltas (List.replicate 333 0) with
  | none => false
  | some res => checkEqScaled24 res delTarget

lemma pairInner_gen_y_eq {d : ℕ} (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op : YoungOp) (hop : op.isValid = true)
    (v : List SPoly) (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11)))
    (hL : ∀ i : Fin d, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v.getD i.val []) ξ =
      evalSPoly (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) ξ)
    (hR : ∀ j : Fin d, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op (v.getD j.val [])) ξ =
      evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ξ)
    (i j : ℕ) (hi : i < d) (hj : j < d) (ζ : Fin 5 → ℂ) :
    pairInner (expandGen M_orbs (gens.getD i [])) (indexedToSPoly secReps (yList.getD j [])) ζ =
      (24 : ℂ) * pairInner (v.getD i []) (v.getD j []) ζ := by
  have h1 : pairInner (expandGen M_orbs (gens.getD i [])) (indexedToSPoly secReps (yList.getD j [])) ζ =
      pairInner (expandGen M_orbs (gens.getD i [])) (applyYoungR op (v.getD j [])) ζ :=
    pairInner_congr_right _ ζ (fun ξ => (hR ⟨j, hj⟩ ξ).symm)
  have h2 : pairInner (expandGen M_orbs (gens.getD i [])) (applyYoungR op (v.getD j [])) ζ =
      pairInner (applyYoungL op (expandGen M_orbs (gens.getD i []))) (v.getD j []) ζ :=
    (pairInner_applyYoung_adj op hop _ _ ζ).symm
  have h3 : pairInner (applyYoungL op (expandGen M_orbs (gens.getD i []))) (v.getD j []) ζ =
      pairInner (scaleSPoly 24 (v.getD i [])) (v.getD j []) ζ :=
    pairInner_congr_left _ ζ (fun ξ => by
      rw [evalSPoly_scaleSPoly]; exact (hL ⟨i, hi⟩ ξ).symm)
  rw [h1, h2, h3, pairInner_scale_left]
  norm_cast

lemma eval_accumDeltasGenYKron {d : ℕ} (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op : YoungOp) (hop : op.isValid = true)
    (v : List SPoly) (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11)))
    (hL : ∀ i : Fin d, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v.getD i.val []) ξ =
      evalSPoly (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) ξ)
    (hR : ∀ j : Fin d, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op (v.getD j.val [])) ξ =
      evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ξ)
    (ζ : Fin 5 → ℂ) :
    ∀ (ds : List DeltaEntry) (acc res : List ℤ),
      acc.length = 333 →
      (∀ t ∈ ds, t.1 ≤ t.2.1 ∧ t.2.1 < d) →
      accumDeltasGenYKron orbOracle orbReps secReps M_orbs gens yList ds acc = some res →
      res.length = 333 ∧
      evalOrbVec orbReps res ζ = evalOrbVec orbReps acc ζ + (24 : ℂ) * blockDeltaInt ds v ζ
  | [], acc, res, hacc, _, h => by
    simp only [accumDeltasGenYKron, Option.some.injEq] at h
    subst h; exact ⟨hacc, by simp [blockDeltaInt]⟩
  | t :: ds, acc, res, hacc, hds, h => by
    simp only [accumDeltasGenYKron] at h
    cases hpk : packPairInnerAux orbOracle orbReps 17 1
        (expandGen M_orbs (gens.getD t.1 []))
        (indexedToSPoly secReps (yList.getD t.2.1 [])) 0 0 with
    | none => rw [hpk] at h; cases h
    | some r =>
      rw [hpk] at h; dsimp only at h
      by_cases hab : r.2 < 65536
      · simp only [hab, ↓reduceIte] at h
        cases hunp : unpackSignedInt 17 333 r.1 with
        | none => rw [hunp] at h; cases h
        | some cs =>
          rw [hunp] at h; dsimp only at h
          rw [forceListIntAux_eq, strictAddScaledVec_eq] at h
          obtain ⟨c, hb, _, hpk_eq, hev⟩ := packPairInnerAux_sound orbOracle orbReps 17 1 _ _ 0 r.1 0 r.2 hpk
          simp only [Nat.sub_zero, zero_add] at hb hpk_eq
          have hcs := unpackSignedInt_eq_fin 17 (by omega) c r.1 cs
            (fun k => by
              have h1 := hb k
              have h2 : (r.2 : ℤ) < (2 : ℤ) ^ (17 - 1) := by norm_num; exact_mod_cast hab
              linarith)
            hpk_eq hunp
          have ht := hds t (by simp)
          have hih := eval_accumDeltasGenYKron orbOracle orbReps secReps M_orbs op hop v gens yList hL hR ζ ds
            (addScaledVec (if (t.1 == t.2.1) = true then t.2.2.1 else 2 * t.2.2.1) cs acc) res
            (by rw [addScaledVec_length, hacc])
            (fun u hu => hds u (by simp [hu])) h
          refine ⟨hih.1, ?_⟩
          rw [hih.2, evalOrbVec_addScaled orbReps _ cs acc hcs.1 hacc ζ]
          have hcs_ev : evalOrbVec orbReps cs ζ = (24 : ℂ) * pairInner (v.getD t.1 []) (v.getD t.2.1 []) ζ := by
            unfold evalOrbVec
            have h1 := hev ζ
            simp only [Int.cast_one, one_mul] at h1
            have h2 : ∑ k : Fin 333, (cs.getD k.val 0 : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ =
                ∑ k : Fin 333, (c k : ℂ) * orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
              apply Finset.sum_congr rfl; intro k _; rw [hcs.2 k]
            rw [h2, ← h1]
            exact pairInner_gen_y_eq secReps M_orbs op hop v gens yList hL hR t.1 t.2.1 (by omega) ht.2 ζ
          rw [hcs_ev]
          simp only [blockDeltaInt, List.map_cons, List.sum_cons]; ring
      · simp only [hab, ↓reduceIte] at h; cases h

lemma eval_checkBlockDeltasGenYKron {d : ℕ} (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op : YoungOp) (hop : op.isValid = true)
    (v : List SPoly) (gens : List (List GenTerm)) (yList : List (List (ℤ × BitPath 11)))
    (hL : ∀ i : Fin d, ∀ ξ : Fin 5 → ℂ, (24 : ℂ) * evalSPoly (v.getD i.val []) ξ =
      evalSPoly (applyYoungL op (expandGen M_orbs (gens.getD i.val []))) ξ)
    (hR : ∀ j : Fin d, ∀ ξ : Fin 5 → ℂ, evalSPoly (applyYoungR op (v.getD j.val [])) ξ =
      evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ξ)
    (deltas : List DeltaEntry) (hdel : ∀ t ∈ deltas, t.1 ≤ t.2.1 ∧ t.2.1 < d)
    (delTarget : List ℤ)
    (hchk : checkBlockDeltasGenYKron orbOracle orbReps secReps M_orbs gens yList deltas delTarget = true)
    (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps delTarget ζ = blockDeltaInt deltas v ζ := by
  unfold checkBlockDeltasGenYKron at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨_, hchk⟩
  cases h : accumDeltasGenYKron orbOracle orbReps secReps M_orbs gens yList deltas (List.replicate 333 0) with
  | none => rw [h] at hchk; simp at hchk
  | some res =>
    rw [h] at hchk; dsimp only at hchk
    have hev := eval_accumDeltasGenYKron orbOracle orbReps secReps M_orbs op hop v gens yList hL hR ζ
      deltas (List.replicate 333 0) res List.length_replicate hdel h
    have h24 : (24 : ℂ) * evalOrbVec orbReps delTarget ζ = (24 : ℂ) * blockDeltaInt deltas v ζ := by
      rw [← evalOrbVec_of_checkEqScaled24 orbReps res delTarget hchk ζ, hev.2, evalOrbVec_zero, zero_add]
    exact mul_left_cancel₀ (by norm_num) h24

end DualSmaleLp.U6L2
