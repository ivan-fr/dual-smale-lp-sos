/-
  DualSmaleLp/Degree6UnweightedL2/Q0Split.lean

  Row-chunked / permutation-subset Kronecker `Q0` verification engine.
  Allows partitioning any block's rows by `tauPos` subsets so each shard only
  builds `yTable` for 2–4 permutations (instead of 5–15), cutting peak RAM by 3–5x
  while reusing the already-verified basis lemmas (`checkBasisRowsKron_sound`)
  with zero additional basis work.
-/

import DualSmaleLp.Degree6UnweightedL2.Core

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp.U6L2

/-! ### 1. Generator Remap Checker (`tauPos` remapped into small `tauSub`) -/

def checkGenRemapTerm (tauSub : List Perm5) (M_len : ℕ) (tOrig tSub : GenTerm) : Bool :=
  (tSub.1 == tOrig.1) &&
  (tSub.2.1 == tOrig.2.1) &&
  (tSub.2.2.1 == tOrig.2.2.1) &&
  (tSub.2.2.2.1 == tOrig.2.2.2.1) &&
  Perm5.isInvPair tSub.2.2.1 tSub.2.2.2.1 &&
  (tSub.2.1 < M_len) &&
  (tSub.2.2.2.2 < tauSub.length) &&
  (tauSub.getD tSub.2.2.2.2 idPerm5 == tSub.2.2.2.1)

def checkGenRemapRow (tauSub : List Perm5) (M_len : ℕ) : List GenTerm → List GenTerm → Bool
  | [], [] => true
  | tO :: os, tS :: ss => checkGenRemapTerm tauSub M_len tO tS && checkGenRemapRow tauSub M_len os ss
  | _, _ => false

def checkGenRemapRows (tauSub : List Perm5) (M_len d : ℕ) (gOrig : List (List GenTerm)) :
    List ℕ → List (List GenTerm) → Bool
  | [], [] => true
  | idx :: is, gS :: gs =>
    (idx < d) && checkGenRemapRow tauSub M_len (gOrig.getD idx []) gS &&
      checkGenRemapRows tauSub M_len d gOrig is gs
  | _, _ => false

lemma checkGenRemapRow_sound (tauSub : List Perm5) (M_orbs : List Mon5) :
    ∀ (gO gS : List GenTerm), checkGenRemapRow tauSub M_orbs.length gO gS = true →
      expandGen M_orbs gS = expandGen M_orbs gO ∧
      ∀ t ∈ gS, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
        tauSub.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauSub.length
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _ :: _, h => by simp [checkGenRemapRow] at h
  | _ :: _, [], h => by simp [checkGenRemapRow] at h
  | tO :: os, tS :: ss, h => by
    simp only [checkGenRemapRow, Bool.and_eq_true] at h
    rcases h with ⟨ht, hrest⟩
    have ih := checkGenRemapRow_sound tauSub M_orbs os ss hrest
    simp only [checkGenRemapTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨hc, hoi⟩, htau⟩, htauInv⟩, hinv⟩, hM⟩, htpLt⟩, htpEq⟩
    refine ⟨?_, ?_⟩
    · rcases tO with ⟨cO, oiO, tauO, tiO, tpO⟩
      rcases tS with ⟨cS, oiS, tauS, tiS, tpS⟩
      dsimp only at hc hoi htau
      subst hc; subst hoi; subst htau
      simp only [expandGen, List.map_cons]
      exact congrArg _ ih.1
    · intro t htmem
      simp only [List.mem_cons] at htmem
      rcases htmem with rfl | htmem
      · exact ⟨hinv, hM, htpEq, htpLt⟩
      · exact ih.2 t htmem

lemma checkGenRemapRows_sound (tauSub : List Perm5) (M_orbs : List Mon5) (d : ℕ)
    (gOrig : List (List GenTerm)) :
    ∀ (rowIdxs : List ℕ) (gSub : List (List GenTerm)),
      checkGenRemapRows tauSub M_orbs.length d gOrig rowIdxs gSub = true →
      gSub.length = rowIdxs.length ∧
      (∀ r : Fin rowIdxs.length, rowIdxs.getD r.val 0 < d) ∧
      (∀ r : Fin rowIdxs.length, expandGen M_orbs (gSub.getD r.val []) =
        expandGen M_orbs (gOrig.getD (rowIdxs.getD r.val 0) [])) ∧
      (∀ r : Fin rowIdxs.length, ∀ t ∈ gSub.getD r.val [],
        Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
        tauSub.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauSub.length)
  | [], [], _ => ⟨rfl, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | [], _ :: _, h => by simp [checkGenRemapRows] at h
  | _ :: _, [], h => by simp [checkGenRemapRows] at h
  | idx :: is, gS :: gs, h => by
    simp only [checkGenRemapRows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hidx, hrow⟩, hrest⟩
    have hrow_s := checkGenRemapRow_sound tauSub M_orbs (gOrig.getD idx []) gS hrow
    have ih := checkGenRemapRows_sound tauSub M_orbs d gOrig is gs hrest
    refine ⟨by simp [ih.1], ?_, ?_, ?_⟩
    · intro r; refine Fin.cases ?_ ?_ r
      · simpa using hidx
      · intro k; simpa using ih.2.1 k
    · intro r; refine Fin.cases ?_ ?_ r
      · simpa using hrow_s.1
      · intro k; simpa using ih.2.2.1 k
    · intro r; refine Fin.cases ?_ ?_ r
      · simpa using hrow_s.2
      · intro k; simpa using ih.2.2.2 k

/-! ### 2. Chunked `Q0` Contraction Checker & Soundness -/

noncomputable def blockQ0Chunk (d : ℕ) (rowIdxs : List ℕ) (Q0 : List (List ℤ))
    (v : List SPoly) (ζ : Fin 5 → ℂ) : ℂ :=
  ∑ r : Fin rowIdxs.length, ∑ j : Fin d,
    (((Q0.getD (rowIdxs.getD r.val 0) []).getD j.val 0 : ℤ) : ℂ) *
      pairInner (v.getD (rowIdxs.getD r.val 0) []) (v.getD j.val []) ζ

def checkBlockChunkQ0Kron (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (secLen : ℕ)
    (M_orbs : List Mon5) (tauSub : List Perm5) (rowIdxs : List ℕ)
    (Q0 : List (List ℤ)) (gSub : List (List GenTerm))
    (yList : List (List (ℤ × BitPath 11))) (q0Chunk : List ℤ) : Bool :=
  let secMons := (FT.toList secReps).take secLen
  let qSub := rowIdxs.map (fun i => Q0.getD i [])
  (q0Chunk.length == 333) && (secMons.length == secLen) &&
  match computeBlockWPack secOracle secReps secLen M_orbs.length tauSub qSub gSub yList with
  | none => false
  | some wChunk =>
    match packProjectSector orbOracle orbReps secMons secLen M_orbs wChunk 0 0 with
    | none => false
    | some (qPk, qAb) =>
      (qPk == kronPack 58 q0Chunk) && (qAb + listAbsSum q0Chunk < 288230376151711744)

/-- Soundness of `computeBlockWPack` on any `m`-row subset `rowIdxs` with remapped `tauSub` & `gSub`. -/
lemma computeBlockWPack_chunk_sound {d secLen : ℕ}
    (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op : YoungOp) (hop : op.isValid = true)
    (tauSub : List Perm5) (rowIdxs : List ℕ)
    (Q0 : List (List ℤ)) (v : List SPoly) (gOrig gSub : List (List GenTerm))
    (yList : List (List (ℤ × BitPath 11))) (wOut : List (ℤ × ℕ))
    (hQlen : Q0.length = d) (hQrows : ∀ qr ∈ Q0, qr.length = d)
    (hylen : yList.length = d)
    (hremap : checkGenRemapRows tauSub M_orbs.length d gOrig rowIdxs gSub = true)
    (hGen : ∀ i : Fin d, ∀ ξ : Fin 5 → ℂ,
      (24 : ℂ) * evalSPoly (v.getD i.val []) ξ = evalSPoly (applyYoungL op (expandGen M_orbs (gOrig.getD i.val []))) ξ)
    (hY : ∀ j : Fin d, ∀ ξ : Fin 5 → ℂ,
      evalSPoly (applyYoungR op (v.getD j.val [])) ξ = evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ξ)
    (hcomp : computeBlockWPack secOracle secReps secLen M_orbs.length tauSub
      (rowIdxs.map (fun i => Q0.getD i [])) gSub yList = some wOut) :
    wOut.length = M_orbs.length ∧
    ∃ W : Fin M_orbs.length → Fin secLen → ℤ,
      (∀ o : Fin M_orbs.length, ∀ k : Fin secLen, |W o k| ≤ ((wOut.getD o.val (0, 0)).2 : ℤ)) ∧
      (∀ o : Fin M_orbs.length, ∑ k : Fin secLen, W o k * ((2 : ℤ) ^ 58) ^ k.val = (wOut.getD o.val (0, 0)).1) ∧
      (∀ ζ : Fin 5 → ℂ,
        (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (W o k : ℂ) *
          pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, (FT.toList secReps).getD k.val zeroMon)] ζ) =
        (24 : ℂ) * blockQ0Chunk d rowIdxs Q0 v ζ) := by
  obtain ⟨hgSub_len, hidx_lt, hexp_eq, hmeta_sub⟩ := checkGenRemapRows_sound tauSub M_orbs d gOrig rowIdxs gSub hremap
  unfold computeBlockWPack at hcomp
  cases hyt : mapOpt (fun tauInv => mapOpt (fun y => packPermIndexedAux secOracle secReps secLen tauInv y 0 0) yList) tauSub with
  | none => rw [hyt] at hcomp; cases hcomp
  | some yTable =>
    rw [hyt] at hcomp
    have hwOut_eq : wOut = accumBlockWPackRows yTable (rowIdxs.map (fun i => Q0.getD i [])) gSub (List.replicate M_orbs.length (0, 0)) :=
      (Option.some.inj hcomp).symm
    have hyt_s := mapOpt_sound _ tauSub yTable hyt
    have hcs_ex : ∀ (tp : ℕ), tp < tauSub.length →
        ∃ csRow : Fin d → Fin secLen → ℤ,
          (∀ j : Fin d, ∀ k : Fin secLen, |csRow j k| ≤ (((yTable.getD tp []).getD j.val (0, 0)).2 : ℤ)) ∧
          (∀ j : Fin d, ∑ k : Fin secLen, csRow j k * ((2 : ℤ) ^ 58) ^ k.val = ((yTable.getD tp []).getD j.val (0, 0)).1) ∧
          (∀ j : Fin d, ∀ ξ : Fin 5 → ℂ,
            evalSPoly (permSPoly (tauSub.getD tp idPerm5) (indexedToSPoly secReps (yList.getD j.val []))) ξ =
              ∑ k : Fin secLen, (csRow j k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ξ) ∧
          (yTable.getD tp []).length = d := by
      intro tp htp
      have hyt_len : yTable.length = tauSub.length := hyt_s.1
      have htp_y : tp < yTable.length := hyt_len.symm ▸ htp
      have hrow_opt := hyt_s.2 tp htp htp_y
      have hrow_s := mapOpt_sound _ yList yTable[tp] hrow_opt
      have hget_tp : yTable.getD tp [] = yTable[tp] := getD_eq_getElem_self yTable [] tp htp_y
      have htau_tp : tauSub.getD tp idPerm5 = tauSub[tp] := getD_eq_getElem_self tauSub idPerm5 tp htp
      have hcol : ∀ j : Fin d,
          ∃ cs : Fin secLen → ℤ,
            (∀ k : Fin secLen, |cs k| ≤ (((yTable.getD tp []).getD j.val (0, 0)).2 : ℤ)) ∧
            (∑ k : Fin secLen, cs k * ((2 : ℤ) ^ 58) ^ k.val = ((yTable.getD tp []).getD j.val (0, 0)).1) ∧
            (∀ ξ : Fin 5 → ℂ,
              evalSPoly (permSPoly (tauSub.getD tp idPerm5) (indexedToSPoly secReps (yList.getD j.val []))) ξ =
                ∑ k : Fin secLen, (cs k : ℂ) * evalMon5 ((FT.toList secReps).getD k.val zeroMon) ξ) := by
        intro j
        have hjy : j.val < yList.length := hylen.symm ▸ j.isLt
        have hjt : j.val < yTable[tp].length := hrow_s.1.symm ▸ hjy
        have hpk := hrow_s.2 j.val hjy hjt
        have hget_j : (yTable.getD tp []).getD j.val (0, 0) = yTable[tp][j.val] := by
          rw [hget_tp, getD_eq_getElem_self _ (0, 0) j.val hjt]
        have hy_j : yList.getD j.val [] = yList[j.val] := getD_eq_getElem_self yList [] j.val hjy
        obtain ⟨cs, hb, _, hpk_eq, hev⟩ := packPermIndexedAux_sound secOracle secReps secLen tauSub[tp] yList[j.val]
          0 yTable[tp][j.val].1 0 yTable[tp][j.val].2 hpk
        simp only [Nat.sub_zero, zero_add] at hb hpk_eq
        refine ⟨cs, fun k => by rw [hget_j]; exact hb k, by rw [hget_j]; exact hpk_eq, fun ξ => ?_⟩
        rw [htau_tp, hy_j]; exact hev ξ
      choose csRow hcsRow using hcol
      exact ⟨csRow, fun j k => (hcsRow j).1 k, fun j => (hcsRow j).2.1, fun j => (hcsRow j).2.2,
        by rw [hget_tp, hrow_s.1, hylen]⟩
    have hstep_gen : ∀ (qRow : List ℤ) (gRow : List GenTerm) (W0 : List (ℤ × ℕ)) (F0 : Fin M_orbs.length → Fin secLen → ℤ),
        qRow.length = d →
        W0.length = M_orbs.length →
        (∀ t ∈ gRow, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
          tauSub.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauSub.length) →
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
          dsimp only [Wmid, Fmid]; rw [hupd]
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
            rw [hval] at hf0; linarith
          · have hne : o.val ≠ oi := fun h => ho (Fin.ext h)
            simp only [ho, hne, ↓reduceIte]; exact hFb o k
        have hFmid_p : ∀ o : Fin M_orbs.length, ∑ k : Fin secLen, Fmid o k * ((2 : ℤ) ^ 58) ^ k.val = (Wmid.getD o.val (0, 0)).1 := by
          intro o
          have hupd := updatePairList_getD oi c dp.1 dp.2 W0 o.val (hWlen.symm ▸ o.isLt)
          dsimp only [Wmid, Fmid]; rw [hupd]
          by_cases ho : o = o0
          · subst ho
            have hval : o0.val = oi := rfl
            simp only [hval, ↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            have hp0 := hFp o0; rw [hval] at hp0; rw [hp0, hdot.2.2]
          · have hne : o.val ≠ oi := fun h => ho (Fin.ext h)
            simp only [ho, hne, ↓reduceIte]; exact hFp o
        have hrest := ih Wmid Fmid hqr hWmid_len (fun x hx => hgt x (by simp [hx])) hFmid_b hFmid_p
        have hW1_eq : accumGenWPack yTable qRow ((c, oi, tau, tauInv, tauPos) :: ts) W0 =
            accumGenWPack yTable qRow ts Wmid := by
          simp only [accumGenWPack, strictIntNat_eq]; rfl
        dsimp only; rw [hW1_eq]
        refine ⟨hrest.1, ?_⟩
        obtain ⟨F1, hF1b, hF1p, hF1ev⟩ := hrest.2
        refine ⟨F1, hF1b, hF1p, fun ζ => ?_⟩
        rw [hF1ev ζ]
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
            simp_rw [hterm]; push_cast; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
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
    have hrows : ∀ (m : ℕ) (qRows : List (List ℤ)) (gRows : List (List GenTerm))
        (W0 : List (ℤ × ℕ)) (F0 : Fin M_orbs.length → Fin secLen → ℤ),
        qRows.length = m → gRows.length = m → W0.length = M_orbs.length →
        (∀ qr ∈ qRows, qr.length = d) →
        (∀ gr ∈ gRows, ∀ t ∈ gr, Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
          tauSub.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauSub.length) →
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
    have hQsub_rows : ∀ qr ∈ rowIdxs.map (fun i => Q0.getD i []), qr.length = d := by
      intro qr hqr
      obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hqr
      obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hidx_mem
      have hlt_d : rowIdxs[r] < d := by
        have h1 := hidx_lt ⟨r, hr_lt⟩
        rwa [getD_eq_getElem_self rowIdxs 0 r hr_lt] at h1
      have hlt_Q : rowIdxs[r] < Q0.length := hQlen.symm ▸ hlt_d
      rw [getD_eq_getElem_self Q0 [] rowIdxs[r] hlt_Q]
      exact hQrows Q0[rowIdxs[r]] (List.getElem_mem hlt_Q)
    have hg_all : ∀ gr ∈ gSub, ∀ t ∈ gr,
        Perm5.isInvPair t.2.2.1 t.2.2.2.1 = true ∧ t.2.1 < M_orbs.length ∧
        tauSub.getD t.2.2.2.2 idPerm5 = t.2.2.2.1 ∧ t.2.2.2.2 < tauSub.length := by
      intro gr hgr t ht
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hgr
      have hr' : r < rowIdxs.length := hgSub_len ▸ hr
      rw [← getD_eq_getElem_self gSub [] r hr] at ht
      exact hmeta_sub ⟨r, hr'⟩ t ht
    have hzero_get : ∀ o : Fin M_orbs.length, (List.replicate M_orbs.length ((0 : ℤ), (0 : ℕ))).getD o.val (0, 0) = (0, 0) := by
      intro o
      rw [getD_eq_getElem_self _ (0, 0) o.val (by simp [o.isLt]), List.getElem_replicate]
    have hmain := hrows rowIdxs.length (rowIdxs.map (fun i => Q0.getD i [])) gSub
      (List.replicate M_orbs.length (0, 0)) (fun _ _ => 0)
      (List.length_map ..) hgSub_len (by simp) hQsub_rows hg_all
      (fun o _ => by rw [hzero_get o]; simp)
      (fun o => by rw [hzero_get o]; simp)
    rw [hwOut_eq]
    refine ⟨hmain.1, ?_⟩
    obtain ⟨W, hWb, hWp, hWev⟩ := hmain.2
    refine ⟨W, hWb, hWp, fun ζ => ?_⟩
    rw [hWev ζ]
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    unfold blockQ0Chunk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have hqget : (rowIdxs.map (fun i => Q0.getD i [])).getD r.val [] = Q0.getD (rowIdxs.getD r.val 0) [] := by
      rw [getD_eq_getElem_self _ [] r.val (by simp [r.isLt]), List.getElem_map,
          getD_eq_getElem_self rowIdxs 0 r.val r.isLt]
    rw [hqget, hexp_eq r]
    let idxFin : Fin d := ⟨rowIdxs.getD r.val 0, hidx_lt r⟩
    have hpair : (24 : ℂ) * pairInner (v.getD idxFin.val []) (v.getD j.val []) ζ =
        pairInner (expandGen M_orbs (gOrig.getD idxFin.val [])) (indexedToSPoly secReps (yList.getD j.val [])) ζ := by
      have h1 : (24 : ℂ) * pairInner (v.getD idxFin.val []) (v.getD j.val []) ζ =
          pairInner (applyYoungL op (expandGen M_orbs (gOrig.getD idxFin.val []))) (v.getD j.val []) ζ := by
        unfold pairInner; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro π _
        rw [← hGen idxFin (fun k => ζ (π k)), ← hGen idxFin (fun k => starRingEnd ℂ (ζ (π k)))]; ring
      rw [h1, pairInner_applyYoung_adj op hop]
      unfold pairInner; apply Finset.sum_congr rfl; intro π _
      rw [hY j (fun k => ζ (π k)), hY j (fun k => starRingEnd ℂ (ζ (π k)))]
    change (((Q0.getD idxFin.val []).getD j.val 0 : ℤ) : ℂ) * _ = _
    rw [← hpair]; ring

theorem eval_checkBlockChunkQ0Kron {d secLen : ℕ}
    (orbOracle : Mon5 → BitPath 9) (orbReps : FT Mon5 9)
    (secOracle : Mon5 → BitPath 11) (secReps : FT Mon5 11) (M_orbs : List Mon5)
    (op : YoungOp) (hop : op.isValid = true)
    (tauSub : List Perm5) (rowIdxs : List ℕ)
    (Q0 : List (List ℤ)) (v : List SPoly) (gOrig gSub : List (List GenTerm))
    (yList : List (List (ℤ × BitPath 11))) (q0Chunk : List ℤ)
    (hQlen : Q0.length = d) (hQrows : ∀ qr ∈ Q0, qr.length = d) (hylen : yList.length = d)
    (hremap : checkGenRemapRows tauSub M_orbs.length d gOrig rowIdxs gSub = true)
    (hGen : ∀ i : Fin d, ∀ ξ : Fin 5 → ℂ,
      (24 : ℂ) * evalSPoly (v.getD i.val []) ξ = evalSPoly (applyYoungL op (expandGen M_orbs (gOrig.getD i.val []))) ξ)
    (hY : ∀ j : Fin d, ∀ ξ : Fin 5 → ℂ,
      evalSPoly (applyYoungR op (v.getD j.val [])) ξ = evalSPoly (indexedToSPoly secReps (yList.getD j.val [])) ξ)
    (hchk : checkBlockChunkQ0Kron orbOracle orbReps secOracle secReps secLen M_orbs
      tauSub rowIdxs Q0 gSub yList q0Chunk = true)
    (ζ : Fin 5 → ℂ) :
    evalOrbVec orbReps q0Chunk ζ = (24 : ℂ) * blockQ0Chunk d rowIdxs Q0 v ζ := by
  unfold checkBlockChunkQ0Kron at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hqt_len, hsm_len⟩, hchk⟩
  set secMons := (FT.toList secReps).take secLen
  cases hw : computeBlockWPack secOracle secReps secLen M_orbs.length tauSub
      (rowIdxs.map (fun i => Q0.getD i [])) gSub yList with
  | none => rw [hw] at hchk; simp at hchk
  | some wChunk =>
    rw [hw] at hchk; dsimp only at hchk
    cases hp : packProjectSector orbOracle orbReps secMons secLen M_orbs wChunk 0 0 with
    | none => rw [hp] at hchk; simp at hchk
    | some r =>
      rw [hp] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨hl, W, hb, hpW, heW⟩ := computeBlockWPack_chunk_sound secOracle secReps M_orbs op hop
        tauSub rowIdxs Q0 v gOrig gSub yList wChunk hQlen hQrows hylen hremap hGen hY hw
      obtain ⟨out, hout_b, _, hout_p, hout_ev⟩ :=
        packProjectSector_sound orbOracle orbReps secMons secLen hsm_len M_orbs wChunk W 0 r.1 0 r.2
          hl hb hpW hp
      simp only [Nat.sub_zero, zero_add] at hout_b hout_p
      have hpack_t : ∑ k : Fin 333, q0Chunk.getD k.val 0 * ((2 : ℤ) ^ 58) ^ k.val = r.1 := by
        rw [hchk.1, kronPack_eq_fin_sum]
        refine Finset.sum_bij (fun k _ => ⟨k.val, hqt_len.symm ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro i _ j _ h; exact Fin.ext (congrArg (fun x : Fin q0Chunk.length => x.val) h)
        · intro k _; exact ⟨⟨k.val, hqt_len ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _; rfl
      have hceq : ∀ k : Fin 333, out k = q0Chunk.getD k.val 0 :=
        fin_eq_of_kron_eq 58 out (fun k => q0Chunk.getD k.val 0)
          (fun k => by
            have ht_mem : q0Chunk.getD k.val 0 ∈ q0Chunk := by
              rw [getD_eq_getElem_self q0Chunk 0 k.val (hqt_len.symm ▸ k.isLt)]; exact List.getElem_mem _
            have ht_le := abs_le_listAbsSum q0Chunk _ ht_mem
            have ho_le := hout_b k
            have htri := abs_sub (out k) (q0Chunk.getD k.val 0)
            have hlt : ((r.2 + listAbsSum q0Chunk : ℕ) : ℤ) < (2 : ℤ) ^ 58 := by exact_mod_cast hchk.2
            push_cast at hlt; linarith)
          (hout_p.trans hpack_t.symm)
      have hsec_get : ∀ k : Fin secLen, secMons.getD k.val zeroMon = (FT.toList secReps).getD k.val zeroMon := by
        intro k
        have hlt : k.val < secMons.length := hsm_len.symm ▸ k.isLt
        have hlt2 : k.val < (FT.toList secReps).length := by
          have htk : secMons.length = min secLen (FT.toList secReps).length := List.length_take
          omega
        rw [getD_eq_getElem_self secMons zeroMon k.val hlt,
            getD_eq_getElem_self (FT.toList secReps) zeroMon k.val hlt2]
        exact List.getElem_take
      have hev_eq : (∑ o : Fin M_orbs.length, ∑ k : Fin secLen, (W o k : ℂ) *
            pairInner [(1, M_orbs.getD o.val zeroMon)] [(1, secMons.getD k.val zeroMon)] ζ) =
          (24 : ℂ) * blockQ0Chunk d rowIdxs Q0 v ζ := by
        rw [← heW ζ]
        apply Finset.sum_congr rfl; intro o _
        apply Finset.sum_congr rfl; intro k _
        rw [hsec_get k]
      rw [← hev_eq, hout_ev ζ]
      unfold evalOrbVec
      apply Finset.sum_congr rfl; intro k _
      rw [hceq k]

/-! ### 3. Partition Recombination & 333-Vector Addition Lemmas -/

def checkRowPartition (d : ℕ) (chunks : List (List ℕ)) : Bool :=
  let flat := chunks.flatten
  (flat.length == d) && (List.range d).all (fun i => flat.count i == 1)

lemma sum_blockQ0Chunk_eq_list_sum (d : ℕ) (rowIdxs : List ℕ) (Q0 : List (List ℤ))
    (v : List SPoly) (ζ : Fin 5 → ℂ) :
    blockQ0Chunk d rowIdxs Q0 v ζ =
      (rowIdxs.map (fun i => ∑ j : Fin d, (((Q0.getD i []).getD j.val 0 : ℤ) : ℂ) *
        pairInner (v.getD i []) (v.getD j.val []) ζ)).sum := by
  unfold blockQ0Chunk
  rw [← Fin.sum_univ_getElem (l := rowIdxs.map _)]
  refine Finset.sum_bij (fun r _ => ⟨r.val, by simp [r.isLt]⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k _; exact ⟨⟨k.val, by simpa using k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro r _
    simp only [List.getElem_map, getD_eq_getElem_self rowIdxs 0 r.val r.isLt]

lemma blockQ0_eq_list_range_sum (d : ℕ) (Q0 : List (List ℤ)) (v : List SPoly) (ζ : Fin 5 → ℂ) :
    blockQ0 d Q0 v ζ =
      ((List.range d).map (fun i => ∑ j : Fin d, (((Q0.getD i []).getD j.val 0 : ℤ) : ℂ) *
        pairInner (v.getD i []) (v.getD j.val []) ζ)).sum := by
  unfold blockQ0
  rw [← Fin.sum_univ_getElem (l := (List.range d).map _)]
  refine Finset.sum_bij (fun i _ => ⟨i.val, by simp [i.isLt]⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k _; exact ⟨⟨k.val, by simpa using k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp

lemma perm_of_checkRowPartition (d : ℕ) (chunks : List (List ℕ))
    (h : checkRowPartition d chunks = true) :
    chunks.flatten.Perm (List.range d) := by
  unfold checkRowPartition at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨hlen, hcnt⟩
  have hsub : List.range d ⊆ chunks.flatten := by
    intro x hx
    have h1 : chunks.flatten.count x = 1 := hcnt x (List.mem_range.mp hx)
    exact List.count_pos_iff.mp (by omega)
  have hsp : (List.range d).Subperm chunks.flatten :=
    (List.nodup_range).subperm hsub
  have hlen_eq : chunks.flatten.length ≤ (List.range d).length := by
    rw [List.length_range, hlen]
  exact (hsp.perm_of_length_le hlen_eq).symm

theorem blockQ0_eq_sum_chunks (d : ℕ) (chunks : List (List ℕ))
    (Q0 : List (List ℤ)) (v : List SPoly) (ζ : Fin 5 → ℂ)
    (hpart : checkRowPartition d chunks = true) :
    (chunks.map (fun rowIdxs => blockQ0Chunk d rowIdxs Q0 v ζ)).sum = blockQ0 d Q0 v ζ := by
  let f : ℕ → ℂ := fun i =>
    ∑ j : Fin d, (((Q0.getD i []).getD j.val 0 : ℤ) : ℂ) *
      pairInner (v.getD i []) (v.getD j.val []) ζ
  have hchunks : (chunks.map (fun rowIdxs => blockQ0Chunk d rowIdxs Q0 v ζ)).sum =
      (chunks.flatten.map f).sum := by
    have h1 : chunks.map (fun rowIdxs => blockQ0Chunk d rowIdxs Q0 v ζ) =
        chunks.map (fun rowIdxs => (rowIdxs.map f).sum) :=
      List.map_congr_left (fun rowIdxs _ => sum_blockQ0Chunk_eq_list_sum d rowIdxs Q0 v ζ)
    rw [h1, List.map_flatten, List.sum_flatten, List.map_map]; rfl
  rw [hchunks, blockQ0_eq_list_range_sum]
  exact ((perm_of_checkRowPartition d chunks hpart).map f).sum_eq

def checkVecSumEq (vs : List (List ℤ)) (target : List ℤ) : Bool :=
  (List.range 333).all (fun k => (vs.map (fun v => v.getD k 0)).sum == target.getD k 0)

theorem evalOrbVec_of_checkVecSumEq (orbReps : FT Mon5 9) (vs : List (List ℤ)) (target : List ℤ)
    (h : checkVecSumEq vs target = true) (ζ : Fin 5 → ℂ) :
    (vs.map (fun v => evalOrbVec orbReps v ζ)).sum = evalOrbVec orbReps target ζ := by
  unfold checkVecSumEq at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hsum : ∀ (l : List (List ℤ)),
      (l.map (fun v => evalOrbVec orbReps v ζ)).sum =
        ∑ k : Fin 333, (((l.map (fun v => v.getD k.val 0)).sum : ℤ) : ℂ) *
          orbPairSum ((FT.toList orbReps).getD k.val zeroMon) ζ := by
    intro l
    induction l with
    | nil => simp [evalOrbVec]
    | cons v rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rfl
  rw [hsum vs]
  unfold evalOrbVec
  apply Finset.sum_congr rfl; intro k _
  rw [h k.val k.isLt]

end DualSmaleLp.U6L2
