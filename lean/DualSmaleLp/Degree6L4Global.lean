/-
  DualSmaleLp/Degree6L4Global.lean

  **Unconditional Pure Algebraic Sum-of-Squares Proof of the Global `L^4` Dual Smale
  Mean Value Inequality for ALL Complex Sextic Polynomials (`n = 6`)**,
  with strict equality characterization:
    `Φ_{6,4}(P) = (1 / 5) * ∑_{j=1}^5 ‖6 P(ζ_j) / ζ_j‖^4 ≥ 1`,
  with equality if and only if `ζ_1 = ζ_2 = ζ_3 = ζ_4 = ζ_5` (i.e. `P` is an extremal
  sextic `P(z) = (1 - (1 - c * z)^6) / (6 * c)`).

  Proof architecture (100% pure algebraic SOS, zero `Real.sqrt`, zero case splits,
  pure kernel reduction, strictly `[propext, Classical.choice, Quot.sound]`):
  1. `k = 1` weighted Cauchy-Schwarz (`AllNWeightedL4` curvature-optimal weight):
       `(5 * Q) * Φ_{6,4}(w) = (∑ ‖w_j‖^4) * (∑ ‖6 Q_j‖^4) ≥ (∑ ‖w_j‖^2 * ‖6 Q_j‖^2)^2 = L^2`,
     where `S = ∑ ‖w_j‖^2` and `Q = ∑ ‖w_j‖^4`.
  2. Square-root-free AM-GM identity:
       `(5 * Q + S^2)^2 = 20 * S^2 * Q + (5 * Q - S^2)^2 ≥ 20 * S^2 * Q`.
     Hence `2 * S * L ≥ 5 * Q + S^2` implies `L^2 ≥ 5 * Q`, hence `Φ_{6,4}(w) ≥ 1`.
  3. Multiplier-1 (`S = ∑ ‖w_j‖^2`) exact `S_5`-symmetric rational SOS identity (`G6_exact_sos`)
     inside the single charge sector `C42 = holo_4 × ah_2` (reduced to 4 `S_4`-isotypic blocks
     of dimensions `triv: 20, V2: 10, V3: 25, V3p: 6`, total 669 rational squares):
       `2 * S^2 * ∑_{cyc} ‖A6 w_j w_{≠j}‖^2 - 100 * S * (5 * Q + S^2) = ∑_{cyc} G6SosBlock w_j w_{≠j} ≥ 0`,
     where `A6 a b c d e = 10 * a * (6 * Q_a)`, and the final `V3` diagonal square is
       `(38575897043 / 127722258432) * ‖((b + c) - (d + e)) * starRingEnd ℂ a ^ 2‖^2`
     averaged over `S_4`, yielding immediate strict uniqueness `w 0 = w 1 = w 2 = w 3 = w 4`.
     All polynomial and Gram-matrix identities are verified inside Lean's pure kernel via
     sound integer reflection (`rfl`).
-/

import DualSmaleLp.Defs

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp

/-! ### Part 1: Explicit Sextic Quotient Numerator `A6` and `P6` -/

/-- Scaled sextic quotient numerator `A6 a b c d e = 10 * a * (6 * Q_a)`. -/
noncomputable def A6 (a b c d e : ℂ) : ℂ :=
  30 * a - 10 * (b + c + d + e) +
    5 * (b * c + b * d + b * e + c * d + c * e + d * e) / a -
    3 * (b * c * d + b * c * e + b * d * e + c * d * e) / a ^ 2 +
    2 * (b * c * d * e) / a ^ 3

/-- Cleared degree-4 homogeneous sextic numerator `a^3 * A6 a b c d e`. -/
private noncomputable def n6L4P6 (a b c d e : ℂ) : ℂ :=
  30 * a ^ 4 - 10 * (b + c + d + e) * a ^ 3 +
    5 * (b * c + b * d + b * e + c * d + c * e + d * e) * a ^ 2 -
    3 * (b * c * d + b * c * e + b * d * e + c * d * e) * a +
    2 * (b * c * d * e)

private lemma n6L4_pow3_mul_A6 (a b c d e : ℂ) (ha : a ≠ 0) :
    a ^ 3 * A6 a b c d e = n6L4P6 a b c d e := by
  unfold A6 n6L4P6
  field_simp [ha]

private lemma six_mul_quotient_zero_eq_A6 (w : Fin 5 → ℂ) (hw0 : w 0 ≠ 0) :
    (6 : ℂ) * dualSmaleQuotient 6 w 0 = A6 (w 0) (w 1) (w 2) (w 3) (w 4) / (10 * w 0) := by
  unfold dualSmaleQuotient A6
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw0]
  ring

private lemma six_mul_quotient_one_eq_A6 (w : Fin 5 → ℂ) (hw1 : w 1 ≠ 0) :
    (6 : ℂ) * dualSmaleQuotient 6 w 1 = A6 (w 1) (w 2) (w 3) (w 4) (w 0) / (10 * w 1) := by
  unfold dualSmaleQuotient A6
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw1]
  ring

private lemma six_mul_quotient_two_eq_A6 (w : Fin 5 → ℂ) (hw2 : w 2 ≠ 0) :
    (6 : ℂ) * dualSmaleQuotient 6 w 2 = A6 (w 2) (w 3) (w 4) (w 0) (w 1) / (10 * w 2) := by
  unfold dualSmaleQuotient A6
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw2]
  ring

private lemma six_mul_quotient_three_eq_A6 (w : Fin 5 → ℂ) (hw3 : w 3 ≠ 0) :
    (6 : ℂ) * dualSmaleQuotient 6 w 3 = A6 (w 3) (w 4) (w 0) (w 1) (w 2) / (10 * w 3) := by
  unfold dualSmaleQuotient A6
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw3]
  ring

private lemma six_mul_quotient_four_eq_A6 (w : Fin 5 → ℂ) (hw4 : w 4 ≠ 0) :
    (6 : ℂ) * dualSmaleQuotient 6 w 4 = A6 (w 4) (w 0) (w 1) (w 2) (w 3) / (10 * w 4) := by
  unfold dualSmaleQuotient A6
  simp [Finset.sum_range_succ, elemSym]
  field_simp [hw4]
  ring

/-! ### Part 2: Pure-Kernel `S_4 × conj` & `S_5 × conj` Reflection Engine -/

private abbrev N6L4Tag := ℕ × ℕ × ℕ × ℕ × ℕ × ℤ

private inductive N6L4MTree
  | leaf
  | node (k : ℕ) (c : ℤ) (l r : N6L4MTree)

private def n6L4TreeAdd (k : ℕ) (val : ℤ) : N6L4MTree → N6L4MTree
  | .leaf => .node k val .leaf .leaf
  | .node nk c l r =>
    if k < nk then .node nk c (n6L4TreeAdd k val l) r
    else if nk < k then .node nk c l (n6L4TreeAdd k val r)
    else .node nk (c + val) l r

private def n6L4TreeMerge : N6L4MTree → N6L4MTree → N6L4MTree
  | .node k1 c1 l1 r1, .node _ c2 l2 r2 =>
    .node k1 (c1 + c2) (n6L4TreeMerge l1 l2) (n6L4TreeMerge r1 r2)
  | t, _ => t

private def n6L4TreeSameKeys : N6L4MTree → N6L4MTree → Bool
  | .leaf, .leaf => true
  | .node k1 _ l1 r1, .node k2 _ l2 r2 =>
    k1 == k2 && n6L4TreeSameKeys l1 l2 && n6L4TreeSameKeys r1 r2
  | _, _ => false

private def n6L4TreeIsZero : N6L4MTree → Bool
  | .leaf => true
  | .node _ c l r => c == 0 && n6L4TreeIsZero l && n6L4TreeIsZero r

private def n6L4RawKey (t0 t1 t2 t3 t4 : ℕ) : ℕ :=
  (((t0 * 64 + t1) * 64 + t2) * 64 + t3) * 64 + t4

private def n6L4SwapTag (t : ℕ) : ℕ := (t % 8) * 8 + (t / 8)

private def n6L4CanonS4 (t0 t1 t2 t3 t4 : ℕ) : ℕ :=
  let (a, b) := if t1 ≤ t2 then (t1, t2) else (t2, t1)
  let (c, d) := if t3 ≤ t4 then (t3, t4) else (t4, t3)
  let (a, c) := if a ≤ c then (a, c) else (c, a)
  let (b, d) := if b ≤ d then (b, d) else (d, b)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  n6L4RawKey t0 a b c d

private def n6L4CanonS4Conj (t0 t1 t2 t3 t4 : ℕ) : ℕ :=
  let k1 := n6L4CanonS4 t0 t1 t2 t3 t4
  let k2 := n6L4CanonS4 (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2)
              (n6L4SwapTag t3) (n6L4SwapTag t4)
  if k1 ≤ k2 then k1 else k2

private def n6L4Sort5 (t0 t1 t2 t3 t4 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a, b) := if t0 ≤ t1 then (t0, t1) else (t1, t0)
  let (c, d) := if t2 ≤ t3 then (t2, t3) else (t3, t2)
  let (a, c) := if a ≤ c then (a, c) else (c, a)
  let (b, d) := if b ≤ d then (b, d) else (d, b)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (d, e) := if d ≤ t4 then (d, t4) else (t4, d)
  let (c, d) := if c ≤ d then (c, d) else (d, c)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c, d, e)

private def n6L4CanonS5 (t0 t1 t2 t3 t4 : ℕ) : ℕ :=
  let (a, b, c, d, e) := n6L4Sort5 t0 t1 t2 t3 t4
  n6L4RawKey a b c d e

private def n6L4CanonS5Conj (t0 t1 t2 t3 t4 : ℕ) : ℕ :=
  let k1 := n6L4CanonS5 t0 t1 t2 t3 t4
  let k2 := n6L4CanonS5 (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2)
              (n6L4SwapTag t3) (n6L4SwapTag t4)
  if k1 ≤ k2 then k1 else k2

private def n6L4Vec4 {α : Type*} (x0 x1 x2 x3 : α) (i : Fin 4) : α :=
  match i.1 with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

private lemma n6L4Vec4_eq_vecCons {α : Type*} (x0 x1 x2 x3 : α) (i : Fin 4) :
    n6L4Vec4 x0 x1 x2 x3 i = (![x0, x1, x2, x3] : Fin 4 → α) i := by
  fin_cases i <;> rfl

private def n6L4MkPerm (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4)
    (h1 : n6L4Vec4 b0 b1 b2 b3 a0 = 0 ∧ n6L4Vec4 b0 b1 b2 b3 a1 = 1 ∧
          n6L4Vec4 b0 b1 b2 b3 a2 = 2 ∧ n6L4Vec4 b0 b1 b2 b3 a3 = 3)
    (h2 : n6L4Vec4 a0 a1 a2 a3 b0 = 0 ∧ n6L4Vec4 a0 a1 a2 a3 b1 = 1 ∧
          n6L4Vec4 a0 a1 a2 a3 b2 = 2 ∧ n6L4Vec4 a0 a1 a2 a3 b3 = 3) :
    Equiv.Perm (Fin 4) :=
  { toFun := n6L4Vec4 a0 a1 a2 a3
    invFun := n6L4Vec4 b0 b1 b2 b3
    left_inv := fun i => by fin_cases i; exact h1.1; exact h1.2.1; exact h1.2.2.1; exact h1.2.2.2
    right_inv := fun i => by fin_cases i; exact h2.1; exact h2.2.1; exact h2.2.2.1; exact h2.2.2.2 }

private def n6L4PermTag (σ : Equiv.Perm (Fin 4)) (t : N6L4Tag) : N6L4Tag :=
  let (t0, t1, t2, t3, t4, c) := t
  (t0, n6L4Vec4 t1 t2 t3 t4 (σ.symm 0), n6L4Vec4 t1 t2 t3 t4 (σ.symm 1),
       n6L4Vec4 t1 t2 t3 t4 (σ.symm 2), n6L4Vec4 t1 t2 t3 t4 (σ.symm 3), c)

private def n6L4ConjTag (t : N6L4Tag) : N6L4Tag :=
  let (t0, t1, t2, t3, t4, c) := t
  (n6L4SwapTag t0, n6L4SwapTag t1, n6L4SwapTag t2, n6L4SwapTag t3, n6L4SwapTag t4, c)

private def n6L4ValidTags (maxH maxA : ℕ) (ts : List N6L4Tag) : Bool :=
  ts.all fun (t0, t1, t2, t3, t4, _) =>
    t0 / 8 ≤ maxH && t0 % 8 ≤ maxA &&
    t1 / 8 ≤ maxH && t1 % 8 ≤ maxA &&
    t2 / 8 ≤ maxH && t2 % 8 ≤ maxA &&
    t3 / 8 ≤ maxH && t3 % 8 ≤ maxA &&
    t4 / 8 ≤ maxH && t4 % 8 ≤ maxA

private def n6L4AddRawList (sc : ℤ) (ts : List N6L4Tag) (t : N6L4MTree) : N6L4MTree :=
  ts.foldl (fun acc (t0, t1, t2, t3, t4, c) =>
    n6L4TreeAdd (n6L4RawKey t0 t1 t2 t3 t4) (sc * c) acc) t

private def n6L4AddMulRows (mult : ℤ) (vsList usList : List (List N6L4Tag)) (t : N6L4MTree) : N6L4MTree :=
  (vsList.zip usList).foldl (fun acc (vs, us) =>
    vs.foldl (fun acc1 (a0, a1, a2, a3, a4, c1) =>
      let mc1 := mult * c1
      us.foldl (fun acc2 (b0, b1, b2, b3, b4, c2) =>
        let k := n6L4CanonS4Conj (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4)
        n6L4TreeAdd k (mc1 * c2) acc2) acc1) acc) t

private def n6L4AddMul3 (wt : ℤ) (ps qs rs : List N6L4Tag) (t : N6L4MTree) : N6L4MTree :=
  ps.foldl (fun acc1 (p0, p1, p2, p3, p4, cp) =>
    let wcp := wt * cp
    qs.foldl (fun acc2 (q0, q1, q2, q3, q4, cq) =>
      let wcpq := wcp * cq
      let m0 := p0 + q0; let m1 := p1 + q1; let m2 := p2 + q2; let m3 := p3 + q3; let m4 := p4 + q4
      rs.foldl (fun acc3 (r0, r1, r2, r3, r4, cr) =>
        let k := n6L4CanonS4Conj (m0 + r0) (m1 + r1) (m2 + r2) (m3 + r3) (m4 + r4)
        n6L4TreeAdd k (wcpq * cr) acc3) acc2) acc1) t

private def n6L4AddKeyVals (kvs : List (ℕ × ℤ)) (t : N6L4MTree) : N6L4MTree :=
  kvs.foldl (fun acc (k, c) => n6L4TreeAdd k c acc) t

private def n6L4ZeroMat (d : ℕ) : List (List ℤ) :=
  List.replicate d (List.replicate d 0)

private def n6L4AddOuter (wt : ℤ) (u : List ℤ) (mat : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (fun ui row =>
    if ui == 0 then row else
      let wui := wt * ui
      List.zipWith (fun uj g => if uj == 0 then g else g + wui * uj) u row) u mat

private def n6L4DenseGram (d : ℕ) (sqs : List (ℤ × List ℤ)) : List (List ℤ) :=
  sqs.foldl (fun mat (wt, u) => n6L4AddOuter wt u mat) (n6L4ZeroMat d)

private def n6L4ScaleMat (s : ℤ) (mat : List (List ℤ)) : List (List ℤ) :=
  mat.map (fun row => row.map (fun x => s * x))

private def n6L4CheckU (seed : N6L4MTree) (vsList usList : List (List N6L4Tag)) (gMat : List (List ℤ)) : Bool :=
  (usList.zip gMat).all fun (u, row) =>
    let t0 := n6L4AddRawList (-1) u seed
    let t1 := (vsList.zip row).foldl (fun acc (vj, g) =>
      if g == 0 then acc else n6L4AddRawList g (vj.map n6L4ConjTag) acc) t0
    n6L4TreeIsZero t1

private def n6L4CheckEquiv (seed : N6L4MTree) (grp : List (Equiv.Perm (Fin 4) × ℤ))
    (vsList : List (List N6L4Tag)) : Bool :=
  vsList.all fun v =>
    grp.all fun (σ, χ) =>
      let t0 := n6L4AddRawList 1 (v.map (n6L4PermTag σ)) seed
      let t1 := n6L4AddRawList (-χ) v t0
      n6L4TreeIsZero t1

private def n6L4CheckCompress (seed : N6L4MTree) (grp : List (Equiv.Perm (Fin 4) × ℤ))
    (vsList vcsList : List (List N6L4Tag)) : Bool :=
  (vsList.zip vcsList).all fun (v, vc) =>
    let t0 := n6L4AddRawList (-(grp.length : ℤ)) v seed
    let t1 := grp.foldl (fun acc (σ, χ) =>
      n6L4AddRawList χ (vc.map (n6L4PermTag σ)) acc) t0
    n6L4TreeIsZero t1

/-! #### Evaluators and Soundness Lemmas -/

private lemma n6L4_ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private noncomputable def n6L4EvalTag (z : ℂ) (t : ℕ) : ℂ :=
  z ^ (t / 8) * starRingEnd ℂ z ^ (t % 8)

private lemma n6L4EvalTag_add (z : ℂ) (t1 t2 : ℕ) (h : t1 % 8 + t2 % 8 < 8) :
    n6L4EvalTag z (t1 + t2) = n6L4EvalTag z t1 * n6L4EvalTag z t2 := by
  unfold n6L4EvalTag
  have hd : (t1 + t2) / 8 = t1 / 8 + t2 / 8 := by omega
  have hm : (t1 + t2) % 8 = t1 % 8 + t2 % 8 := by omega
  rw [hd, hm, pow_add, pow_add]
  ring

private lemma n6L4EvalTag_swap (z : ℂ) (t : ℕ) (ht : t < 64) :
    starRingEnd ℂ (n6L4EvalTag z t) = n6L4EvalTag z (n6L4SwapTag t) := by
  unfold n6L4EvalTag n6L4SwapTag
  have hd : ((t % 8) * 8 + t / 8) / 8 = t % 8 := by omega
  have hm : ((t % 8) * 8 + t / 8) % 8 = t / 8 := by omega
  rw [hd, hm, map_mul, map_pow, map_pow, starRingEnd_self_apply]
  ring

private noncomputable def n6L4Eval5 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ) : ℂ :=
  n6L4EvalTag a t0 * n6L4EvalTag b t1 * n6L4EvalTag c t2 * n6L4EvalTag d t3 * n6L4EvalTag e t4

private noncomputable def n6L4EvalList (a b c d e : ℂ) (ts : List N6L4Tag) : ℂ :=
  (ts.map fun x => (x.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).sum

private lemma n6L4Eval5_add (a b c d e : ℂ) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ)
    (h0 : a0 % 8 + b0 % 8 < 8) (h1 : a1 % 8 + b1 % 8 < 8) (h2 : a2 % 8 + b2 % 8 < 8)
    (h3 : a3 % 8 + b3 % 8 < 8) (h4 : a4 % 8 + b4 % 8 < 8) :
    n6L4Eval5 a b c d e (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) =
      n6L4Eval5 a b c d e a0 a1 a2 a3 a4 * n6L4Eval5 a b c d e b0 b1 b2 b3 b4 := by
  unfold n6L4Eval5
  rw [n6L4EvalTag_add a a0 b0 h0, n6L4EvalTag_add b a1 b1 h1, n6L4EvalTag_add c a2 b2 h2,
      n6L4EvalTag_add d a3 b3 h3, n6L4EvalTag_add e a4 b4 h4]
  ring

private lemma n6L4Eval5_conj (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ)
    (h0 : t0 < 64) (h1 : t1 < 64) (h2 : t2 < 64) (h3 : t3 < 64) (h4 : t4 < 64) :
    starRingEnd ℂ (n6L4Eval5 a b c d e t0 t1 t2 t3 t4) =
      n6L4Eval5 a b c d e (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2)
        (n6L4SwapTag t3) (n6L4SwapTag t4) := by
  unfold n6L4Eval5
  simp only [map_mul, n6L4EvalTag_swap a t0 h0, n6L4EvalTag_swap b t1 h1,
    n6L4EvalTag_swap c t2 h2, n6L4EvalTag_swap d t3 h3, n6L4EvalTag_swap e t4 h4]

private lemma n6L4EvalList_conj (a b c d e : ℂ) (ts : List N6L4Tag)
    (hv : n6L4ValidTags 7 7 ts = true) :
    n6L4EvalList a b c d e (ts.map n6L4ConjTag) = starRingEnd ℂ (n6L4EvalList a b c d e ts) := by
  induction ts with
  | nil => simp [n6L4EvalList]
  | cons x xs ih =>
    rcases x with ⟨t0, t1, t2, t3, t4, coeff⟩
    simp only [n6L4ValidTags, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩, hxs⟩
    have hlt0 : t0 < 64 := by omega
    have hlt1 : t1 < 64 := by omega
    have hlt2 : t2 < 64 := by omega
    have hlt3 : t3 < 64 := by omega
    have hlt4 : t4 < 64 := by omega
    simp only [n6L4EvalList, List.map_cons, List.sum_cons, n6L4ConjTag, map_add, map_mul, map_intCast]
    rw [n6L4Eval5_conj a b c d e t0 t1 t2 t3 t4 hlt0 hlt1 hlt2 hlt3 hlt4]
    congr 1
    exact ih (by simpa [n6L4ValidTags] using hxs)

private lemma n6L4Eval5_perm (a b c d e : ℂ) (σ : Equiv.Perm (Fin 4)) (t0 t1 t2 t3 t4 : ℕ) :
    let g : Fin 4 → ℂ := ![b, c, d, e]
    let v : Fin 4 → ℕ := ![t1, t2, t3, t4]
    n6L4Eval5 a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) t0 t1 t2 t3 t4 =
      n6L4Eval5 a b c d e t0 (v (σ.symm 0)) (v (σ.symm 1)) (v (σ.symm 2)) (v (σ.symm 3)) := by
  intro g v
  have hprod1 : n6L4EvalTag (g (σ 0)) t1 * n6L4EvalTag (g (σ 1)) t2 *
      n6L4EvalTag (g (σ 2)) t3 * n6L4EvalTag (g (σ 3)) t4 =
      ∏ k : Fin 4, n6L4EvalTag (g (σ k)) (v k) := by
    simp [Fin.prod_univ_four, v]
  have hprod2 : n6L4EvalTag b (v (σ.symm 0)) * n6L4EvalTag c (v (σ.symm 1)) *
      n6L4EvalTag d (v (σ.symm 2)) * n6L4EvalTag e (v (σ.symm 3)) =
      ∏ j : Fin 4, n6L4EvalTag (g j) (v (σ.symm j)) := by
    simp [Fin.prod_univ_four, g]
  have heq : ∏ k : Fin 4, n6L4EvalTag (g (σ k)) (v k) =
      ∏ j : Fin 4, n6L4EvalTag (g j) (v (σ.symm j)) := by
    rw [← Equiv.prod_comp σ (fun j => n6L4EvalTag (g j) (v (σ.symm j)))]
    apply Finset.prod_congr rfl; intro k _; simp
  unfold n6L4Eval5
  calc n6L4EvalTag a t0 * n6L4EvalTag (g (σ 0)) t1 * n6L4EvalTag (g (σ 1)) t2 *
        n6L4EvalTag (g (σ 2)) t3 * n6L4EvalTag (g (σ 3)) t4
      = n6L4EvalTag a t0 * (n6L4EvalTag (g (σ 0)) t1 * n6L4EvalTag (g (σ 1)) t2 *
        n6L4EvalTag (g (σ 2)) t3 * n6L4EvalTag (g (σ 3)) t4) := by ring
    _ = n6L4EvalTag a t0 * (∏ j : Fin 4, n6L4EvalTag (g j) (v (σ.symm j))) := by rw [hprod1, heq]
    _ = n6L4EvalTag a t0 * (n6L4EvalTag b (v (σ.symm 0)) * n6L4EvalTag c (v (σ.symm 1)) *
        n6L4EvalTag d (v (σ.symm 2)) * n6L4EvalTag e (v (σ.symm 3))) := by rw [hprod2]
    _ = _ := by ring

private lemma n6L4EvalList_perm (a b c d e : ℂ) (σ : Equiv.Perm (Fin 4)) (ts : List N6L4Tag) :
    let g : Fin 4 → ℂ := ![b, c, d, e]
    n6L4EvalList a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) ts =
      n6L4EvalList a b c d e (ts.map (n6L4PermTag σ)) := by
  intro g
  induction ts with
  | nil => simp [n6L4EvalList]
  | cons x xs ih =>
    rcases x with ⟨t0, t1, t2, t3, t4, coeff⟩
    simp only [n6L4EvalList, List.map_cons, List.sum_cons, n6L4PermTag, n6L4Vec4_eq_vecCons]
    have hhead : (coeff : ℂ) * n6L4Eval5 a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) t0 t1 t2 t3 t4 =
        (coeff : ℂ) * n6L4Eval5 a b c d e t0 ((![t1, t2, t3, t4] : Fin 4 → ℕ) (σ.symm 0))
          ((![t1, t2, t3, t4] : Fin 4 → ℕ) (σ.symm 1)) ((![t1, t2, t3, t4] : Fin 4 → ℕ) (σ.symm 2))
          ((![t1, t2, t3, t4] : Fin 4 → ℕ) (σ.symm 3)) :=
      congrArg ((coeff : ℂ) * ·) (n6L4Eval5_perm a b c d e σ t0 t1 t2 t3 t4)
    exact congrArg₂ (· + ·) hhead ih

/-! #### `S_4 × conj` and `S_5 × conj` Averaging Operators -/

private noncomputable def n6L4AvgS4 (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) : ℂ :=
  (1 / 24 : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
    let g : Fin 4 → ℂ := ![b, c, d, e]
    f a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))

private noncomputable def n6L4AvgS4Conj (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (n6L4AvgS4 f a b c d e + starRingEnd ℂ (n6L4AvgS4 f a b c d e))

private lemma n6L4AvgS4_add (f1 f2 : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) :
    n6L4AvgS4 (fun a b c d e => f1 a b c d e + f2 a b c d e) a b c d e =
      n6L4AvgS4 f1 a b c d e + n6L4AvgS4 f2 a b c d e := by
  unfold n6L4AvgS4; rw [Finset.sum_add_distrib]; ring

private lemma n6L4AvgS4_mul_const (k : ℂ) (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) :
    n6L4AvgS4 (fun a b c d e => k * f a b c d e) a b c d e = k * n6L4AvgS4 f a b c d e := by
  unfold n6L4AvgS4; rw [← Finset.mul_sum]; ring

private lemma n6L4AvgS4_perm (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (τ : Equiv.Perm (Fin 4)) (a b c d e : ℂ) :
    n6L4AvgS4 (fun a b c d e =>
      let g : Fin 4 → ℂ := ![b, c, d, e]
      f a (g (τ 0)) (g (τ 1)) (g (τ 2)) (g (τ 3))) a b c d e = n6L4AvgS4 f a b c d e := by
  unfold n6L4AvgS4
  congr 1
  have hcomp : ∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4),
      (![ (![b, c, d, e] : Fin 4 → ℂ) (σ 0),
          (![b, c, d, e] : Fin 4 → ℂ) (σ 1),
          (![b, c, d, e] : Fin 4 → ℂ) (σ 2),
          (![b, c, d, e] : Fin 4 → ℂ) (σ 3)] : Fin 4 → ℂ) i =
      (![b, c, d, e] : Fin 4 → ℂ) (σ i) := by
    intro σ i; fin_cases i <;> rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin 4) =>
    f a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)))

private lemma n6L4AvgS4_of_inv (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ)
    (hinv : ∀ σ : Equiv.Perm (Fin 4),
      let g : Fin 4 → ℂ := ![b, c, d, e]
      f a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) = f a b c d e) :
    n6L4AvgS4 f a b c d e = f a b c d e := by
  unfold n6L4AvgS4
  have hsum : (∑ σ : Equiv.Perm (Fin 4),
      let g : Fin 4 → ℂ := ![b, c, d, e]
      f a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))) =
      ∑ _σ : Equiv.Perm (Fin 4), f a b c d e :=
    Finset.sum_congr rfl (fun σ _ => hinv σ)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma n6L4AvgS4Conj_add (f1 f2 : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e => f1 a b c d e + f2 a b c d e) a b c d e =
      n6L4AvgS4Conj f1 a b c d e + n6L4AvgS4Conj f2 a b c d e := by
  unfold n6L4AvgS4Conj; rw [n6L4AvgS4_add, map_add]; ring

private lemma n6L4AvgS4Conj_mul_int (k : ℤ) (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e => (k : ℂ) * f a b c d e) a b c d e =
      (k : ℂ) * n6L4AvgS4Conj f a b c d e := by
  unfold n6L4AvgS4Conj; rw [n6L4AvgS4_mul_const, map_mul, map_intCast]; ring

private lemma n6L4AvgS4Conj_of_real (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℝ) (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e => (f a b c d e : ℂ)) a b c d e =
      n6L4AvgS4 (fun a b c d e => (f a b c d e : ℂ)) a b c d e := by
  unfold n6L4AvgS4Conj
  have hreal : starRingEnd ℂ (n6L4AvgS4 (fun a b c d e => (f a b c d e : ℂ)) a b c d e) =
      n6L4AvgS4 (fun a b c d e => (f a b c d e : ℂ)) a b c d e := by
    unfold n6L4AvgS4
    rw [map_mul, map_div₀, map_one, map_ofNat, map_sum]
    simp [Complex.conj_ofReal]
  rw [hreal]; ring

private lemma n6L4AvgS4Conj_conj (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e => starRingEnd ℂ (f a b c d e)) a b c d e =
      n6L4AvgS4Conj f a b c d e := by
  unfold n6L4AvgS4Conj
  have hc : n6L4AvgS4 (fun a b c d e => starRingEnd ℂ (f a b c d e)) a b c d e =
      starRingEnd ℂ (n6L4AvgS4 f a b c d e) := by
    unfold n6L4AvgS4
    rw [map_mul, map_div₀, map_one, map_ofNat, map_sum]
  rw [hc, starRingEnd_self_apply]
  ring

private lemma n6L4AvgS4_swap_gen (a b c d e : ℂ) (τ : Equiv.Perm (Fin 4)) (t0 t1 t2 t3 t4 : ℕ) :
    let v : Fin 4 → ℕ := ![t1, t2, t3, t4]
    n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 (v (τ.symm 0)) (v (τ.symm 1)) (v (τ.symm 2)) (v (τ.symm 3))) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  intro v
  have h := n6L4AvgS4_perm (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) τ a b c d e
  rw [← h]
  congr 1; funext a' b' c' d' e'
  exact (n6L4Eval5_perm a' b' c' d' e' τ t0 t1 t2 t3 t4).symm

private lemma n6L4AvgS4_swap12 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ) :
    n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t2 t1 t3 t4) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  simpa [Equiv.swap_apply_def] using n6L4AvgS4_swap_gen a b c d e (Equiv.swap (0 : Fin 4) 1) t0 t1 t2 t3 t4

private lemma n6L4AvgS4_swap34 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ) :
    n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t4 t3) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  simpa [Equiv.swap_apply_def] using n6L4AvgS4_swap_gen a b c d e (Equiv.swap (2 : Fin 4) 3) t0 t1 t2 t3 t4

private lemma n6L4AvgS4_swap13 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ) :
    n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t3 t2 t1 t4) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  simpa [Equiv.swap_apply_def] using n6L4AvgS4_swap_gen a b c d e (Equiv.swap (0 : Fin 4) 2) t0 t1 t2 t3 t4

private lemma n6L4AvgS4_swap24 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ) :
    n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t4 t3 t2) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  simpa [Equiv.swap_apply_def] using n6L4AvgS4_swap_gen a b c d e (Equiv.swap (1 : Fin 4) 3) t0 t1 t2 t3 t4

private lemma n6L4AvgS4_swap23 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ) :
    n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t3 t2 t4) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  simpa [Equiv.swap_apply_def] using n6L4AvgS4_swap_gen a b c d e (Equiv.swap (1 : Fin 4) 2) t0 t1 t2 t3 t4

private noncomputable def n6L4EvalKeyRaw (a b c d e : ℂ) (k : ℕ) : ℂ :=
  n6L4Eval5 a b c d e (k / 16777216) ((k / 262144) % 64) ((k / 4096) % 64) ((k / 64) % 64) (k % 64)

private lemma n6L4EvalKeyRaw_rawKey (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ)
    (h1 : t1 < 64) (h2 : t2 < 64) (h3 : t3 < 64) (h4 : t4 < 64) :
    n6L4EvalKeyRaw a b c d e (n6L4RawKey t0 t1 t2 t3 t4) = n6L4Eval5 a b c d e t0 t1 t2 t3 t4 := by
  unfold n6L4EvalKeyRaw n6L4RawKey
  have e0 : ((((t0 * 64 + t1) * 64 + t2) * 64 + t3) * 64 + t4) / 16777216 = t0 := by omega
  have e1 : (((((t0 * 64 + t1) * 64 + t2) * 64 + t3) * 64 + t4) / 262144) % 64 = t1 := by omega
  have e2 : (((((t0 * 64 + t1) * 64 + t2) * 64 + t3) * 64 + t4) / 4096) % 64 = t2 := by omega
  have e3 : (((((t0 * 64 + t1) * 64 + t2) * 64 + t3) * 64 + t4) / 64) % 64 = t3 := by omega
  have e4 : ((((t0 * 64 + t1) * 64 + t2) * 64 + t3) * 64 + t4) % 64 = t4 := by omega
  rw [e0, e1, e2, e3, e4]

private noncomputable def n6L4EvalKeyS4 (a b c d e : ℂ) (k : ℕ) : ℂ :=
  n6L4AvgS4Conj (fun a b c d e => n6L4EvalKeyRaw a b c d e k) a b c d e

private lemma n6L4AvgS4_canonS4 (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ)
    (h1 : t1 < 64) (h2 : t2 < 64) (h3 : t3 < 64) (h4 : t4 < 64) :
    n6L4AvgS4 (fun a b c d e => n6L4EvalKeyRaw a b c d e (n6L4CanonS4 t0 t1 t2 t3 t4)) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  unfold n6L4CanonS4
  set p1 := if t1 ≤ t2 then (t1, t2) else (t2, t1)
  have hp1_lt : p1.1 < 64 ∧ p1.2 < 64 := by dsimp [p1]; split_ifs <;> omega
  have hp1_eq : n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p1.1 p1.2 t3 t4) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
    dsimp [p1]; split_ifs; rfl; exact n6L4AvgS4_swap12 a b c d e t0 t1 t2 t3 t4
  set p2 := if t3 ≤ t4 then (t3, t4) else (t4, t3)
  have hp2_lt : p2.1 < 64 ∧ p2.2 < 64 := by dsimp [p2]; split_ifs <;> omega
  have hp2_eq : n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p1.1 p1.2 p2.1 p2.2) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p1.1 p1.2 t3 t4) a b c d e := by
    dsimp [p2]; split_ifs; rfl; exact n6L4AvgS4_swap34 a b c d e t0 p1.1 p1.2 t3 t4
  set p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
  have hp3_lt : p3.1 < 64 ∧ p3.2 < 64 := by dsimp [p3]; split_ifs <;> omega
  have hp3_eq : n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p3.1 p1.2 p3.2 p2.2) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p1.1 p1.2 p2.1 p2.2) a b c d e := by
    dsimp [p3]; split_ifs; rfl; exact n6L4AvgS4_swap13 a b c d e t0 p1.1 p1.2 p2.1 p2.2
  set p4 := if p1.2 ≤ p2.2 then (p1.2, p2.2) else (p2.2, p1.2)
  have hp4_lt : p4.1 < 64 ∧ p4.2 < 64 := by dsimp [p4]; split_ifs <;> omega
  have hp4_eq : n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p3.1 p4.1 p3.2 p4.2) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p3.1 p1.2 p3.2 p2.2) a b c d e := by
    dsimp [p4]; split_ifs; rfl; exact n6L4AvgS4_swap24 a b c d e t0 p3.1 p1.2 p3.2 p2.2
  set p5 := if p4.1 ≤ p3.2 then (p4.1, p3.2) else (p3.2, p4.1)
  have hp5_lt : p5.1 < 64 ∧ p5.2 < 64 := by dsimp [p5]; split_ifs <;> omega
  have hp5_eq : n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p3.1 p5.1 p5.2 p4.2) a b c d e =
      n6L4AvgS4 (fun a b c d e => n6L4Eval5 a b c d e t0 p3.1 p4.1 p3.2 p4.2) a b c d e := by
    dsimp [p5]; split_ifs; rfl; exact n6L4AvgS4_swap23 a b c d e t0 p3.1 p4.1 p3.2 p4.2
  have hraw : (fun a' b' c' d' e' : ℂ =>
      n6L4EvalKeyRaw a' b' c' d' e' (n6L4RawKey t0 p3.1 p5.1 p5.2 p4.2)) =
      (fun a' b' c' d' e' : ℂ => n6L4Eval5 a' b' c' d' e' t0 p3.1 p5.1 p5.2 p4.2) := by
    funext a' b' c' d' e'
    exact n6L4EvalKeyRaw_rawKey a' b' c' d' e' t0 p3.1 p5.1 p5.2 p4.2
      hp3_lt.1 hp5_lt.1 hp5_lt.2 hp4_lt.2
  rw [hraw, hp5_eq, hp4_eq, hp3_eq, hp2_eq, hp1_eq]

private lemma n6L4AvgS4Conj_canonS4Conj (a b c d e : ℂ) (t0 t1 t2 t3 t4 : ℕ)
    (h0 : t0 < 64) (h1 : t1 < 64) (h2 : t2 < 64) (h3 : t3 < 64) (h4 : t4 < 64) :
    n6L4EvalKeyS4 a b c d e (n6L4CanonS4Conj t0 t1 t2 t3 t4) =
      n6L4AvgS4Conj (fun a b c d e => n6L4Eval5 a b c d e t0 t1 t2 t3 t4) a b c d e := by
  unfold n6L4EvalKeyS4 n6L4CanonS4Conj
  dsimp only
  split_ifs
  · unfold n6L4AvgS4Conj
    rw [n6L4AvgS4_canonS4 a b c d e t0 t1 t2 t3 t4 h1 h2 h3 h4]
  · have hs1 : n6L4SwapTag t1 < 64 := by unfold n6L4SwapTag; omega
    have hs2 : n6L4SwapTag t2 < 64 := by unfold n6L4SwapTag; omega
    have hs3 : n6L4SwapTag t3 < 64 := by unfold n6L4SwapTag; omega
    have hs4 : n6L4SwapTag t4 < 64 := by unfold n6L4SwapTag; omega
    have hstep : n6L4AvgS4Conj (fun a b c d e =>
        n6L4EvalKeyRaw a b c d e (n6L4CanonS4 (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2)
          (n6L4SwapTag t3) (n6L4SwapTag t4))) a b c d e =
        n6L4AvgS4Conj (fun a b c d e =>
          n6L4Eval5 a b c d e (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2)
            (n6L4SwapTag t3) (n6L4SwapTag t4)) a b c d e := by
      unfold n6L4AvgS4Conj
      rw [n6L4AvgS4_canonS4 a b c d e _ _ _ _ _ hs1 hs2 hs3 hs4]
    rw [hstep]
    have hconj : (fun a b c d e =>
        n6L4Eval5 a b c d e (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2)
          (n6L4SwapTag t3) (n6L4SwapTag t4)) =
        (fun a b c d e => starRingEnd ℂ (n6L4Eval5 a b c d e t0 t1 t2 t3 t4)) := by
      ext a' b' c' d' e'
      exact (n6L4Eval5_conj a' b' c' d' e' t0 t1 t2 t3 t4 h0 h1 h2 h3 h4).symm
    rw [hconj, n6L4AvgS4Conj_conj]

/-! #### Generic `N6L4MTree` Evaluator Soundness -/

private noncomputable def n6L4EvalTree (ev : ℕ → ℂ) : N6L4MTree → ℂ
  | .leaf => 0
  | .node k c l r => (c : ℂ) * ev k + n6L4EvalTree ev l + n6L4EvalTree ev r

private lemma n6L4EvalTree_add (ev : ℕ → ℂ) (k : ℕ) (val : ℤ) (t : N6L4MTree) :
    n6L4EvalTree ev (n6L4TreeAdd k val t) = n6L4EvalTree ev t + (val : ℂ) * ev k := by
  induction t with
  | leaf => simp [n6L4TreeAdd, n6L4EvalTree]
  | node nk c l r ihl ihr =>
    unfold n6L4TreeAdd
    split_ifs with h1 h2
    · simp only [n6L4EvalTree, ihl]; ring
    · simp only [n6L4EvalTree, ihr]; ring
    · have heq : k = nk := by omega
      subst heq
      simp only [n6L4EvalTree, Int.cast_add]; ring

private lemma n6L4EvalTree_merge (ev : ℕ → ℂ) :
    ∀ t1 t2 : N6L4MTree, n6L4TreeSameKeys t1 t2 = true →
      n6L4EvalTree ev (n6L4TreeMerge t1 t2) = n6L4EvalTree ev t1 + n6L4EvalTree ev t2
  | .leaf, .leaf, _ => by simp [n6L4TreeMerge, n6L4EvalTree]
  | .node k1 c1 l1 r1, .node k2 c2 l2 r2, h => by
    simp only [n6L4TreeSameKeys, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hk, hl⟩, hr⟩
    subst hk
    simp only [n6L4TreeMerge, n6L4EvalTree, Int.cast_add, n6L4EvalTree_merge ev l1 l2 hl,
      n6L4EvalTree_merge ev r1 r2 hr]
    ring
  | .leaf, .node _ _ _ _, h => by simp [n6L4TreeSameKeys] at h
  | .node _ _ _ _, .leaf, h => by simp [n6L4TreeSameKeys] at h

private lemma n6L4EvalTree_eq_zero_of_isZero (ev : ℕ → ℂ) (t : N6L4MTree)
    (h : n6L4TreeIsZero t = true) : n6L4EvalTree ev t = 0 := by
  induction t with
  | leaf => rfl
  | node _ c l r ihl ihr =>
    simp only [n6L4TreeIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hc, hl⟩, hr⟩
    simp [n6L4EvalTree, hc, ihl hl, ihr hr]

private lemma n6L4EvalTree_foldl_add {α : Type*} (ev : ℕ → ℂ)
    (step : N6L4MTree → α → N6L4MTree) (val : α → ℂ) (xs : List α)
    (hstep : ∀ t x, x ∈ xs → n6L4EvalTree ev (step t x) = n6L4EvalTree ev t + val x) :
    ∀ t, n6L4EvalTree ev (xs.foldl step t) = n6L4EvalTree ev t + (xs.map val).sum := by
  induction xs with
  | nil => intro t; simp
  | cons x xs ih =>
    intro t
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun t' y hy => hstep t' y (List.mem_cons_of_mem x hy)),
        hstep t x List.mem_cons_self]
    ring

private lemma n6L4EvalTree_addKeyVals (ev : ℕ → ℂ) (kvs : List (ℕ × ℤ)) (t : N6L4MTree) :
    n6L4EvalTree ev (n6L4AddKeyVals kvs t) =
      n6L4EvalTree ev t + (kvs.map fun (k, c) => (c : ℂ) * ev k).sum := by
  unfold n6L4AddKeyVals
  exact n6L4EvalTree_foldl_add ev (fun acc p => n6L4TreeAdd p.1 p.2 acc)
    (fun p => (p.2 : ℂ) * ev p.1) kvs (fun t' p _ => n6L4EvalTree_add ev p.1 p.2 t') t

private lemma n6L4EvalTree_addRawList (a b c d e : ℂ) (sc : ℤ) (ts : List N6L4Tag) (t : N6L4MTree)
    (hv : n6L4ValidTags 7 7 ts = true) :
    n6L4EvalTree (n6L4EvalKeyRaw a b c d e) (n6L4AddRawList sc ts t) =
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e) t + (sc : ℂ) * n6L4EvalList a b c d e ts := by
  unfold n6L4AddRawList n6L4EvalList
  have hstep : ∀ t' x, x ∈ ts →
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e)
        (n6L4TreeAdd (n6L4RawKey x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) (sc * x.2.2.2.2.2) t') =
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e) t' +
        (sc : ℂ) * ((x.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) := by
    intro t' x hx
    simp only [n6L4ValidTags, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hx' := hv x hx
    rcases x with ⟨t0, t1, t2, t3, t4, coeff⟩
    dsimp only at hx'
    rcases hx' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩
    rw [n6L4EvalTree_add, n6L4EvalKeyRaw_rawKey a b c d e t0 t1 t2 t3 t4
        (by omega) (by omega) (by omega) (by omega)]
    push_cast; ring
  rw [n6L4EvalTree_foldl_add (n6L4EvalKeyRaw a b c d e) _ _ ts hstep t]
  congr 1
  clear hstep hv
  induction ts with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma n6L4List_mul_sum (c : ℂ) (xs : List ℂ) : c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma n6L4List_sum_mul (xs : List ℂ) (c : ℂ) : xs.sum * c = (xs.map (· * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma n6L4List_map_mul_sum {α : Type*} (k : ℂ) (f : α → ℂ) (xs : List α) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  rw [n6L4List_mul_sum, List.map_map]; rfl

private lemma n6L4AvgS4Conj_list_sum {α : Type*} (xs : List α)
    (f : α → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e => (xs.map fun x => f x a b c d e).sum) a b c d e =
      (xs.map fun x => n6L4AvgS4Conj (f x) a b c d e).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    unfold n6L4AvgS4Conj n6L4AvgS4; simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [n6L4AvgS4Conj_add, ih]

private lemma n6L4EvalTree_addMulPair (a b c d e : ℂ) (mult : ℤ)
    (vs us : List N6L4Tag) (t : N6L4MTree)
    (hvs : n6L4ValidTags 4 2 vs = true) (hus : n6L4ValidTags 2 4 us = true) :
    n6L4EvalTree (n6L4EvalKeyS4 a b c d e)
      (vs.foldl (fun acc1 (a0, a1, a2, a3, a4, c1) =>
        let mc1 := mult * c1
        us.foldl (fun acc2 (b0, b1, b2, b3, b4, c2) =>
          let k := n6L4CanonS4Conj (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4)
          n6L4TreeAdd k (mc1 * c2) acc2) acc1) t) =
      n6L4EvalTree (n6L4EvalKeyS4 a b c d e) t +
        (mult : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
          n6L4EvalList a b c d e vs * n6L4EvalList a b c d e us) a b c d e := by
  simp only [n6L4ValidTags, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvs hus
  rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS4 a b c d e) _ (fun p1 =>
      (mult : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
        ((p1.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1) *
          n6L4EvalList a b c d e us) a b c d e) vs]
  · apply congrArg (_ + ·)
    rw [n6L4List_map_mul_sum, ← n6L4AvgS4Conj_list_sum]
    apply congrArg ((mult : ℂ) * ·)
    apply congrArg (fun F => n6L4AvgS4Conj F a b c d e); funext a' b' c' d' e'
    unfold n6L4EvalList
    rw [n6L4List_sum_mul, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro x _; rcases x with ⟨x0, x1, x2, x3, x4, cx⟩; rfl
  · intro t1 p1 hp1
    have hp1v := hvs p1 hp1
    rcases p1 with ⟨a0, a1, a2, a3, a4, c1⟩
    dsimp only at hp1v
    rcases hp1v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha0'⟩, ha1⟩, ha1'⟩, ha2⟩, ha2'⟩, ha3⟩, ha3'⟩, ha4⟩, ha4'⟩
    dsimp only
    rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS4 a b c d e) _ (fun p2 =>
        (mult : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
          ((c1 : ℂ) * n6L4Eval5 a b c d e a0 a1 a2 a3 a4) *
          ((p2.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1))
          a b c d e) us]
    · apply congrArg (_ + ·)
      rw [n6L4List_map_mul_sum, ← n6L4AvgS4Conj_list_sum]
      apply congrArg ((mult : ℂ) * ·)
      apply congrArg (fun F => n6L4AvgS4Conj F a b c d e); funext a' b' c' d' e'
      unfold n6L4EvalList
      rw [n6L4List_mul_sum, List.map_map]
      apply congrArg List.sum; apply List.map_congr_left; intro x _; rcases x with ⟨x0, x1, x2, x3, x4, cx⟩; rfl
    · intro t2 p2 hp2
      have hp2v := hus p2 hp2
      rcases p2 with ⟨b0, b1, b2, b3, b4, c2⟩
      dsimp only at hp2v
      rcases hp2v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb0'⟩, hb1⟩, hb1'⟩, hb2⟩, hb2'⟩, hb3⟩, hb3'⟩, hb4⟩, hb4'⟩
      dsimp only
      rw [n6L4EvalTree_add, n6L4AvgS4Conj_canonS4Conj a b c d e (a0 + b0) (a1 + b1) (a2 + b2)
          (a3 + b3) (a4 + b4) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hmul : (fun a' b' c' d' e' =>
          ((c1 : ℂ) * n6L4Eval5 a' b' c' d' e' a0 a1 a2 a3 a4) *
          ((c2 : ℂ) * n6L4Eval5 a' b' c' d' e' b0 b1 b2 b3 b4)) =
          (fun a' b' c' d' e' =>
            ((c1 * c2 : ℤ) : ℂ) * n6L4Eval5 a' b' c' d' e' (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4)) := by
        funext a' b' c' d' e'
        rw [n6L4Eval5_add a' b' c' d' e' a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
            (by omega) (by omega) (by omega) (by omega) (by omega)]
        push_cast; ring
      rw [hmul, n6L4AvgS4Conj_mul_int]
      push_cast; ring

private lemma n6L4EvalTree_addMulRows (a b c d e : ℂ) (mult : ℤ)
    (vsList usList : List (List N6L4Tag)) (t : N6L4MTree)
    (hvs : vsList.all (n6L4ValidTags 4 2) = true)
    (hus : usList.all (n6L4ValidTags 2 4) = true) :
    n6L4EvalTree (n6L4EvalKeyS4 a b c d e) (n6L4AddMulRows mult vsList usList t) =
      n6L4EvalTree (n6L4EvalKeyS4 a b c d e) t +
        (mult : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
          ((vsList.zip usList).map fun (vs, us) =>
            n6L4EvalList a b c d e vs * n6L4EvalList a b c d e us).sum) a b c d e := by
  unfold n6L4AddMulRows
  rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS4 a b c d e) _ (fun p =>
      (mult : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
        n6L4EvalList a b c d e p.1 * n6L4EvalList a b c d e p.2) a b c d e) (vsList.zip usList)]
  · congr 1
    rw [n6L4List_map_mul_sum, ← n6L4AvgS4Conj_list_sum]
  · intro t' p hp
    have hv1 : n6L4ValidTags 4 2 p.1 = true :=
      (List.all_eq_true.mp hvs) p.1 (List.of_mem_zip hp).1
    have hu1 : n6L4ValidTags 2 4 p.2 = true :=
      (List.all_eq_true.mp hus) p.2 (List.of_mem_zip hp).2
    exact n6L4EvalTree_addMulPair a b c d e mult p.1 p.2 t' hv1 hu1

private lemma n6L4EvalTree_addMul3 (a b c d e : ℂ) (wt : ℤ)
    (ps qs rs : List N6L4Tag) (t : N6L4MTree)
    (hps : n6L4ValidTags 2 2 ps = true)
    (hqs : n6L4ValidTags 4 0 qs = true)
    (hrs : n6L4ValidTags 0 4 rs = true) :
    n6L4EvalTree (n6L4EvalKeyS4 a b c d e) (n6L4AddMul3 wt ps qs rs t) =
      n6L4EvalTree (n6L4EvalKeyS4 a b c d e) t +
        (wt : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
          n6L4EvalList a b c d e ps * n6L4EvalList a b c d e qs * n6L4EvalList a b c d e rs) a b c d e := by
  simp only [n6L4ValidTags, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hps hqs hrs
  unfold n6L4AddMul3
  rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS4 a b c d e) _ (fun p =>
      (wt : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
        ((p.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1) *
          n6L4EvalList a b c d e qs * n6L4EvalList a b c d e rs) a b c d e) ps]
  · apply congrArg (_ + ·)
    rw [n6L4List_map_mul_sum, ← n6L4AvgS4Conj_list_sum]
    apply congrArg ((wt : ℂ) * ·)
    apply congrArg (fun F => n6L4AvgS4Conj F a b c d e); funext a' b' c' d' e'
    unfold n6L4EvalList
    rw [n6L4List_sum_mul, n6L4List_sum_mul, List.map_map, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro x _; rcases x with ⟨x0, x1, x2, x3, x4, cx⟩; rfl
  · intro t1 p hp
    have hpv := hps p hp
    rcases p with ⟨p0, p1, p2, p3, p4, cp⟩
    dsimp only at hpv
    rcases hpv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp0'⟩, hp1'⟩, hp1''⟩, hp2'⟩, hp2''⟩, hp3'⟩, hp3''⟩, hp4'⟩, hp4''⟩
    dsimp only
    rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS4 a b c d e) _ (fun q =>
        (wt : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
          ((cp : ℂ) * n6L4Eval5 a b c d e p0 p1 p2 p3 p4) *
          ((q.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) *
          n6L4EvalList a b c d e rs) a b c d e) qs]
    · apply congrArg (_ + ·)
      rw [n6L4List_map_mul_sum, ← n6L4AvgS4Conj_list_sum]
      apply congrArg ((wt : ℂ) * ·)
      apply congrArg (fun F => n6L4AvgS4Conj F a b c d e); funext a' b' c' d' e'
      have hq_eq : (cp : ℂ) * n6L4Eval5 a' b' c' d' e' p0 p1 p2 p3 p4 * n6L4EvalList a' b' c' d' e' qs =
          (qs.map fun x => (cp : ℂ) * n6L4Eval5 a' b' c' d' e' p0 p1 p2 p3 p4 *
            ((x.2.2.2.2.2 : ℂ) * n6L4Eval5 a' b' c' d' e' x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)).sum := by
        unfold n6L4EvalList; rw [n6L4List_mul_sum, List.map_map]
        apply congrArg List.sum; apply List.map_congr_left; intro x _; rcases x with ⟨x0, x1, x2, x3, x4, cx⟩; rfl
      rw [hq_eq, n6L4List_sum_mul, List.map_map]
      rfl
    · intro t2 q hq
      have hqv := hqs q hq
      rcases q with ⟨q0, q1, q2, q3, q4, cq⟩
      dsimp only at hqv
      rcases hqv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq0'⟩, hq1'⟩, hq1''⟩, hq2'⟩, hq2''⟩, hq3'⟩, hq3''⟩, hq4'⟩, hq4''⟩
      dsimp only
      rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS4 a b c d e) _ (fun r =>
          (wt : ℂ) * n6L4AvgS4Conj (fun a b c d e =>
            ((cp : ℂ) * n6L4Eval5 a b c d e p0 p1 p2 p3 p4) *
            ((cq : ℂ) * n6L4Eval5 a b c d e q0 q1 q2 q3 q4) *
            ((r.2.2.2.2.2 : ℂ) * n6L4Eval5 a b c d e r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1)) a b c d e) rs]
      · apply congrArg (_ + ·)
        rw [n6L4List_map_mul_sum, ← n6L4AvgS4Conj_list_sum]
        apply congrArg ((wt : ℂ) * ·)
        apply congrArg (fun F => n6L4AvgS4Conj F a b c d e); funext a' b' c' d' e'
        unfold n6L4EvalList
        rw [n6L4List_mul_sum, List.map_map]
        apply congrArg List.sum; apply List.map_congr_left; intro x _; rcases x with ⟨x0, x1, x2, x3, x4, cx⟩; rfl
      · intro t3 r hr
        have hrv := hrs r hr
        rcases r with ⟨r0, r1, r2, r3, r4, cr⟩
        dsimp only at hrv
        rcases hrv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr0, hr0'⟩, hr1'⟩, hr1''⟩, hr2'⟩, hr2''⟩, hr3'⟩, hr3''⟩, hr4'⟩, hr4''⟩
        dsimp only
        rw [n6L4EvalTree_add, n6L4AvgS4Conj_canonS4Conj a b c d e
            (p0 + q0 + r0) (p1 + q1 + r1) (p2 + q2 + r2) (p3 + q3 + r3) (p4 + q4 + r4)
            (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hmul : (fun a' b' c' d' e' =>
            ((cp : ℂ) * n6L4Eval5 a' b' c' d' e' p0 p1 p2 p3 p4) *
            ((cq : ℂ) * n6L4Eval5 a' b' c' d' e' q0 q1 q2 q3 q4) *
            ((cr : ℂ) * n6L4Eval5 a' b' c' d' e' r0 r1 r2 r3 r4)) =
            (fun a' b' c' d' e' =>
              ((cp * cq * cr : ℤ) : ℂ) *
              n6L4Eval5 a' b' c' d' e' (p0 + q0 + r0) (p1 + q1 + r1) (p2 + q2 + r2) (p3 + q3 + r3) (p4 + q4 + r4)) := by
          funext a' b' c' d' e'
          rw [n6L4Eval5_add a' b' c' d' e' (p0 + q0) (p1 + q1) (p2 + q2) (p3 + q3) (p4 + q4)
              r0 r1 r2 r3 r4 (by omega) (by omega) (by omega) (by omega) (by omega),
              n6L4Eval5_add a' b' c' d' e' p0 p1 p2 p3 p4 q0 q1 q2 q3 q4
              (by omega) (by omega) (by omega) (by omega) (by omega)]
          push_cast; ring
        rw [hmul, n6L4AvgS4Conj_mul_int]
        push_cast; ring

/-! #### Soundness of `H`-Compression, `u_i` Expansion, and Dense Gram Factorization -/

private lemma n6L4_checkEquiv_sound (seed : N6L4MTree) (hseed : n6L4TreeIsZero seed = true)
    (grp : List (Equiv.Perm (Fin 4) × ℤ)) (vsList : List (List N6L4Tag))
    (hv : vsList.all (n6L4ValidTags 7 7) = true)
    (hchk : n6L4CheckEquiv seed grp vsList = true) :
    ∀ v ∈ vsList, ∀ p ∈ grp, ∀ a b c d e : ℂ,
      let g : Fin 4 → ℂ := ![b, c, d, e]
      n6L4EvalList a (g (p.1 0)) (g (p.1 1)) (g (p.1 2)) (g (p.1 3)) v =
        (p.2 : ℂ) * n6L4EvalList a b c d e v := by
  intro v hv_mem p hp_mem a b c d e
  simp only [n6L4CheckEquiv, List.all_eq_true] at hchk
  have hzero := n6L4EvalTree_eq_zero_of_isZero (n6L4EvalKeyRaw a b c d e) _ (hchk v hv_mem p hp_mem)
  have hvv : n6L4ValidTags 7 7 v = true := (List.all_eq_true.mp hv) v hv_mem
  have hvperm : n6L4ValidTags 7 7 (v.map (n6L4PermTag p.1)) = true := by
    simp only [n6L4ValidTags, List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at hvv ⊢
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hvv x hx
    rcases x with ⟨t0, t1, t2, t3, t4, coeff⟩
    dsimp only at hx'
    rcases hx' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩
    dsimp only [n6L4PermTag]
    simp only [n6L4Vec4_eq_vecCons]
    have h4 : ∀ i : Fin 4, (![t1, t2, t3, t4] : Fin 4 → ℕ) i / 8 ≤ 7 ∧
        (![t1, t2, t3, t4] : Fin 4 → ℕ) i % 8 ≤ 7 := by
      intro i; fin_cases i <;> simp <;> omega
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, (h4 _).1⟩, (h4 _).2⟩, (h4 _).1⟩, (h4 _).2⟩,
      (h4 _).1⟩, (h4 _).2⟩, (h4 _).1⟩, (h4 _).2⟩
  rw [n6L4EvalTree_addRawList a b c d e (-p.2) v _ hvv,
      n6L4EvalTree_addRawList a b c d e 1 (v.map (n6L4PermTag p.1)) seed hvperm,
      n6L4EvalTree_eq_zero_of_isZero _ seed hseed, ← n6L4EvalList_perm a b c d e p.1 v] at hzero
  simp only [zero_add, Int.cast_one, one_mul, Int.cast_neg] at hzero
  linear_combination hzero

private lemma n6L4_checkCompress_sound (seed : N6L4MTree) (hseed : n6L4TreeIsZero seed = true)
    (grp : List (Equiv.Perm (Fin 4) × ℤ)) (vsList vcsList : List (List N6L4Tag))
    (hv : vsList.all (n6L4ValidTags 7 7) = true) (hvc : vcsList.all (n6L4ValidTags 7 7) = true)
    (hchk : n6L4CheckCompress seed grp vsList vcsList = true) :
    ∀ pair ∈ vsList.zip vcsList, ∀ a b c d e : ℂ,
      (grp.map fun (σ, χ) =>
        let g : Fin 4 → ℂ := ![b, c, d, e]
        (χ : ℂ) * n6L4EvalList a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) pair.2).sum =
      (grp.length : ℂ) * n6L4EvalList a b c d e pair.1 := by
  intro pair hmem a b c d e
  simp only [n6L4CheckCompress, List.all_eq_true] at hchk
  have hzero := n6L4EvalTree_eq_zero_of_isZero (n6L4EvalKeyRaw a b c d e) _ (hchk pair hmem)
  have hvv : n6L4ValidTags 7 7 pair.1 = true := (List.all_eq_true.mp hv) pair.1 (List.of_mem_zip hmem).1
  have hvcv : n6L4ValidTags 7 7 pair.2 = true := (List.all_eq_true.mp hvc) pair.2 (List.of_mem_zip hmem).2
  have hstep : ∀ t' (p : Equiv.Perm (Fin 4) × ℤ), p ∈ grp →
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e) (n6L4AddRawList p.2 (pair.2.map (n6L4PermTag p.1)) t') =
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e) t' +
        (let g : Fin 4 → ℂ := ![b, c, d, e]
         (p.2 : ℂ) * n6L4EvalList a (g (p.1 0)) (g (p.1 1)) (g (p.1 2)) (g (p.1 3)) pair.2) := by
    intro t' p _
    have hvp : n6L4ValidTags 7 7 (pair.2.map (n6L4PermTag p.1)) = true := by
      simp only [n6L4ValidTags, List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at hvcv ⊢
      rintro _ ⟨x, hx, rfl⟩
      have hx' := hvcv x hx; rcases x with ⟨t0, t1, t2, t3, t4, coeff⟩
      dsimp only at hx'
      rcases hx' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩
      dsimp only [n6L4PermTag]
      simp only [n6L4Vec4_eq_vecCons]
      have h4 : ∀ i : Fin 4, (![t1, t2, t3, t4] : Fin 4 → ℕ) i / 8 ≤ 7 ∧
          (![t1, t2, t3, t4] : Fin 4 → ℕ) i % 8 ≤ 7 := by intro i; fin_cases i <;> simp <;> omega
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, (h4 _).1⟩, (h4 _).2⟩, (h4 _).1⟩, (h4 _).2⟩,
        (h4 _).1⟩, (h4 _).2⟩, (h4 _).1⟩, (h4 _).2⟩
    rw [n6L4EvalTree_addRawList a b c d e p.2 _ t' hvp, ← n6L4EvalList_perm a b c d e p.1 pair.2]
  rw [n6L4EvalTree_foldl_add (n6L4EvalKeyRaw a b c d e) _ _ grp hstep,
      n6L4EvalTree_addRawList a b c d e (-(grp.length : ℤ)) pair.1 seed hvv,
      n6L4EvalTree_eq_zero_of_isZero _ seed hseed] at hzero
  simp only [zero_add, Int.cast_neg, Int.cast_natCast] at hzero
  linear_combination hzero

private lemma n6L4_checkU_sound (seed : N6L4MTree) (hseed : n6L4TreeIsZero seed = true)
    (vsList usList : List (List N6L4Tag)) (gMat : List (List ℤ))
    (hv : vsList.all (n6L4ValidTags 7 7) = true) (hu : usList.all (n6L4ValidTags 7 7) = true)
    (hchk : n6L4CheckU seed vsList usList gMat = true) :
    ∀ pair ∈ usList.zip gMat, ∀ a b c d e : ℂ,
      n6L4EvalList a b c d e pair.1 =
        ((vsList.zip pair.2).map fun (vj, g) =>
          (g : ℂ) * starRingEnd ℂ (n6L4EvalList a b c d e vj)).sum := by
  intro pair hmem a b c d e
  simp only [n6L4CheckU, List.all_eq_true] at hchk
  have hzero := n6L4EvalTree_eq_zero_of_isZero (n6L4EvalKeyRaw a b c d e) _ (hchk pair hmem)
  have hu1 : n6L4ValidTags 7 7 pair.1 = true := (List.all_eq_true.mp hu) pair.1 (List.of_mem_zip hmem).1
  have hstep : ∀ t' (p : List N6L4Tag × ℤ), p ∈ vsList.zip pair.2 →
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e)
        (if p.2 == 0 then t' else n6L4AddRawList p.2 (p.1.map n6L4ConjTag) t') =
      n6L4EvalTree (n6L4EvalKeyRaw a b c d e) t' +
        (p.2 : ℂ) * starRingEnd ℂ (n6L4EvalList a b c d e p.1) := by
    intro t' p hp
    split_ifs with hg0
    · have hg : p.2 = 0 := beq_iff_eq.mp hg0
      simp [hg]
    · have hp1 : n6L4ValidTags 7 7 p.1 = true := (List.all_eq_true.mp hv) p.1 (List.of_mem_zip hp).1
      have hpc : n6L4ValidTags 7 7 (p.1.map n6L4ConjTag) = true := by
        simp only [n6L4ValidTags, List.all_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at hp1 ⊢
        rintro _ ⟨x, hx, rfl⟩
        have hx' := hp1 x hx; rcases x with ⟨t0, t1, t2, t3, t4, coeff⟩
        dsimp only at hx'
        rcases hx' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩
        dsimp only [n6L4ConjTag, n6L4SwapTag]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
          by omega⟩, by omega⟩, by omega⟩, by omega⟩
      rw [n6L4EvalTree_addRawList a b c d e p.2 _ t' hpc, n6L4EvalList_conj a b c d e p.1 hp1]
  rw [n6L4EvalTree_foldl_add (n6L4EvalKeyRaw a b c d e) _ _ (vsList.zip pair.2) hstep,
      n6L4EvalTree_addRawList a b c d e (-1) pair.1 seed hu1,
      n6L4EvalTree_eq_zero_of_isZero _ seed hseed] at hzero
  simp only [zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hzero
  linear_combination -hzero

private lemma n6L4_avgS4Conj_compress (grp : List (Equiv.Perm (Fin 4) × ℤ)) (hgrp : grp.length ≠ 0)
    (_hchi : grp.all (fun p => p.2 == 1 || p.2 == -1) = true)
    (v vc u : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)
    (hu_eq : ∀ p ∈ grp, ∀ a b c d e : ℂ,
      let g : Fin 4 → ℂ := ![b, c, d, e]
      u a (g (p.1 0)) (g (p.1 1)) (g (p.1 2)) (g (p.1 3)) = (p.2 : ℂ) * u a b c d e)
    (hcomp : ∀ a b c d e : ℂ,
      (grp.map fun (σ, χ) =>
        let g : Fin 4 → ℂ := ![b, c, d, e]
        (χ : ℂ) * vc a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))).sum =
      (grp.length : ℂ) * v a b c d e)
    (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e => vc a b c d e * u a b c d e) a b c d e =
      n6L4AvgS4Conj (fun a b c d e => v a b c d e * u a b c d e) a b c d e := by
  have hlen : (grp.length : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hgrp
  have hS4 : n6L4AvgS4 (fun a b c d e => vc a b c d e * u a b c d e) a b c d e =
      n6L4AvgS4 (fun a b c d e => v a b c d e * u a b c d e) a b c d e := by
    apply mul_left_cancel₀ hlen
    have hlhs : (grp.length : ℂ) * n6L4AvgS4 (fun a b c d e => vc a b c d e * u a b c d e) a b c d e =
        (grp.map fun (σ, _χ) =>
          n6L4AvgS4 (fun a b c d e =>
            let g : Fin 4 → ℂ := ![b, c, d, e]
            vc a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) *
            u a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))) a b c d e).sum := by
      have hconst : (grp.map fun (σ, _χ) =>
          n6L4AvgS4 (fun a b c d e =>
            let g : Fin 4 → ℂ := ![b, c, d, e]
            vc a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) *
            u a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))) a b c d e) =
          grp.map (fun _ => n6L4AvgS4 (fun a b c d e => vc a b c d e * u a b c d e) a b c d e) := by
        apply List.map_congr_left
        intro p _
        exact n6L4AvgS4_perm (fun a b c d e => vc a b c d e * u a b c d e) p.1 a b c d e
      rw [hconst, List.map_const', List.sum_replicate, nsmul_eq_mul]
    rw [hlhs]
    have hrhs_fn : (fun a b c d e => (grp.length : ℂ) * (v a b c d e * u a b c d e)) =
        (fun a b c d e => (grp.map fun (σ, χ) =>
          let g : Fin 4 → ℂ := ![b, c, d, e]
          vc a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) *
          u a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))).sum) := by
      funext a' b' c' d' e'
      have hc1 : (grp.length : ℂ) * (v a' b' c' d' e' * u a' b' c' d' e') =
          ((grp.length : ℂ) * v a' b' c' d' e') * u a' b' c' d' e' := by ring
      rw [hc1, ← hcomp a' b' c' d' e', n6L4List_sum_mul, List.map_map]
      congr 1; apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply]
      rw [hu_eq p hp a' b' c' d' e']
      ring
    have hsum_avg : ∀ (ls : List (Equiv.Perm (Fin 4) × ℤ))
        (F : Equiv.Perm (Fin 4) × ℤ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ),
        (ls.map fun p => n6L4AvgS4 (F p) a b c d e).sum =
        n6L4AvgS4 (fun a b c d e => (ls.map fun p => F p a b c d e).sum) a b c d e := by
      intro ls F
      induction ls with
      | nil => unfold n6L4AvgS4; simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, n6L4AvgS4_add]
    let F : Equiv.Perm (Fin 4) × ℤ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := fun (σ, _χ) a b c d e =>
      vc a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) *
      u a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3))
    have hhs : (grp.map fun p => n6L4AvgS4 (F p) a b c d e).sum =
        n6L4AvgS4 (fun a b c d e => (grp.map fun p => F p a b c d e).sum) a b c d e :=
      hsum_avg grp F
    have hstep : (grp.map fun (σ, _χ) => n6L4AvgS4 (fun a b c d e =>
        let g : Fin 4 → ℂ := ![b, c, d, e];
        vc a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) *
        u a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))) a b c d e).sum =
        (grp.map fun p => n6L4AvgS4 (F p) a b c d e).sum := by
      congr 1
    rw [hstep, hhs]
    have hF_eq : (fun a b c d e => (grp.map fun p => F p a b c d e).sum) =
        (fun a b c d e => (grp.length : ℂ) * (v a b c d e * u a b c d e)) := by
      rw [hrhs_fn]
    rw [hF_eq, n6L4AvgS4_mul_const]
  unfold n6L4AvgS4Conj; rw [hS4]

/-! #### Dense Gram Matrix Evaluator & Soundness (exact mirror of `Degree7L2Global`) -/

private noncomputable def n6L4EvalGram (a b c d e : ℂ) (vsList : List (List N6L4Tag))
    (rows : List (List ℤ)) : ℂ :=
  ((vsList.zip rows).map fun (vi, row) =>
    ((vsList.zip row).map fun (vj, g) =>
      (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum

private noncomputable def n6L4EvalDenseSqR (a b c d e : ℂ) (vsList : List (List N6L4Tag))
    (u : List ℤ) : ℝ :=
  ‖((vsList.zip u).map fun (vi, coeff) => (coeff : ℂ) * n6L4EvalList a b c d e vi).sum‖ ^ 2

private lemma n6L4EvalDenseSqR_nonneg (a b c d e : ℂ) (vsList : List (List N6L4Tag)) (u : List ℤ) :
    0 ≤ n6L4EvalDenseSqR a b c d e vsList u := sq_nonneg _

private lemma n6L4Norm_list_sum_sq (xs : List ℂ) :
    ((‖xs.sum‖ : ℂ) ^ 2) =
      (xs.map fun x => (xs.map fun y => x * starRingEnd ℂ y).sum).sum := by
  rw [n6L4_ofReal_norm_sq, n6L4List_sum_mul, map_list_sum]
  congr 1; apply List.map_congr_left; intro x _
  rw [n6L4List_mul_sum, List.map_map]; rfl

private lemma n6L4EvalDenseSqR_cast (a b c d e : ℂ) (vsList : List (List N6L4Tag)) (u : List ℤ) :
    (n6L4EvalDenseSqR a b c d e vsList u : ℂ) =
      ((vsList.zip u).map fun (vi, ci) =>
        ((vsList.zip u).map fun (vj, cj) =>
          (ci : ℂ) * (cj : ℂ) *
            (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum := by
  unfold n6L4EvalDenseSqR
  push_cast
  rw [n6L4Norm_list_sum_sq, List.map_map]
  congr 1; apply List.map_congr_left; intro p1 _
  rcases p1 with ⟨vi, ci⟩; simp only [Function.comp_apply]
  rw [List.map_map]; congr 1; apply List.map_congr_left; intro p2 _
  rcases p2 with ⟨vj, cj⟩; simp only [Function.comp_apply, map_mul, map_intCast]; ring

private lemma n6L4Sum_zip_zipWith_add (f : List N6L4Tag → ℂ) (wui : ℤ) :
    ∀ (vs : List (List N6L4Tag)) (u row : List ℤ), u.length = vs.length → row.length = vs.length →
      ((vs.zip (List.zipWith (fun uj g => if uj == 0 then g else g + wui * uj) u row)).map fun (b, g) => (g : ℂ) * f b).sum =
      ((vs.zip row).map fun (b, g) => (g : ℂ) * f b).sum +
      (wui : ℂ) * ((vs.zip u).map fun (b, uj) => (uj : ℂ) * f b).sum
  | [], [], [], _, _ => by simp
  | b :: bs, uj :: u, g :: row, hu, hr => by
    simp only [List.length_cons, Nat.succ.injEq] at hu hr
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [n6L4Sum_zip_zipWith_add f wui bs u row hu hr]
    split_ifs with h0
    · rw [beq_iff_eq.mp h0]; push_cast; ring
    · push_cast; ring

private lemma n6L4EvalGram_zeroMat_aux (a b c d e : ℂ) (vs : List (List N6L4Tag)) :
    ∀ (vs1 : List (List N6L4Tag)) (n : ℕ),
      ((vs1.zip (List.replicate n (List.replicate vs.length (0 : ℤ)))).map fun (vi, row) =>
        ((vs.zip row).map fun (vj, g) =>
          (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum = (0 : ℂ) := by
  intro vs1 n
  have hrow : ∀ (vi : List N6L4Tag) (vs2 : List (List N6L4Tag)) (k : ℕ),
      ((vs2.zip (List.replicate k (0 : ℤ))).map fun (vj, g) =>
        (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum = (0 : ℂ) := by
    intro vi vs2; induction vs2 with
    | nil => intro k; simp
    | cons vj vs2 ih =>
      intro k; cases k with
      | zero => simp
      | succ k => simp [List.replicate_succ, ih k]
  induction vs1 generalizing n with
  | nil => simp
  | cons vi vs1 ih =>
    cases n with
    | zero => simp
    | succ n => simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]; rw [hrow, ih n, add_zero]

private lemma n6L4EvalGram_zeroMat (a b c d e : ℂ) (vs : List (List N6L4Tag)) :
    n6L4EvalGram a b c d e vs (n6L4ZeroMat vs.length) = 0 :=
  n6L4EvalGram_zeroMat_aux a b c d e vs vs vs.length

private lemma n6L4AddOuter_shape (wt : ℤ) (d : ℕ) (u : List ℤ) (mat : List (List ℤ))
    (hu : u.length = d) (hm : mat.length = d) (hr : ∀ r ∈ mat, r.length = d) :
    (n6L4AddOuter wt u mat).length = d ∧ ∀ r ∈ n6L4AddOuter wt u mat, r.length = d := by
  unfold n6L4AddOuter; constructor
  · simp [hu, hm]
  · intro r hrm; rw [List.mem_iff_getElem] at hrm; obtain ⟨i, hi, rfl⟩ := hrm
    simp only [List.length_zipWith, hu, hm, min_self] at hi
    simp only [List.getElem_zipWith]
    have hri : mat[i].length = d := hr mat[i] (List.getElem_mem _)
    split_ifs <;> simp [hri, hu]

private lemma n6L4EvalGram_addOuter_aux (a b c d e : ℂ) (vs : List (List N6L4Tag)) (wt : ℤ)
    (uFull : List ℤ) (huFull : uFull.length = vs.length) :
    ∀ (vs1 : List (List N6L4Tag)) (u1 : List ℤ) (mat1 : List (List ℤ)),
      u1.length = vs1.length → mat1.length = vs1.length → (∀ r ∈ mat1, r.length = vs.length) →
      ((vs1.zip (List.zipWith (fun ui row =>
          if ui == 0 then row else
            let wui := wt * ui
            List.zipWith (fun uj g => if uj == 0 then g else g + wui * uj) uFull row) u1 mat1)).map fun (vi, row) =>
        ((vs.zip row).map fun (vj, g) =>
          (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum =
      ((vs1.zip mat1).map fun (vi, row) =>
        ((vs.zip row).map fun (vj, g) =>
          (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum +
      (wt : ℂ) * ((vs1.zip u1).map fun (vi, ci) =>
        ((vs.zip uFull).map fun (vj, cj) =>
          (ci : ℂ) * (cj : ℂ) *
            (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum
  | [], [], [], _, _, _ => by simp
  | vi :: vs1, ui :: u1, row :: mat1, hu, hm, hr => by
    simp only [List.length_cons, Nat.succ.injEq] at hu hm
    have hrow_len : row.length = vs.length := hr row List.mem_cons_self
    have hmat_len : ∀ r ∈ mat1, r.length = vs.length := fun r hrm => hr r (List.mem_cons_of_mem row hrm)
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [n6L4EvalGram_addOuter_aux a b c d e vs wt uFull huFull vs1 u1 mat1 hu hm hmat_len]
    split_ifs with h0
    · rw [beq_iff_eq.mp h0]
      have hz : ((vs.zip uFull).map fun (vj, cj) =>
          ((0 : ℤ) : ℂ) * (cj : ℂ) *
            (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum = 0 := by
        have hmap : ((vs.zip uFull).map fun (vj, cj) =>
            ((0 : ℤ) : ℂ) * (cj : ℂ) *
              (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))) =
            (vs.zip uFull).map (fun _ => (0 : ℂ)) := by
          apply List.map_congr_left; intro p _; rcases p with ⟨vj, cj⟩; simp
        rw [hmap, List.map_const', List.sum_replicate, smul_zero]
      rw [hz]; ring
    · have hhead := n6L4Sum_zip_zipWith_add
        (fun vj => n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))
        (wt * ui) vs uFull row huFull hrow_len
      rw [hhead]
      have hfactor : ((wt * ui : ℤ) : ℂ) * ((vs.zip uFull).map fun (vj, uj) =>
          (uj : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum =
          (wt : ℂ) * ((vs.zip uFull).map fun (vj, cj) =>
            (ui : ℂ) * (cj : ℂ) *
              (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum := by
        push_cast; rw [mul_assoc, n6L4List_mul_sum, List.map_map]; congr 1; congr 1
        apply List.map_congr_left
        intro p _; rcases p with ⟨vj, cj⟩; simp only [Function.comp_apply]; ring
      rw [hfactor]; ring

private lemma n6L4EvalGram_denseGram (a b c d e : ℂ) (vs : List (List N6L4Tag))
    (sqs : List (ℤ × List ℤ)) (hlens : sqs.all (fun p => p.2.length == vs.length) = true) :
    n6L4EvalGram a b c d e vs (n6L4DenseGram vs.length sqs) =
      (sqs.map fun (wt, u) => (wt : ℂ) * (n6L4EvalDenseSqR a b c d e vs u : ℂ)).sum := by
  have hfold : ∀ (ls : List (ℤ × List ℤ)) (mat : List (List ℤ)),
      ls.all (fun p => p.2.length == vs.length) = true →
      mat.length = vs.length → (∀ r ∈ mat, r.length = vs.length) →
      n6L4EvalGram a b c d e vs (ls.foldl (fun m (wt, u) => n6L4AddOuter wt u m) mat) =
      n6L4EvalGram a b c d e vs mat +
        (ls.map fun (wt, u) => (wt : ℂ) * (n6L4EvalDenseSqR a b c d e vs u : ℂ)).sum := by
    intro ls; induction ls with
    | nil => intro mat _ _ _; simp
    | cons x xs ih =>
      intro mat hls hm hr
      rcases x with ⟨wt, u⟩
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hls
      rcases hls with ⟨hu, hxs⟩
      have hsh := n6L4AddOuter_shape wt vs.length u mat hu hm hr
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (n6L4AddOuter wt u mat) hxs hsh.1 hsh.2]
      have hstep : n6L4EvalGram a b c d e vs (n6L4AddOuter wt u mat) =
          n6L4EvalGram a b c d e vs mat + (wt : ℂ) * (n6L4EvalDenseSqR a b c d e vs u : ℂ) := by
        unfold n6L4EvalGram n6L4AddOuter
        rw [n6L4EvalGram_addOuter_aux a b c d e vs wt u hu vs u mat hu hm hr,
            n6L4EvalDenseSqR_cast]
      rw [hstep]; ring
  unfold n6L4DenseGram
  rw [hfold sqs (n6L4ZeroMat vs.length) hlens (by simp [n6L4ZeroMat]) (by
    intro r hr; simp only [n6L4ZeroMat, List.mem_replicate] at hr; rw [hr.2]; simp),
    n6L4EvalGram_zeroMat, zero_add]

private lemma n6L4EvalGram_scaleMat (a b c d e : ℂ) (s : ℤ) (vs : List (List N6L4Tag))
    (mat : List (List ℤ)) :
    n6L4EvalGram a b c d e vs (n6L4ScaleMat s mat) = (s : ℂ) * n6L4EvalGram a b c d e vs mat := by
  unfold n6L4EvalGram n6L4ScaleMat
  have hrow : ∀ (vi : List N6L4Tag) (ws : List (List N6L4Tag)) (row : List ℤ),
      ((ws.zip (row.map (fun x => s * x))).map fun (vj, g) =>
        (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum =
      (s : ℂ) * ((ws.zip row).map fun (vj, g) =>
        (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum := by
    intro vi ws; induction ws with
    | nil => intro row; simp
    | cons vj ws' ih =>
      intro row; cases row with
      | nil => simp
      | cons g gs => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih gs]; push_cast; ring
  have houter : ∀ (ws : List (List N6L4Tag)) (ms : List (List ℤ)),
      ((ws.zip (ms.map (fun row => row.map (fun x => s * x)))).map fun (vi, row) =>
        ((vs.zip row).map fun (vj, g) =>
          (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum =
      (s : ℂ) * ((ws.zip ms).map fun (vi, row) =>
        ((vs.zip row).map fun (vj, g) =>
          (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum).sum := by
    intro ws; induction ws with
    | nil => intro ms; simp
    | cons vi ws' ih =>
      intro ms; cases ms with
      | nil => simp
      | cons r rs => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, hrow vi vs r, ih rs]; ring
  exact houter vs mat

/-! #### `S_5 × conj` Averaging Operator for the Cyclic-5 Remainder Sum -/

private noncomputable def n6L4AvgS5 (f : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) : ℂ :=
  (1 / 120 : ℂ) * ∑ σ : Equiv.Perm (Fin 5), f (w ∘ σ)

private noncomputable def n6L4AvgS5Conj (f : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (n6L4AvgS5 f w + starRingEnd ℂ (n6L4AvgS5 f w))

private lemma n6L4AvgS5_add (f1 f2 : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) :
    n6L4AvgS5 (fun u => f1 u + f2 u) w = n6L4AvgS5 f1 w + n6L4AvgS5 f2 w := by
  unfold n6L4AvgS5; rw [Finset.sum_add_distrib]; ring

private lemma n6L4AvgS5_mul_const (k : ℂ) (f : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) :
    n6L4AvgS5 (fun u => k * f u) w = k * n6L4AvgS5 f w := by
  unfold n6L4AvgS5; rw [← Finset.mul_sum]; ring

private lemma n6L4AvgS5_perm (f : (Fin 5 → ℂ) → ℂ) (τ : Equiv.Perm (Fin 5)) (w : Fin 5 → ℂ) :
    n6L4AvgS5 (fun u => f (u ∘ τ)) w = n6L4AvgS5 f w := by
  unfold n6L4AvgS5; apply congrArg ((1 / 120 : ℂ) * ·)
  have h := Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin 5) => f (w ∘ σ))
  rw [← h]
  apply Finset.sum_congr rfl; intro σ _
  rfl

private lemma n6L4AvgS5_of_inv (f : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ)
    (hinv : ∀ σ : Equiv.Perm (Fin 5), f (w ∘ σ) = f w) :
    n6L4AvgS5 f w = f w := by
  unfold n6L4AvgS5
  rw [Finset.sum_congr rfl (fun σ _ => hinv σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma n6L4AvgS5Conj_add (f1 f2 : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) :
    n6L4AvgS5Conj (fun u => f1 u + f2 u) w = n6L4AvgS5Conj f1 w + n6L4AvgS5Conj f2 w := by
  unfold n6L4AvgS5Conj; rw [n6L4AvgS5_add, map_add]; ring

private lemma n6L4AvgS5Conj_mul_int (k : ℤ) (f : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) :
    n6L4AvgS5Conj (fun u => (k : ℂ) * f u) w = (k : ℂ) * n6L4AvgS5Conj f w := by
  unfold n6L4AvgS5Conj; rw [n6L4AvgS5_mul_const, map_mul, map_intCast]; ring

private lemma n6L4AvgS5Conj_conj (f : (Fin 5 → ℂ) → ℂ) (w : Fin 5 → ℂ) :
    n6L4AvgS5Conj (fun u => starRingEnd ℂ (f u)) w = n6L4AvgS5Conj f w := by
  unfold n6L4AvgS5Conj
  have hc : n6L4AvgS5 (fun u => starRingEnd ℂ (f u)) w = starRingEnd ℂ (n6L4AvgS5 f w) := by
    unfold n6L4AvgS5; rw [map_mul, map_div₀, map_one, map_ofNat, map_sum]
  rw [hc, starRingEnd_self_apply]; ring

private lemma n6L4AvgS5_swap (w : Fin 5 → ℂ) (i j : Fin 5) (t : Fin 5 → ℕ) :
    n6L4AvgS5 (fun u => ∏ m : Fin 5, n6L4EvalTag (u m) (t (Equiv.swap i j m))) w =
      n6L4AvgS5 (fun u => ∏ m : Fin 5, n6L4EvalTag (u m) (t m)) w := by
  have h := n6L4AvgS5_perm (fun u => ∏ m : Fin 5, n6L4EvalTag (u m) (t m)) (Equiv.swap i j) w
  rw [← h]
  congr 1; funext u
  dsimp only [Function.comp_apply]
  rw [← Equiv.prod_comp (Equiv.swap i j) (fun m => n6L4EvalTag (u (Equiv.swap i j m)) (t m))]
  apply Finset.prod_congr rfl; intro m _; simp

private noncomputable def n6L4EvalKeyS5 (w : Fin 5 → ℂ) (k : ℕ) : ℂ :=
  n6L4AvgS5Conj (fun u => n6L4EvalKeyRaw (u 0) (u 1) (u 2) (u 3) (u 4) k) w

private lemma n6L4AvgS5_swap_pair (w : Fin 5 → ℂ) (t0 t1 t2 t3 t4 : ℕ) :
    (n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t1 t0 t2 t3 t4) w =
     n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w) ∧
    (n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t2 t1 t3 t4) w =
     n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w) ∧
    (n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t3 t2 t4) w =
     n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w) ∧
    (n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t4 t3) w =
     n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w) ∧
    (n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t2 t1 t0 t3 t4) w =
     n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w) ∧
    (n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t3 t2 t1 t4) w =
     n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w) := by
  have hp : ∀ (i j : Fin 5),
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4)
        ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 0))
        ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 1))
        ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 2))
        ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 3))
        ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 4))) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w := by
    intro i j
    have h := n6L4AvgS5_swap w i j ![t0, t1, t2, t3, t4]
    have hlhs : (fun u : Fin 5 → ℂ => ∏ m : Fin 5, n6L4EvalTag (u m) ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j m))) =
        (fun u : Fin 5 → ℂ => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4)
          ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 0))
          ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 1))
          ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 2))
          ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 3))
          ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) (Equiv.swap i j 4))) := by
      funext u; unfold n6L4Eval5; simp [Fin.prod_univ_five]
    have hrhs : (fun u : Fin 5 → ℂ => ∏ m : Fin 5, n6L4EvalTag (u m) ((![t0, t1, t2, t3, t4] : Fin 5 → ℕ) m)) =
        (fun u : Fin 5 → ℂ => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) := by
      funext u; unfold n6L4Eval5; simp [Fin.prod_univ_five]
    rw [hlhs, hrhs] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Equiv.swap_apply_def] using hp 0 1
  · simpa [Equiv.swap_apply_def] using hp 1 2
  · simpa [Equiv.swap_apply_def] using hp 2 3
  · simpa [Equiv.swap_apply_def] using hp 3 4
  · simpa [Equiv.swap_apply_def] using hp 0 2
  · simpa [Equiv.swap_apply_def] using hp 1 3

private lemma n6L4AvgS5_canonS5 (w : Fin 5 → ℂ) (t0 t1 t2 t3 t4 : ℕ)
    (h0 : t0 < 64) (h1 : t1 < 64) (h2 : t2 < 64) (h3 : t3 < 64) (h4 : t4 < 64) :
    n6L4AvgS5 (fun u => n6L4EvalKeyRaw (u 0) (u 1) (u 2) (u 3) (u 4) (n6L4CanonS5 t0 t1 t2 t3 t4)) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w := by
  have hs01 : ∀ a b c d e, n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) b a c d e) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w :=
    fun a b c d e => (n6L4AvgS5_swap_pair w a b c d e).1
  have hs12 : ∀ a b c d e, n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a c b d e) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w :=
    fun a b c d e => (n6L4AvgS5_swap_pair w a b c d e).2.1
  have hs23 : ∀ a b c d e, n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b d c e) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w :=
    fun a b c d e => (n6L4AvgS5_swap_pair w a b c d e).2.2.1
  have hs34 : ∀ a b c d e, n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c e d) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w :=
    fun a b c d e => (n6L4AvgS5_swap_pair w a b c d e).2.2.2.1
  have hs02 : ∀ a b c d e, n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) c b a d e) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w :=
    fun a b c d e => (n6L4AvgS5_swap_pair w a b c d e).2.2.2.2.1
  have hs13 : ∀ a b c d e, n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a d c b e) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w :=
    fun a b c d e => (n6L4AvgS5_swap_pair w a b c d e).2.2.2.2.2
  have hstep : ∀ (a b c d e : ℕ), a < 64 → b < 64 → c < 64 → d < 64 → e < 64 →
      (let (x, y) := if a ≤ b then (a, b) else (b, a);
       n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) x y c d e) w =
       n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) a b c d e) w) := by
    intro a b c d e _ _ _ _ _; split_ifs; exact rfl; exact hs01 a b c d e
  -- Step through the 9 comparators of n6L4Sort5 cleanly
  unfold n6L4CanonS5 n6L4Sort5
  set p1 := if t0 ≤ t1 then (t0, t1) else (t1, t0)
  have hp1_lt : p1.1 < 64 ∧ p1.2 < 64 := by dsimp [p1]; split_ifs <;> omega
  have hp1_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p1.1 p1.2 t2 t3 t4) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w := by
    dsimp [p1]; split_ifs; rfl; exact hs01 t0 t1 t2 t3 t4
  set p2 := if t2 ≤ t3 then (t2, t3) else (t3, t2)
  have hp2_lt : p2.1 < 64 ∧ p2.2 < 64 := by dsimp [p2]; split_ifs <;> omega
  have hp2_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p1.1 p1.2 p2.1 p2.2 t4) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p1.1 p1.2 t2 t3 t4) w := by
    dsimp [p2]; split_ifs; rfl; exact hs23 p1.1 p1.2 t2 t3 t4
  set p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
  have hp3_lt : p3.1 < 64 ∧ p3.2 < 64 := by dsimp [p3]; split_ifs <;> omega
  have hp3_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p1.2 p3.2 p2.2 t4) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p1.1 p1.2 p2.1 p2.2 t4) w := by
    dsimp [p3]; split_ifs; rfl; exact hs02 p1.1 p1.2 p2.1 p2.2 t4
  set p4 := if p1.2 ≤ p2.2 then (p1.2, p2.2) else (p2.2, p1.2)
  have hp4_lt : p4.1 < 64 ∧ p4.2 < 64 := by dsimp [p4]; split_ifs <;> omega
  have hp4_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p4.1 p3.2 p4.2 t4) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p1.2 p3.2 p2.2 t4) w := by
    dsimp [p4]; split_ifs; rfl; exact hs13 p3.1 p1.2 p3.2 p2.2 t4
  set p5 := if p4.1 ≤ p3.2 then (p4.1, p3.2) else (p3.2, p4.1)
  have hp5_lt : p5.1 < 64 ∧ p5.2 < 64 := by dsimp [p5]; split_ifs <;> omega
  have hp5_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p5.1 p5.2 p4.2 t4) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p4.1 p3.2 p4.2 t4) w := by
    dsimp [p5]; split_ifs; rfl; exact hs12 p3.1 p4.1 p3.2 p4.2 t4
  set p6 := if p4.2 ≤ t4 then (p4.2, t4) else (t4, p4.2)
  have hp6_lt : p6.1 < 64 ∧ p6.2 < 64 := by dsimp [p6]; split_ifs <;> omega
  have hp6_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p5.1 p5.2 p6.1 p6.2) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p5.1 p5.2 p4.2 t4) w := by
    dsimp [p6]; split_ifs; rfl; exact hs34 p3.1 p5.1 p5.2 p4.2 t4
  set p7 := if p5.2 ≤ p6.1 then (p5.2, p6.1) else (p6.1, p5.2)
  have hp7_lt : p7.1 < 64 ∧ p7.2 < 64 := by dsimp [p7]; split_ifs <;> omega
  have hp7_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p5.1 p7.1 p7.2 p6.2) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p5.1 p5.2 p6.1 p6.2) w := by
    dsimp [p7]; split_ifs; rfl; exact hs23 p3.1 p5.1 p5.2 p6.1 p6.2
  set p8 := if p5.1 ≤ p7.1 then (p5.1, p7.1) else (p7.1, p5.1)
  have hp8_lt : p8.1 < 64 ∧ p8.2 < 64 := by dsimp [p8]; split_ifs <;> omega
  have hp8_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p8.1 p8.2 p7.2 p6.2) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p5.1 p7.1 p7.2 p6.2) w := by
    dsimp [p8]; split_ifs; rfl; exact hs12 p3.1 p5.1 p7.1 p7.2 p6.2
  set p9 := if p3.1 ≤ p8.1 then (p3.1, p8.1) else (p8.1, p3.1)
  have hp9_lt : p9.1 < 64 ∧ p9.2 < 64 := by dsimp [p9]; split_ifs <;> omega
  have hp9_eq : n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p9.1 p9.2 p8.2 p7.2 p6.2) w =
      n6L4AvgS5 (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p3.1 p8.1 p8.2 p7.2 p6.2) w := by
    dsimp [p9]; split_ifs; rfl; exact hs01 p3.1 p8.1 p8.2 p7.2 p6.2
  have hraw : (fun u : Fin 5 → ℂ => n6L4EvalKeyRaw (u 0) (u 1) (u 2) (u 3) (u 4)
      (n6L4RawKey p9.1 p9.2 p8.2 p7.2 p6.2)) =
      (fun u : Fin 5 → ℂ => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) p9.1 p9.2 p8.2 p7.2 p6.2) := by
    funext u; exact n6L4EvalKeyRaw_rawKey (u 0) (u 1) (u 2) (u 3) (u 4) _ _ _ _ _
      hp9_lt.2 hp8_lt.2 hp7_lt.2 hp6_lt.2
  rw [hraw, hp9_eq, hp8_eq, hp7_eq, hp6_eq, hp5_eq, hp4_eq, hp3_eq, hp2_eq, hp1_eq]

private lemma n6L4AvgS5Conj_canonS5Conj (w : Fin 5 → ℂ) (t0 t1 t2 t3 t4 : ℕ)
    (h0 : t0 < 64) (h1 : t1 < 64) (h2 : t2 < 64) (h3 : t3 < 64) (h4 : t4 < 64) :
    n6L4EvalKeyS5 w (n6L4CanonS5Conj t0 t1 t2 t3 t4) =
      n6L4AvgS5Conj (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4) w := by
  unfold n6L4EvalKeyS5 n6L4CanonS5Conj
  dsimp only
  split_ifs
  · unfold n6L4AvgS5Conj; rw [n6L4AvgS5_canonS5 w t0 t1 t2 t3 t4 h0 h1 h2 h3 h4]
  · have hs0 : n6L4SwapTag t0 < 64 := by unfold n6L4SwapTag; omega
    have hs1 : n6L4SwapTag t1 < 64 := by unfold n6L4SwapTag; omega
    have hs2 : n6L4SwapTag t2 < 64 := by unfold n6L4SwapTag; omega
    have hs3 : n6L4SwapTag t3 < 64 := by unfold n6L4SwapTag; omega
    have hs4 : n6L4SwapTag t4 < 64 := by unfold n6L4SwapTag; omega
    have hstep : n6L4AvgS5Conj (fun u => n6L4EvalKeyRaw (u 0) (u 1) (u 2) (u 3) (u 4)
        (n6L4CanonS5 (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2) (n6L4SwapTag t3) (n6L4SwapTag t4))) w =
        n6L4AvgS5Conj (fun u => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4)
          (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2) (n6L4SwapTag t3) (n6L4SwapTag t4)) w := by
      unfold n6L4AvgS5Conj; rw [n6L4AvgS5_canonS5 w _ _ _ _ _ hs0 hs1 hs2 hs3 hs4]
    rw [hstep]
    have hconj : (fun u : Fin 5 → ℂ => n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4)
        (n6L4SwapTag t0) (n6L4SwapTag t1) (n6L4SwapTag t2) (n6L4SwapTag t3) (n6L4SwapTag t4)) =
        (fun u : Fin 5 → ℂ => starRingEnd ℂ (n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4)) := by
      funext u; exact (n6L4Eval5_conj (u 0) (u 1) (u 2) (u 3) (u 4) t0 t1 t2 t3 t4 h0 h1 h2 h3 h4).symm
    rw [hconj, n6L4AvgS5Conj_conj]

private lemma n6L4Cyc5_evalKeyS4 (w : Fin 5 → ℂ) (k : ℕ) (hk : k / 16777216 < 64) :
    n6L4EvalKeyS4 (w 0) (w 1) (w 2) (w 3) (w 4) k +
    n6L4EvalKeyS4 (w 1) (w 2) (w 3) (w 4) (w 0) k +
    n6L4EvalKeyS4 (w 2) (w 3) (w 4) (w 0) (w 1) k +
    n6L4EvalKeyS4 (w 3) (w 4) (w 0) (w 1) (w 2) k +
    n6L4EvalKeyS4 (w 4) (w 0) (w 1) (w 2) (w 3) k =
      5 * n6L4EvalKeyS5 w (n6L4CanonS5Conj (k / 16777216) ((k / 262144) % 64)
        ((k / 4096) % 64) ((k / 64) % 64) (k % 64)) := by
  have h5 : ∀ (f : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ),
      n6L4AvgS4 f (w 0) (w 1) (w 2) (w 3) (w 4) +
      n6L4AvgS4 f (w 1) (w 2) (w 3) (w 4) (w 0) +
      n6L4AvgS4 f (w 2) (w 3) (w 4) (w 0) (w 1) +
      n6L4AvgS4 f (w 3) (w 4) (w 0) (w 1) (w 2) +
      n6L4AvgS4 f (w 4) (w 0) (w 1) (w 2) (w 3) =
      5 * n6L4AvgS5 (fun u => f (u 0) (u 1) (u 2) (u 3) (u 4)) w := by
    intro f
    -- Bijection Fin 5 × Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 5)
    let cyc : Fin 5 → Equiv.Perm (Fin 5) := fun j =>
      { toFun := fun i => i + j, invFun := fun i => i - j,
        left_inv := fun i => add_sub_cancel_right i j,
        right_inv := fun i => sub_add_cancel i j }
    let lift4 : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 5) := fun τ =>
      { toFun := fun i => if h : i = 0 then 0 else (τ ⟨i.1 - 1, by omega⟩).succ,
        invFun := fun i => if h : i = 0 then 0 else (τ.symm ⟨i.1 - 1, by omega⟩).succ,
        left_inv := fun i => by
          by_cases h : i = 0
          · simp [h]
          · have h1 : (τ ⟨i.1 - 1, by omega⟩).succ ≠ 0 := Fin.succ_ne_zero _
            simp only [h, ↓reduceDIte, h1, Fin.val_succ, add_tsub_cancel_right, Fin.eta,
              Equiv.symm_apply_apply]
            ext; simp; omega
        right_inv := fun i => by
          by_cases h : i = 0
          · simp [h]
          · have h1 : (τ.symm ⟨i.1 - 1, by omega⟩).succ ≠ 0 := Fin.succ_ne_zero _
            simp only [h, ↓reduceDIte, h1, Fin.val_succ, add_tsub_cancel_right, Fin.eta,
              Equiv.apply_symm_apply]
            ext; simp; omega }
    let e : Fin 5 × Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 5) :=
      { toFun := fun ⟨j, τ⟩ => (cyc j) * (lift4 τ),
        invFun := fun σ =>
          let j := σ 0
          let ρ := (cyc j).symm * σ
          have hρ0 : ρ 0 = 0 := by simp [ρ, j, cyc]
          let τ : Equiv.Perm (Fin 4) :=
            { toFun := fun i => ⟨(ρ i.succ).1 - 1, by
                have hne : ρ i.succ ≠ 0 := by
                  intro h0; exact Fin.succ_ne_zero i (ρ.injective (h0.trans hρ0.symm))
                have hpos : 0 < (ρ i.succ).1 := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
                omega⟩,
              invFun := fun i => ⟨(ρ.symm i.succ).1 - 1, by
                have hne : ρ.symm i.succ ≠ 0 := by
                  intro h0
                  have : i.succ = ρ 0 := by rw [← h0, Equiv.apply_symm_apply]
                  exact Fin.succ_ne_zero i (this.trans hρ0)
                have hpos : 0 < (ρ.symm i.succ).1 := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
                omega⟩,
              left_inv := fun i => by
                have hne : ρ i.succ ≠ 0 := by
                  intro h0; exact Fin.succ_ne_zero i (ρ.injective (h0.trans hρ0.symm))
                have hpos : 0 < (ρ i.succ).1 := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
                have hs : (⟨(ρ i.succ).1 - 1, by omega⟩ : Fin 4).succ = ρ i.succ := by
                  ext; simp; omega
                ext; simp [hs]
              right_inv := fun i => by
                have hne : ρ.symm i.succ ≠ 0 := by
                  intro h0
                  have : i.succ = ρ 0 := by rw [← h0, Equiv.apply_symm_apply]
                  exact Fin.succ_ne_zero i (this.trans hρ0)
                have hpos : 0 < (ρ.symm i.succ).1 := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
                have hs : (⟨(ρ.symm i.succ).1 - 1, by omega⟩ : Fin 4).succ = ρ.symm i.succ := by
                  ext; simp; omega
                ext; simp [hs] }
          (j, τ),
        left_inv := fun ⟨j, τ⟩ => by
          have hj : ((cyc j) * (lift4 τ)) 0 = j := by simp [cyc, lift4]
          apply Prod.ext
          · exact hj
          · ext k
            simp only [hj, Equiv.coe_fn_mk]
            have hρ : ∀ m : Fin 5, ((cyc j).symm * (cyc j * lift4 τ)) m = lift4 τ m := by
              intro m; simp [cyc]
            rw [hρ k.succ]
            simp [lift4]
        right_inv := fun σ => by
          ext i
          by_cases hi : i = 0
          · subst hi; simp [cyc, lift4]
          · simp only [Equiv.Perm.mul_apply, lift4, hi, ↓reduceDIte, Equiv.coe_fn_mk]
            have hne : ((cyc (σ 0)).symm * σ) i ≠ 0 := by
              intro h0
              have h1 : σ i = σ 0 := by
                have := congrArg (cyc (σ 0)) h0
                simpa [cyc] using this
              exact hi (σ.injective h1)
            have hpos : 0 < (((cyc (σ 0)).symm * σ) i).1 :=
              Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
            have hi_eq : (⟨i.1 - 1, by omega⟩ : Fin 4).succ = i := by
              have hpi : 0 < i.1 := Nat.pos_of_ne_zero (fun hv => hi (Fin.ext hv))
              ext; simp; omega
            have hs : (⟨(((cyc (σ 0)).symm * σ) (⟨i.1 - 1, by omega⟩ : Fin 4).succ).1 - 1, by omega⟩ : Fin 4).succ =
                ((cyc (σ 0)).symm * σ) i := by
              apply Fin.ext
              simp only [Fin.val_succ, hi_eq]
              omega
            have hstep : (cyc (σ 0)) (⟨(((cyc (σ 0)).symm * σ) (⟨i.1 - 1, by omega⟩ : Fin 4).succ).1 - 1, by omega⟩ : Fin 4).succ = σ i := by
              rw [hs]; simp [cyc]
            exact congrArg Fin.val hstep }
    have hsum : ∑ σ : Equiv.Perm (Fin 5), f (w (σ 0)) (w (σ 1)) (w (σ 2)) (w (σ 3)) (w (σ 4)) =
        ∑ j : Fin 5, ∑ τ : Equiv.Perm (Fin 4),
          f (w ((e (j, τ)) 0)) (w ((e (j, τ)) 1)) (w ((e (j, τ)) 2)) (w ((e (j, τ)) 3)) (w ((e (j, τ)) 4)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (j : Fin 5) (τ : Equiv.Perm (Fin 4)),
        f (w ((e (j, τ)) 0)) (w ((e (j, τ)) 1)) (w ((e (j, τ)) 2)) (w ((e (j, τ)) 3)) (w ((e (j, τ)) 4)) =
        let g : Fin 4 → ℂ := ![w (1 + j), w (2 + j), w (3 + j), w (4 + j)]
        f (w j) (g (τ 0)) (g (τ 1)) (g (τ 2)) (g (τ 3)) := by
      intro j τ
      have h0 : (e (j, τ)) 0 = j := by simp [e, cyc, lift4]
      have hsucc : ∀ k : Fin 4, w ((e (j, τ)) k.succ) =
          (![w (1 + j), w (2 + j), w (3 + j), w (4 + j)] : Fin 4 → ℂ) (τ k) := by
        intro k
        have hk : (e (j, τ)) k.succ = (τ k).succ + j := by
          simp [e, cyc, lift4]
        rw [hk]
        generalize τ k = m
        fin_cases m <;> rfl
      rw [h0]
      change f (w j) (w ((e (j, τ)) (0 : Fin 4).succ)) (w ((e (j, τ)) (1 : Fin 4).succ))
        (w ((e (j, τ)) (2 : Fin 4).succ)) (w ((e (j, τ)) (3 : Fin 4).succ)) = _
      rw [hsucc 0, hsucc 1, hsucc 2, hsucc 3]
    unfold n6L4AvgS5 n6L4AvgS4
    dsimp only [Function.comp_apply]
    rw [hsum]
    simp_rw [hterm]
    rw [Fin.sum_univ_five]
    have hfin0 : (1 : Fin 5) + 0 = 1 ∧ (2 : Fin 5) + 0 = 2 ∧ (3 : Fin 5) + 0 = 3 ∧ (4 : Fin 5) + 0 = 4 := by decide
    have hfin1 : (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧ (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
    have hfin2 : (1 : Fin 5) + 2 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧ (3 : Fin 5) + 2 = 0 ∧ (4 : Fin 5) + 2 = 1 := by decide
    have hfin3 : (1 : Fin 5) + 3 = 4 ∧ (2 : Fin 5) + 3 = 0 ∧ (3 : Fin 5) + 3 = 1 ∧ (4 : Fin 5) + 3 = 2 := by decide
    have hfin4 : (1 : Fin 5) + 4 = 0 ∧ (2 : Fin 5) + 4 = 1 ∧ (3 : Fin 5) + 4 = 2 ∧ (4 : Fin 5) + 4 = 3 := by decide
    rw [hfin0.1, hfin0.2.1, hfin0.2.2.1, hfin0.2.2.2,
        hfin1.1, hfin1.2.1, hfin1.2.2.1, hfin1.2.2.2,
        hfin2.1, hfin2.2.1, hfin2.2.2.1, hfin2.2.2.2,
        hfin3.1, hfin3.2.1, hfin3.2.2.1, hfin3.2.2.2,
        hfin4.1, hfin4.2.1, hfin4.2.2.1, hfin4.2.2.2]
    ring
  unfold n6L4EvalKeyS4
  rw [n6L4AvgS5Conj_canonS5Conj w (k / 16777216) ((k / 262144) % 64) ((k / 4096) % 64)
      ((k / 64) % 64) (k % 64) hk (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  unfold n6L4AvgS4Conj n6L4AvgS5Conj n6L4EvalKeyRaw
  have hf := h5 (fun a b c d e =>
    n6L4Eval5 a b c d e (k / 16777216) ((k / 262144) % 64) ((k / 4096) % 64) ((k / 64) % 64) (k % 64))
  have hfc := congrArg (starRingEnd ℂ) hf
  simp only [map_add, map_mul, map_ofNat] at hfc
  linear_combination (1 / 2 : ℂ) * hf + (1 / 2 : ℂ) * hfc

/-! ### Part 3: Exact Rational Certificate Data (`triv: 20, V2: 10, V3: 25, V3p: 6`) -/

private def n6L4Dtot : ℤ := 1726645281177600
private def n6L4M_triv : ℤ := 262144
private def n6L4M_V2 : ℤ := 64
private def n6L4M_V3 : ℤ := 1024
private def n6L4M_V3p : ℤ := 1
private def n6L4WtUniq : ℤ := 534013857945657600

private def n6L4SeedTree : N6L4MTree := (.node 218141712 0 (.node 167810130 0 (.node 52728408 0 (.node 35689176 0 (.node 19174041 0 (.node 18911835 0 (.node 2397330 0 (.node 2396889 0 (.node 2396763 0 .leaf .leaf) .leaf) (.node 2663505 0 (.node 2401362 0 .leaf .leaf) .leaf)) (.node 18916434 0 (.node 18912402 0 (.node 18911961 0 .leaf .leaf) .leaf) (.node 19173978 0 .leaf .leaf))) (.node 35684955 0 (.node 19178514 0 (.node 19174482 0 (.node 19174104 0 .leaf .leaf) .leaf) (.node 19440657 0 (.node 19178577 0 .leaf .leaf) .leaf)) (.node 35689050 0 (.node 35685522 0 (.node 35685081 0 .leaf .leaf) .leaf) (.node 35689113 0 .leaf .leaf)))) (.node 52462233 0 (.node 35951697 0 (.node 35693649 0 (.node 35693586 0 (.node 35689554 0 .leaf .leaf) .leaf) (.node 35951634 0 (.node 35951256 0 .leaf .leaf) .leaf)) (.node 52462107 0 (.node 36217872 0 (.node 35955729 0 .leaf .leaf) .leaf) (.node 52462170 0 .leaf .leaf))) (.node 52466328 0 (.node 52462674 0 (.node 52462611 0 (.node 52462296 0 .leaf .leaf) .leaf) (.node 52466265 0 .leaf .leaf)) (.node 52470801 0 (.node 52466769 0 (.node 52466706 0 .leaf .leaf) .leaf) (.node 52474896 0 .leaf .leaf))))) (.node 151290585 0 (.node 69506064 0 (.node 69239826 0 (.node 69239322 0 (.node 52732944 0 (.node 52728849 0 .leaf .leaf) .leaf) (.node 69239448 0 (.node 69239385 0 .leaf .leaf) .leaf)) (.node 69243921 0 (.node 69243480 0 (.node 69239889 0 .leaf .leaf) .leaf) (.node 69248016 0 .leaf .leaf))) (.node 151032411 0 (.node 86017041 0 (.node 86016600 0 (.node 86016537 0 .leaf .leaf) .leaf) (.node 86021136 0 .leaf .leaf)) (.node 151037010 0 (.node 151032978 0 (.node 151032537 0 .leaf .leaf) .leaf) (.node 151290459 0 .leaf .leaf)))) (.node 151561233 0 (.node 151299090 0 (.node 151294617 0 (.node 151294554 0 (.node 151291026 0 .leaf .leaf) .leaf) (.node 151295058 0 (.node 151294680 0 .leaf .leaf) .leaf)) (.node 151557138 0 (.node 151556697 0 (.node 151299153 0 .leaf .leaf) .leaf) (.node 151557201 0 .leaf .leaf))) (.node 167805657 0 (.node 153391761 0 (.node 153391698 0 (.node 151818840 0 .leaf .leaf) .leaf) (.node 167805531 0 .leaf .leaf)) (.node 167809689 0 (.node 167809626 0 (.node 167806098 0 .leaf .leaf) .leaf) (.node 167809752 0 .leaf .leaf)))))) (.node 184844826 0 (.node 169902675 0 (.node 168072273 0 (.node 168067800 0 (.node 168067611 0 (.node 167814225 0 (.node 167814162 0 .leaf .leaf) .leaf) (.node 168067737 0 (.node 168067674 0 .leaf .leaf) .leaf)) (.node 168071832 0 (.node 168071769 0 (.node 168068178 0 .leaf .leaf) .leaf) (.node 168072210 0 .leaf .leaf))) (.node 168333912 0 (.node 168330258 0 (.node 168329817 0 (.node 168076305 0 .leaf .leaf) .leaf) (.node 168330321 0 .leaf .leaf)) (.node 168591897 0 (.node 168338448 0 (.node 168334353 0 .leaf .leaf) .leaf) (.node 168591960 0 .leaf .leaf)))) (.node 184582809 0 (.node 169910928 0 (.node 169906770 0 (.node 169902801 0 (.node 169902738 0 .leaf .leaf) .leaf) (.node 169906896 0 (.node 169906833 0 .leaf .leaf) .leaf)) (.node 184582683 0 (.node 170168976 0 (.node 170168913 0 .leaf .leaf) .leaf) (.node 184582746 0 .leaf .leaf))) (.node 184586904 0 (.node 184583250 0 (.node 184583187 0 (.node 184582872 0 .leaf .leaf) .leaf) (.node 184586841 0 .leaf .leaf)) (.node 184591377 0 (.node 184587345 0 (.node 184587282 0 .leaf .leaf) .leaf) (.node 184595472 0 .leaf .leaf))))) (.node 201359898 0 (.node 185111568 0 (.node 184849425 0 (.node 184845330 0 (.node 184844952 0 (.node 184844889 0 .leaf .leaf) .leaf) (.node 184848984 0 (.node 184845393 0 .leaf .leaf) .leaf)) (.node 185107032 0 (.node 185106969 0 (.node 184853520 0 .leaf .leaf) .leaf) (.node 185107473 0 .leaf .leaf))) (.node 186679953 0 (.node 186679827 0 (.node 185369616 0 (.node 185369112 0 .leaf .leaf) .leaf) (.node 186679890 0 .leaf .leaf)) (.node 186684048 0 (.node 186683985 0 (.node 186680016 0 .leaf .leaf) .leaf) (.node 186946128 0 .leaf .leaf)))) (.node 201626640 0 (.node 201364497 0 (.node 201360402 0 (.node 201360024 0 (.node 201359961 0 .leaf .leaf) .leaf) (.node 201364056 0 (.node 201360465 0 .leaf .leaf) .leaf)) (.node 201622104 0 (.node 201622041 0 (.node 201368592 0 .leaf .leaf) .leaf) (.node 201622545 0 .leaf .leaf))) (.node 203457168 0 (.node 203457042 0 (.node 201884688 0 (.node 201884184 0 .leaf .leaf) .leaf) (.node 203457105 0 .leaf .leaf)) (.node 218137176 0 (.node 218137113 0 (.node 203461200 0 .leaf .leaf) .leaf) (.node 218137617 0 .leaf .leaf))))))) (.node 335577618 0 (.node 318768210 0 (.node 302256666 0 (.node 301994523 0 (.node 234914832 0 (.node 220234257 0 (.node 218399760 0 (.node 218399256 0 .leaf .leaf) .leaf) (.node 234914328 0 (.node 220234320 0 .leaf .leaf) .leaf)) (.node 301990617 0 (.node 301990491 0 (.node 237011472 0 .leaf .leaf) .leaf) (.node 301991058 0 .leaf .leaf))) (.node 301999122 0 (.node 301994712 0 (.node 301994649 0 (.node 301994586 0 .leaf .leaf) .leaf) (.node 301998681 0 (.node 301995090 0 .leaf .leaf) .leaf)) (.node 302027346 0 (.node 302002776 0 (.node 301999185 0 .leaf .leaf) .leaf) (.node 302027409 0 .leaf .leaf)))) (.node 302289489 0 (.node 302260824 0 (.node 302257170 0 (.node 302256792 0 (.node 302256729 0 .leaf .leaf) .leaf) (.node 302260761 0 (.node 302257233 0 .leaf .leaf) .leaf)) (.node 302285394 0 (.node 302264856 0 (.node 302261265 0 .leaf .leaf) .leaf) (.node 302285457 0 .leaf .leaf))) (.node 318767643 0 (.node 302551632 0 (.node 302523408 0 (.node 302289552 0 .leaf .leaf) .leaf) (.node 304386633 0 .leaf .leaf)) (.node 318767832 0 (.node 318767769 0 (.node 318767706 0 .leaf .leaf) .leaf) (.node 318768147 0 .leaf .leaf))))) (.node 319038480 0 (.node 318800403 0 (.node 318775833 0 (.node 318771864 0 (.node 318771801 0 (.node 318771738 0 .leaf .leaf) .leaf) (.node 318772305 0 (.node 318772242 0 .leaf .leaf) .leaf)) (.node 318779928 0 (.node 318776337 0 (.node 318775896 0 .leaf .leaf) .leaf) (.node 318780432 0 .leaf .leaf))) (.node 318804624 0 (.node 318800592 0 (.node 318800529 0 (.node 318800466 0 .leaf .leaf) .leaf) (.node 318804561 0 .leaf .leaf)) (.node 319034385 0 (.node 319033944 0 (.node 319033881 0 .leaf .leaf) .leaf) (.node 319037976 0 .leaf .leaf)))) (.node 335544858 0 (.node 319324752 0 (.node 319062672 0 (.node 319062609 0 (.node 319062546 0 .leaf .leaf) .leaf) (.node 319324689 0 (.node 319066704 0 .leaf .leaf) .leaf)) (.node 320897610 0 (.node 320897547 0 (.node 319586832 0 .leaf .leaf) .leaf) (.node 320901705 0 .leaf .leaf))) (.node 335548953 0 (.node 335545362 0 (.node 335544984 0 (.node 335544921 0 .leaf .leaf) .leaf) (.node 335545425 0 .leaf .leaf)) (.node 335553048 0 (.node 335549457 0 (.node 335549016 0 .leaf .leaf) .leaf) (.node 335553552 0 .leaf .leaf)))))) (.node 469762074 0 (.node 369099792 0 (.node 352322073 0 (.node 335839761 0 (.node 335581776 0 (.node 335577744 0 (.node 335577681 0 .leaf .leaf) .leaf) (.node 335811600 0 (.node 335811096 0 .leaf .leaf) .leaf)) (.node 337674762 0 (.node 336101904 0 (.node 335839824 0 .leaf .leaf) .leaf) (.node 337674825 0 .leaf .leaf))) (.node 352354833 0 (.node 352326168 0 (.node 352322577 0 (.node 352322136 0 .leaf .leaf) .leaf) (.node 352326672 0 .leaf .leaf)) (.node 354451977 0 (.node 352616976 0 (.node 352354896 0 .leaf .leaf) .leaf) (.node 369099288 0 .leaf .leaf)))) (.node 452989458 0 (.node 452985048 0 (.node 452984859 0 (.node 371229192 0 (.node 369132048 0 .leaf .leaf) .leaf) (.node 452984985 0 (.node 452984922 0 .leaf .leaf) .leaf)) (.node 452989017 0 (.node 452985489 0 (.node 452985426 0 .leaf .leaf) .leaf) (.node 452989080 0 .leaf .leaf))) (.node 453251160 0 (.node 452993616 0 (.node 452989584 0 (.node 452989521 0 .leaf .leaf) .leaf) (.node 453022281 0 .leaf .leaf)) (.node 453255696 0 (.node 453251664 0 (.node 453251601 0 .leaf .leaf) .leaf) (.node 453280329 0 .leaf .leaf))))) (.node 486834696 0 (.node 469795401 0 (.node 469766232 0 (.node 469762578 0 (.node 469762200 0 (.node 469762137 0 .leaf .leaf) .leaf) (.node 469762704 0 (.node 469762641 0 .leaf .leaf) .leaf)) (.node 469770768 0 (.node 469766736 0 (.node 469766673 0 .leaf .leaf) .leaf) (.node 469795338 0 .leaf .leaf))) (.node 486539352 0 (.node 470319624 0 (.node 470057481 0 (.node 470028816 0 .leaf .leaf) .leaf) (.node 486539289 0 .leaf .leaf)) (.node 486543888 0 (.node 486539856 0 (.node 486539793 0 .leaf .leaf) .leaf) (.node 486572553 0 .leaf .leaf)))) (.node 620757009 0 (.node 603979920 0 (.node 503349768 0 (.node 503317008 0 (.node 503316504 0 .leaf .leaf) .leaf) (.node 603979857 0 (.node 603979794 0 .leaf .leaf) .leaf)) (.node 603984393 0 (.node 603983952 0 (.node 603980361 0 .leaf .leaf) .leaf) (.node 604246536 0 .leaf .leaf))) (.node 637534728 0 (.node 620761608 0 (.node 620757513 0 (.node 620757072 0 .leaf .leaf) .leaf) (.node 637534224 0 .leaf .leaf)) (.node 771751944 0 (.node 754974792 0 (.node 754974729 0 .leaf .leaf) .leaf) (.node 905969664 0 .leaf .leaf))))))))
private def n6L4RawSeedB42 : N6L4MTree := (.node 270569473 0 (.node 153092680 0 (.node 136323592 0 (.node 134251018 0 (.node 2392648 0 (.node 2134537 0 (.node 2130505 0 (.node 2130442 0 .leaf .leaf) (.node 2130568 0 .leaf .leaf)) (.node 2138632 0 (.node 2134600 0 .leaf .leaf) (.node 2392585 0 .leaf .leaf))) (.node 18907720 0 (.node 2654728 0 (.node 2396680 0 .leaf .leaf) (.node 18907657 0 .leaf .leaf)) (.node 19169800 0 (.node 18911752 0 .leaf .leaf) (.node 35684872 0 .leaf .leaf)))) (.node 134517256 0 (.node 134255176 0 (.node 134251144 0 (.node 134251081 0 .leaf .leaf) (.node 134255113 0 .leaf .leaf)) (.node 134513161 0 (.node 134259208 0 .leaf .leaf) (.node 134513224 0 .leaf .leaf))) (.node 136315528 0 (.node 136315402 0 (.node 134775304 0 .leaf .leaf) (.node 136315465 0 .leaf .leaf)) (.node 136319560 0 (.node 136319497 0 .leaf .leaf) .leaf)))) (.node 136581640 0 (.node 136351816 0 (.node 136348162 0 (.node 136347721 0 (.node 136347658 0 .leaf .leaf) (.node 136347784 0 .leaf .leaf)) (.node 136348288 0 (.node 136348225 0 .leaf .leaf) (.node 136351753 0 .leaf .leaf))) (.node 136356352 0 (.node 136352320 0 (.node 136352257 0 .leaf .leaf) (.node 136355848 0 .leaf .leaf)) (.node 136577608 0 (.node 136577545 0 .leaf .leaf) .leaf))) (.node 136871944 0 (.node 136610368 0 (.node 136609864 0 (.node 136609801 0 .leaf .leaf) (.node 136610305 0 .leaf .leaf)) (.node 136614400 0 (.node 136613896 0 .leaf .leaf) (.node 136839688 0 .leaf .leaf))) (.node 151032328 0 (.node 151028233 0 (.node 136872448 0 .leaf .leaf) (.node 151028296 0 .leaf .leaf)) (.node 153092617 0 (.node 151290376 0 .leaf .leaf) .leaf))))) (.node 268472896 0 (.node 268435978 0 (.node 153354760 0 (.node 153125377 0 (.node 153124873 0 (.node 153096712 0 .leaf .leaf) (.node 153124936 0 .leaf .leaf)) (.node 153128968 0 (.node 153125440 0 .leaf .leaf) (.node 153129472 0 .leaf .leaf))) (.node 169869832 0 (.node 153387520 0 (.node 153387016 0 .leaf .leaf) (.node 167805448 0 .leaf .leaf)) (.node 169902592 0 (.node 169902088 0 .leaf .leaf) .leaf))) (.node 268468360 0 (.node 268440136 0 (.node 268436104 0 (.node 268436041 0 .leaf .leaf) (.node 268440073 0 .leaf .leaf)) (.node 268468234 0 (.node 268444168 0 .leaf .leaf) (.node 268468297 0 .leaf .leaf))) (.node 268472329 0 (.node 268468801 0 (.node 268468738 0 .leaf .leaf) (.node 268468864 0 .leaf .leaf)) (.node 268472833 0 (.node 268472392 0 .leaf .leaf) .leaf)))) (.node 270532618 0 (.node 268730881 0 (.node 268698184 0 (.node 268476928 0 (.node 268476424 0 .leaf .leaf) (.node 268698121 0 .leaf .leaf)) (.node 268730377 0 (.node 268702216 0 .leaf .leaf) (.node 268730440 0 .leaf .leaf))) (.node 268960264 0 (.node 268734472 0 (.node 268730944 0 .leaf .leaf) (.node 268734976 0 .leaf .leaf)) (.node 268993024 0 (.node 268992520 0 .leaf .leaf) .leaf))) (.node 270537217 0 (.node 270533185 0 (.node 270532744 0 (.node 270532681 0 .leaf .leaf) (.node 270533122 0 .leaf .leaf)) (.node 270536713 0 (.node 270533248 0 .leaf .leaf) (.node 270536776 0 .leaf .leaf))) (.node 270565378 0 (.node 270540808 0 (.node 270537280 0 .leaf .leaf) (.node 270541312 0 .leaf .leaf)) (.node 270565504 0 (.node 270565441 0 .leaf .leaf) .leaf)))))) (.node 402690049 0 (.node 287310400 0 (.node 285213193 0 (.node 270799360 0 (.node 270794824 0 (.node 270573568 0 (.node 270569536 0 .leaf .leaf) (.node 270794761 0 .leaf .leaf)) (.node 270795328 0 (.node 270795265 0 .leaf .leaf) (.node 270798856 0 .leaf .leaf))) (.node 271056904 0 (.node 270827584 0 (.node 270827521 0 .leaf .leaf) (.node 270831616 0 .leaf .leaf)) (.node 271089664 0 (.node 271057408 0 .leaf .leaf) .leaf))) (.node 285250048 0 (.node 285245512 0 (.node 285217288 0 (.node 285213256 0 .leaf .leaf) (.node 285245449 0 .leaf .leaf)) (.node 285246016 0 (.node 285245953 0 .leaf .leaf) (.node 285249544 0 .leaf .leaf))) (.node 287309833 0 (.node 285507592 0 (.node 285475336 0 .leaf .leaf) (.node 285508096 0 .leaf .leaf)) (.node 287310337 0 (.node 287309896 0 .leaf .leaf) .leaf)))) (.node 402653194 0 (.node 287604736 0 (.node 287342656 0 (.node 287314432 0 (.node 287313928 0 .leaf .leaf) (.node 287342593 0 .leaf .leaf)) (.node 287571976 0 (.node 287346688 0 .leaf .leaf) (.node 287572480 0 .leaf .leaf))) (.node 304087048 0 (.node 302022664 0 (.node 301990408 0 .leaf .leaf) (.node 302023168 0 .leaf .leaf)) (.node 304119808 0 (.node 304087552 0 .leaf .leaf) .leaf))) (.node 402657793 0 (.node 402653761 0 (.node 402653320 0 (.node 402653257 0 .leaf .leaf) (.node 402653698 0 .leaf .leaf)) (.node 402657289 0 (.node 402653824 0 .leaf .leaf) (.node 402657352 0 .leaf .leaf))) (.node 402685954 0 (.node 402661384 0 (.node 402657856 0 .leaf .leaf) (.node 402661888 0 .leaf .leaf)) (.node 402686080 0 (.node 402686017 0 .leaf .leaf) .leaf))))) (.node 419435008 0 (.node 404750338 0 (.node 402919936 0 (.node 402915400 0 (.node 402694144 0 (.node 402690112 0 .leaf .leaf) (.node 402915337 0 .leaf .leaf)) (.node 402915904 0 (.node 402915841 0 .leaf .leaf) (.node 402919432 0 .leaf .leaf))) (.node 403177480 0 (.node 402948160 0 (.node 402948097 0 .leaf .leaf) (.node 402952192 0 .leaf .leaf)) (.node 403210240 0 (.node 403177984 0 .leaf .leaf) .leaf))) (.node 405016576 0 (.node 404754496 0 (.node 404750464 0 (.node 404750401 0 .leaf .leaf) (.node 404754433 0 .leaf .leaf)) (.node 405012481 0 (.node 404758528 0 .leaf .leaf) (.node 405012544 0 .leaf .leaf))) (.node 419430913 0 (.node 419430409 0 (.node 405274624 0 .leaf .leaf) (.node 419430472 0 .leaf .leaf)) (.node 419434504 0 (.node 419430976 0 .leaf .leaf) .leaf)))) (.node 536870914 0 (.node 421527616 0 (.node 419692552 0 (.node 419463232 0 (.node 419463169 0 .leaf .leaf) (.node 419467264 0 .leaf .leaf)) (.node 419725312 0 (.node 419693056 0 .leaf .leaf) (.node 421527553 0 .leaf .leaf))) (.node 436208128 0 (.node 421789696 0 (.node 421531648 0 .leaf .leaf) (.node 436207624 0 .leaf .leaf)) (.node 438304768 0 (.node 436240384 0 .leaf .leaf) .leaf))) (.node 537137152 0 (.node 536875072 0 (.node 536871040 0 (.node 536870977 0 .leaf .leaf) (.node 536875009 0 .leaf .leaf)) (.node 537133057 0 (.node 536879104 0 .leaf .leaf) (.node 537133120 0 .leaf .leaf))) (.node 553652224 0 (.node 553648129 0 (.node 537395200 0 .leaf .leaf) (.node 553648192 0 .leaf .leaf)) (.node 570425344 0 (.node 553910272 0 .leaf .leaf) .leaf)))))))
private def n6L4RawSeedConj : N6L4MTree := (.node 50364488 0 (.node 33587777 0 (.node 17076800 0 (.node 16846913 0 (.node 2363969 0 (.node 299081 0 (.node 266825 0 (.node 266321 0 .leaf .leaf) (.node 267329 0 .leaf .leaf)) (.node 331841 0 (.node 299585 0 .leaf .leaf) (.node 2363465 0 .leaf .leaf))) (.node 16781897 0 (.node 4460609 0 (.node 2396225 0 .leaf .leaf) (.node 16781393 0 .leaf .leaf)) (.node 16814153 0 (.node 16782401 0 .leaf .leaf) (.node 16814657 0 .leaf .leaf)))) (.node 17044481 0 (.node 17043473 0 (.node 17039945 0 (.node 17039441 0 .leaf .leaf) (.node 17040449 0 .leaf .leaf)) (.node 17043977 0 (.node 17043536 0 .leaf .leaf) (.node 17044040 0 .leaf .leaf))) (.node 17076233 0 (.node 17072201 0 (.node 17044544 0 .leaf .leaf) (.node 17072705 0 .leaf .leaf)) (.node 17076737 0 (.node 17076296 0 .leaf .leaf) .leaf)))) (.node 19173440 0 (.node 19137089 0 (.node 18878537 0 (.node 17108993 0 (.node 17104961 0 .leaf .leaf) (.node 17109056 0 .leaf .leaf)) (.node 18911297 0 (.node 18879041 0 .leaf .leaf) (.node 19136585 0 .leaf .leaf))) (.node 19141184 0 (.node 19140680 0 (.node 19140617 0 .leaf .leaf) (.node 19141121 0 .leaf .leaf)) (.node 19173377 0 (.node 19169345 0 .leaf .leaf) .leaf))) (.node 33558545 0 (.node 21237824 0 (.node 21233729 0 (.node 20975681 0 .leaf .leaf) (.node 21237761 0 .leaf .leaf)) (.node 33555017 0 (.node 33554513 0 .leaf .leaf) (.node 33555521 0 .leaf .leaf))) (.node 33559553 0 (.node 33559049 0 (.node 33558608 0 .leaf .leaf) (.node 33559112 0 .leaf .leaf)) (.node 33587273 0 (.node 33559616 0 .leaf .leaf) .leaf))))) (.node 35656193 0 (.node 33821192 0 (.node 33816593 0 (.node 33591872 0 (.node 33591368 0 (.node 33591305 0 .leaf .leaf) (.node 33591809 0 .leaf .leaf)) (.node 33624065 0 (.node 33620033 0 .leaf .leaf) (.node 33624128 0 .leaf .leaf))) (.node 33817601 0 (.node 33817097 0 (.node 33816656 0 .leaf .leaf) (.node 33817160 0 .leaf .leaf)) (.node 33820688 0 (.node 33817664 0 .leaf .leaf) .leaf))) (.node 33882113 0 (.node 33849857 0 (.node 33849353 0 (.node 33821696 0 .leaf .leaf) (.node 33849416 0 .leaf .leaf)) (.node 33853448 0 (.node 33849920 0 .leaf .leaf) (.node 33853952 0 .leaf .leaf))) (.node 35652161 0 (.node 33886208 0 (.node 33882176 0 .leaf .leaf) (.node 35651657 0 .leaf .leaf)) (.node 35655752 0 (.node 35655689 0 .leaf .leaf) .leaf)))) (.node 37752833 0 (.node 35914304 0 (.node 35688512 0 (.node 35684417 0 (.node 35656256 0 .leaf .leaf) (.node 35688449 0 .leaf .leaf)) (.node 35913800 0 (.node 35913737 0 .leaf .leaf) (.node 35914241 0 .leaf .leaf))) (.node 35946560 0 (.node 35918336 0 (.node 35917832 0 .leaf .leaf) (.node 35946497 0 .leaf .leaf)) (.node 37748801 0 (.node 35950592 0 .leaf .leaf) .leaf))) (.node 50332232 0 (.node 38014976 0 (.node 38010881 0 (.node 37752896 0 .leaf .leaf) (.node 38010944 0 .leaf .leaf)) (.node 50331728 0 (.node 50331665 0 .leaf .leaf) (.node 50332169 0 .leaf .leaf))) (.node 50336264 0 (.node 50332736 0 (.node 50332673 0 .leaf .leaf) (.node 50335760 0 .leaf .leaf)) (.node 50364425 0 (.node 50336768 0 .leaf .leaf) .leaf)))))) (.node 167772233 0 (.node 67108880 0 (.node 52428872 0 (.node 50593808 0 (.node 50369024 0 (.node 50364992 0 (.node 50364929 0 .leaf .leaf) (.node 50368520 0 .leaf .leaf)) (.node 50397248 0 (.node 50397185 0 .leaf .leaf) (.node 50401280 0 .leaf .leaf))) (.node 50627072 0 (.node 50594816 0 (.node 50594312 0 .leaf .leaf) (.node 50626568 0 .leaf .leaf)) (.node 52428809 0 (.node 50659328 0 .leaf .leaf) .leaf))) (.node 52690952 0 (.node 52433408 0 (.node 52429376 0 (.node 52429313 0 .leaf .leaf) (.node 52432904 0 .leaf .leaf)) (.node 52461632 0 (.node 52461569 0 .leaf .leaf) (.node 52465664 0 .leaf .leaf))) (.node 54526016 0 (.node 52723712 0 (.node 52691456 0 .leaf .leaf) (.node 54525953 0 .leaf .leaf)) (.node 54788096 0 (.node 54530048 0 .leaf .leaf) .leaf)))) (.node 150999617 0 (.node 69238784 0 (.node 67142144 0 (.node 67109888 0 (.node 67109384 0 .leaf .leaf) (.node 67141640 0 .leaf .leaf)) (.node 69206024 0 (.node 67174400 0 .leaf .leaf) (.node 69206528 0 .leaf .leaf))) (.node 134516801 0 (.node 134484041 0 (.node 71303168 0 .leaf .leaf) (.node 134484545 0 .leaf .leaf)) (.node 150999113 0 (.node 136581185 0 .leaf .leaf) .leaf))) (.node 151289921 0 (.node 151261193 0 (.node 151257161 0 (.node 151031873 0 .leaf .leaf) (.node 151257665 0 .leaf .leaf)) (.node 151261697 0 (.node 151261256 0 .leaf .leaf) (.node 151261760 0 .leaf .leaf))) (.node 153354305 0 (.node 151294016 0 (.node 151293953 0 .leaf .leaf) (.node 153096257 0 .leaf .leaf)) (.node 153358400 0 (.node 153358337 0 .leaf .leaf) .leaf))))) (.node 184582145 0 (.node 168067073 0 (.node 167809088 0 (.node 167776769 0 (.node 167776265 0 (.node 167772737 0 .leaf .leaf) (.node 167776328 0 .leaf .leaf)) (.node 167804993 0 (.node 167776832 0 .leaf .leaf) (.node 167809025 0 .leaf .leaf))) (.node 168034880 0 (.node 168034376 0 (.node 168034313 0 .leaf .leaf) (.node 168034817 0 .leaf .leaf)) (.node 168038912 0 (.node 168038408 0 .leaf .leaf) .leaf))) (.node 170135552 0 (.node 169873409 0 (.node 168071168 0 (.node 168067136 0 .leaf .leaf) (.node 169869377 0 .leaf .leaf)) (.node 170131457 0 (.node 169873472 0 .leaf .leaf) (.node 170131520 0 .leaf .leaf))) (.node 184549952 0 (.node 184549448 0 (.node 184549385 0 .leaf .leaf) (.node 184549889 0 .leaf .leaf)) (.node 184553984 0 (.node 184553480 0 .leaf .leaf) .leaf)))) (.node 285216833 0 (.node 186650624 0 (.node 184812032 0 (.node 184586240 0 (.node 184582208 0 .leaf .leaf) (.node 184811528 0 .leaf .leaf)) (.node 186646529 0 (.node 184844288 0 .leaf .leaf) (.node 186646592 0 .leaf .leaf))) (.node 201359360 0 (.node 201326600 0 (.node 186908672 0 .leaf .leaf) (.node 201327104 0 .leaf .leaf)) (.node 268701761 0 (.node 203423744 0 .leaf .leaf) .leaf))) (.node 302252096 0 (.node 301989953 0 (.node 285478913 0 (.node 285474881 0 .leaf .leaf) (.node 285478976 0 .leaf .leaf)) (.node 301994048 0 (.node 301993985 0 .leaf .leaf) (.node 302252033 0 .leaf .leaf))) (.node 318771200 0 (.node 318767105 0 (.node 302256128 0 .leaf .leaf) (.node 318767168 0 .leaf .leaf)) (.node 335544320 0 (.node 319029248 0 .leaf .leaf) .leaf)))))))
private def n6L4SeedS5 : N6L4MTree := (.node 4752 0 (.node 657 0 (.node 153 0 (.node 90 0 (.node 27 0 .leaf .leaf) .leaf) (.node 594 0 (.node 216 0 .leaf .leaf) .leaf)) (.node 4626 0 (.node 4248 0 (.node 4185 0 .leaf .leaf) .leaf) (.node 4689 0 .leaf .leaf))) (.node 266832 0 (.node 266328 0 (.node 37449 0 (.node 8784 0 .leaf .leaf) .leaf) (.node 266769 0 .leaf .leaf)) (.node 17043984 0 (.node 295497 0 (.node 270864 0 .leaf .leaf) .leaf) (.node 17072649 0 .leaf .leaf))))

private def n6L4PolyS2 : List N6L4Tag := [(0, 0, 0, 0, 18, 1), (0, 0, 0, 9, 9, 2), (0, 0, 0, 18, 0, 1), (0, 0, 9, 0, 9, 2), (0, 0, 9, 9, 0, 2), (0, 0, 18, 0, 0, 1), (0, 9, 0, 0, 9, 2), (0, 9, 0, 9, 0, 2), (0, 9, 9, 0, 0, 2), (0, 18, 0, 0, 0, 1), (9, 0, 0, 0, 9, 2), (9, 0, 0, 9, 0, 2), (9, 0, 9, 0, 0, 2), (9, 9, 0, 0, 0, 2), (18, 0, 0, 0, 0, 1)]
private def n6L4PolyS2c : List N6L4Tag := [(0, 0, 0, 0, 18, 4), (0, 0, 0, 9, 9, 12), (9, 0, 0, 0, 9, 8), (18, 0, 0, 0, 0, 1)]
private def n6L4PolyP6 : List N6L4Tag := [(0, 8, 8, 8, 8, 2), (8, 0, 8, 8, 8, -3), (8, 8, 0, 8, 8, -3), (8, 8, 8, 0, 8, -3), (8, 8, 8, 8, 0, -3), (16, 0, 0, 8, 8, 5), (16, 0, 8, 0, 8, 5), (16, 0, 8, 8, 0, 5), (16, 8, 0, 0, 8, 5), (16, 8, 0, 8, 0, 5), (16, 8, 8, 0, 0, 5), (24, 0, 0, 0, 8, -10), (24, 0, 0, 8, 0, -10), (24, 0, 8, 0, 0, -10), (24, 8, 0, 0, 0, -10), (32, 0, 0, 0, 0, 30)]
private def n6L4PolyP6b : List N6L4Tag := [(0, 1, 1, 1, 1, 2), (1, 0, 1, 1, 1, -3), (1, 1, 0, 1, 1, -3), (1, 1, 1, 0, 1, -3), (1, 1, 1, 1, 0, -3), (2, 0, 0, 1, 1, 5), (2, 0, 1, 0, 1, 5), (2, 0, 1, 1, 0, 5), (2, 1, 0, 0, 1, 5), (2, 1, 0, 1, 0, 5), (2, 1, 1, 0, 0, 5), (3, 0, 0, 0, 1, -10), (3, 0, 0, 1, 0, -10), (3, 0, 1, 0, 0, -10), (3, 1, 0, 0, 0, -10), (4, 0, 0, 0, 0, 30)]
private def n6L4PremOrbs : List (ℕ × ℤ) := [(452984859, -384432241337222400), (452984922, 261215786495462400), (452984985, 848160536713459200), (452985048, -60054881185958400), (452985426, -8436065097843532800), (452985489, 574541217311846400), (452989017, -446467953535027200), (452989080, -138563283814502400), (452989458, 2563744496558515200), (452989521, 12186106753441328640), (452989584, -3435071645299080960), (452993616, 139939204272940800), (453022281, -8691878387783001600), (453251160, -73490339780121600), (453251601, -1376487013921286400), (453251664, -40077812440419840), (453255696, 339390966876439680), (453280329, 1962572425345975680), (469762074, -184751045086003200), (469762137, -472669145722368000), (469762200, 325958254487308800), (469762578, 6147450735307660800), (469762641, -3316704938420739840), (469762704, 1707293253155708160), (469766232, 563436729847272960), (469766673, -2537784540237744000), (469766736, -1712964726267471360), (469770768, 2051149424913947520), (469795338, -6407854898870194560), (469795401, 15559003063790075520), (470028816, -299455070195635200), (470057481, -3700845059960160000), (470319624, -1093937700956083200), (486539289, 155398075305984000), (486539352, -287486439316070400), (486539793, 4518199039521484800), (486539856, 2939613591204864000), (486543888, -2390540391790387200), (486572553, -6194435902227417600), (486834696, 1393392771151718400), (503316504, 60054881185958400), (503317008, 100091468643264000), (503349768, -489946390067151360), (603979794, -1177140420442828800), (603979857, -3037279674187987200), (603979920, -3079552795477804800), (603980361, 10763852725196121600), (603983952, 7947478440935308800), (603984393, -17521575489136051200), (604246536, 3700845059960160000), (620757009, -574541217311846400), (620757072, -2790420647378112000), (620757513, -5832122140832601600), (620761608, 10322126453029224960), (637534224, -1003558612019443200), (637534728, 919137099257395200), (754974729, 15138470418054681600), (754974792, -8711195231866176000), (771751944, -76464741409459200), (905969664, 1420419410043782400)]

private def n6L4GroupTriv : List (Equiv.Perm (Fin 4) × ℤ) := [
  (n6L4MkPerm 0 1 2 3 0 1 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 1 3 2 0 1 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 2 1 3 0 2 1 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 2 3 1 0 3 1 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 3 1 2 0 2 3 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 3 2 1 0 3 2 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 0 2 3 1 0 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 0 3 2 1 0 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 2 0 3 2 0 1 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 2 3 0 3 0 1 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 3 0 2 2 0 3 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 3 2 0 3 0 2 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 0 1 3 1 2 0 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 0 3 1 1 3 0 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 1 0 3 2 1 0 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 1 3 0 3 1 0 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 3 0 1 2 3 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 3 1 0 3 2 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 0 1 2 1 2 3 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 0 2 1 1 3 2 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 1 0 2 2 1 3 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 1 2 0 3 1 2 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 2 0 1 2 3 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 2 1 0 3 2 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1)
]
private def n6L4Group_V2 : List (Equiv.Perm (Fin 4) × ℤ) := [
  (n6L4MkPerm 0 1 2 3 0 1 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 1 3 2 0 1 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 1 0 2 3 1 0 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 1 0 3 2 1 0 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 3 0 1 2 3 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 3 1 0 3 2 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 3 2 0 1 2 3 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 3 2 1 0 3 2 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1)
]
private def n6L4Group_V3 : List (Equiv.Perm (Fin 4) × ℤ) := [
  (n6L4MkPerm 0 1 2 3 0 1 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 1 3 2 0 1 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 0 2 3 1 0 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 1 0 3 2 1 0 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 3 0 1 2 3 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 2 3 1 0 3 2 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 3 2 0 1 2 3 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 3 2 1 0 3 2 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1)
]
private def n6L4Group_V3p : List (Equiv.Perm (Fin 4) × ℤ) := [
  (n6L4MkPerm 0 1 2 3 0 1 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 0 1 3 2 0 1 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 1 0 2 3 1 0 2 3 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 1 0 3 2 1 0 3 2 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 2 3 0 1 2 3 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1),
  (n6L4MkPerm 2 3 1 0 3 2 0 1 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 2 0 1 2 3 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, 1),
  (n6L4MkPerm 3 2 1 0 3 2 1 0 ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, -1)
]

private def n6L4V_triv_0 : List N6L4Tag := [(2, 8, 8, 8, 8, 1), (34, 0, 0, 0, 0, -1)]
private def n6L4Vc_triv_0 : List N6L4Tag := [(2, 8, 8, 8, 8, 1), (34, 0, 0, 0, 0, -1)]
private def n6L4U_triv_0 : List N6L4Tag := [(0, 1, 1, 9, 9, 16059916797786624), (0, 1, 9, 1, 9, 16059916797786624), (0, 1, 9, 9, 1, 16059916797786624), (0, 9, 1, 1, 9, 16059916797786624), (0, 9, 1, 9, 1, 16059916797786624), (0, 9, 9, 1, 1, 16059916797786624), (8, 1, 1, 1, 9, 17569823817510720), (8, 1, 1, 9, 1, 17569823817510720), (8, 1, 9, 1, 1, 17569823817510720), (8, 9, 1, 1, 1, 17569823817510720), (16, 1, 1, 1, 1, 450654418387353600), (1, 0, 1, 9, 9, -24089875196679936), (1, 0, 9, 1, 9, -24089875196679936), (1, 0, 9, 9, 1, -24089875196679936), (1, 8, 1, 1, 9, -24089875196679936), (1, 8, 1, 9, 1, -24089875196679936), (1, 8, 9, 1, 1, -24089875196679936), (9, 0, 1, 1, 9, -26354735726266080), (9, 0, 1, 9, 1, -26354735726266080), (9, 0, 9, 1, 1, -26354735726266080), (9, 8, 1, 1, 1, 18129775452364800), (17, 0, 1, 1, 1, -551231506015948800), (1, 1, 0, 9, 9, -24089875196679936), (1, 1, 8, 1, 9, -24089875196679936), (1, 1, 8, 9, 1, -24089875196679936), (1, 9, 0, 1, 9, -24089875196679936), (1, 9, 0, 9, 1, -24089875196679936), (1, 9, 8, 1, 1, -24089875196679936), (9, 1, 0, 1, 9, -26354735726266080), (9, 1, 0, 9, 1, -26354735726266080), (9, 1, 8, 1, 1, 18129775452364800), (9, 9, 0, 1, 1, -26354735726266080), (17, 1, 0, 1, 1, -551231506015948800), (1, 1, 1, 8, 9, -24089875196679936), (1, 1, 9, 0, 9, -24089875196679936), (1, 1, 9, 8, 1, -24089875196679936), (1, 9, 1, 0, 9, -24089875196679936), (1, 9, 1, 8, 1, -24089875196679936), (1, 9, 9, 0, 1, -24089875196679936), (9, 1, 1, 0, 9, -26354735726266080), (9, 1, 1, 8, 1, 18129775452364800), (9, 1, 9, 0, 1, -26354735726266080), (9, 9, 1, 0, 1, -26354735726266080), (17, 1, 1, 0, 1, -551231506015948800), (1, 1, 1, 9, 8, -24089875196679936), (1, 1, 9, 1, 8, -24089875196679936), (1, 1, 9, 9, 0, -24089875196679936), (1, 9, 1, 1, 8, -24089875196679936), (1, 9, 1, 9, 0, -24089875196679936), (1, 9, 9, 1, 0, -24089875196679936), (9, 1, 1, 1, 8, 18129775452364800), (9, 1, 1, 9, 0, -26354735726266080), (9, 1, 9, 1, 0, -26354735726266080), (9, 9, 1, 1, 0, -26354735726266080), (17, 1, 1, 1, 0, -551231506015948800), (2, 0, 0, 9, 9, 40149791994466560), (2, 0, 8, 1, 9, 40149791994466560), (2, 0, 8, 9, 1, 40149791994466560), (2, 8, 0, 1, 9, 40149791994466560), (2, 8, 0, 9, 1, 40149791994466560), (2, 8, 8, 1, 1, -14001481279968000), (10, 0, 0, 1, 9, 26007594547737600), (10, 0, 0, 9, 1, 26007594547737600), (10, 0, 8, 1, 1, 64209621393792000), (10, 8, 0, 1, 1, 64209621393792000), (18, 0, 0, 1, 1, 568713789487872000), (2, 0, 1, 8, 9, 40149791994466560), (2, 0, 9, 0, 9, 40149791994466560), (2, 0, 9, 8, 1, 40149791994466560), (2, 8, 1, 0, 9, 40149791994466560), (2, 8, 1, 8, 1, -14001481279968000), (2, 8, 9, 0, 1, 40149791994466560), (10, 0, 1, 0, 9, 26007594547737600), (10, 0, 1, 8, 1, 64209621393792000), (10, 0, 9, 0, 1, 26007594547737600), (10, 8, 1, 0, 1, 64209621393792000), (18, 0, 1, 0, 1, 568713789487872000), (2, 0, 1, 9, 8, 40149791994466560), (2, 0, 9, 1, 8, 40149791994466560), (2, 0, 9, 9, 0, 40149791994466560), (2, 8, 1, 1, 8, -14001481279968000), (2, 8, 1, 9, 0, 40149791994466560), (2, 8, 9, 1, 0, 40149791994466560), (10, 0, 1, 1, 8, 64209621393792000), (10, 0, 1, 9, 0, 26007594547737600), (10, 0, 9, 1, 0, 26007594547737600), (10, 8, 1, 1, 0, 64209621393792000), (18, 0, 1, 1, 0, 568713789487872000), (2, 1, 0, 8, 9, 40149791994466560), (2, 1, 8, 0, 9, 40149791994466560), (2, 1, 8, 8, 1, -14001481279968000), (2, 9, 0, 0, 9, 40149791994466560), (2, 9, 0, 8, 1, 40149791994466560), (2, 9, 8, 0, 1, 40149791994466560), (10, 1, 0, 0, 9, 26007594547737600), (10, 1, 0, 8, 1, 64209621393792000), (10, 1, 8, 0, 1, 64209621393792000), (10, 9, 0, 0, 1, 26007594547737600), (18, 1, 0, 0, 1, 568713789487872000), (2, 1, 0, 9, 8, 40149791994466560), (2, 1, 8, 1, 8, -14001481279968000), (2, 1, 8, 9, 0, 40149791994466560), (2, 9, 0, 1, 8, 40149791994466560), (2, 9, 0, 9, 0, 40149791994466560), (2, 9, 8, 1, 0, 40149791994466560), (10, 1, 0, 1, 8, 64209621393792000), (10, 1, 0, 9, 0, 26007594547737600), (10, 1, 8, 1, 0, 64209621393792000), (10, 9, 0, 1, 0, 26007594547737600), (18, 1, 0, 1, 0, 568713789487872000), (2, 1, 1, 8, 8, -14001481279968000), (2, 1, 9, 0, 8, 40149791994466560), (2, 1, 9, 8, 0, 40149791994466560), (2, 9, 1, 0, 8, 40149791994466560), (2, 9, 1, 8, 0, 40149791994466560), (2, 9, 9, 0, 0, 40149791994466560), (10, 1, 1, 0, 8, 64209621393792000), (10, 1, 1, 8, 0, 64209621393792000), (10, 1, 9, 0, 0, 26007594547737600), (10, 9, 1, 0, 0, 26007594547737600), (18, 1, 1, 0, 0, 568713789487872000), (3, 0, 0, 0, 17, 12949839608832000), (3, 0, 0, 8, 9, -3129544572134400), (3, 0, 0, 16, 1, -899294417280000), (3, 0, 8, 0, 9, -3129544572134400), (3, 0, 8, 8, 1, 15249017864640000), (3, 0, 16, 0, 1, -899294417280000), (3, 8, 0, 0, 9, -3129544572134400), (3, 8, 0, 8, 1, 15249017864640000), (3, 8, 8, 0, 1, 15249017864640000), (3, 16, 0, 0, 1, -899294417280000), (11, 0, 0, 0, 9, 34101244303257600), (11, 0, 0, 8, 1, -218852289389260800), (11, 0, 8, 0, 1, -218852289389260800), (11, 8, 0, 0, 1, -218852289389260800), (19, 0, 0, 0, 1, -488208953252966400), (3, 0, 0, 1, 16, -899294417280000), (3, 0, 0, 9, 8, -3129544572134400), (3, 0, 0, 17, 0, 12949839608832000), (3, 0, 8, 1, 8, 15249017864640000), (3, 0, 8, 9, 0, -3129544572134400), (3, 0, 16, 1, 0, -899294417280000), (3, 8, 0, 1, 8, 15249017864640000), (3, 8, 0, 9, 0, -3129544572134400), (3, 8, 8, 1, 0, 15249017864640000), (3, 16, 0, 1, 0, -899294417280000), (11, 0, 0, 1, 8, -218852289389260800), (11, 0, 0, 9, 0, 34101244303257600), (11, 0, 8, 1, 0, -218852289389260800), (11, 8, 0, 1, 0, -218852289389260800), (19, 0, 0, 1, 0, -488208953252966400), (3, 0, 1, 0, 16, -899294417280000), (3, 0, 1, 8, 8, 15249017864640000), (3, 0, 1, 16, 0, -899294417280000), (3, 0, 9, 0, 8, -3129544572134400), (3, 0, 9, 8, 0, -3129544572134400), (3, 0, 17, 0, 0, 12949839608832000), (3, 8, 1, 0, 8, 15249017864640000), (3, 8, 1, 8, 0, 15249017864640000), (3, 8, 9, 0, 0, -3129544572134400), (3, 16, 1, 0, 0, -899294417280000), (11, 0, 1, 0, 8, -218852289389260800), (11, 0, 1, 8, 0, -218852289389260800), (11, 0, 9, 0, 0, 34101244303257600), (11, 8, 1, 0, 0, -218852289389260800), (19, 0, 1, 0, 0, -488208953252966400), (3, 1, 0, 0, 16, -899294417280000), (3, 1, 0, 8, 8, 15249017864640000), (3, 1, 0, 16, 0, -899294417280000), (3, 1, 8, 0, 8, 15249017864640000), (3, 1, 8, 8, 0, 15249017864640000), (3, 1, 16, 0, 0, -899294417280000), (3, 9, 0, 0, 8, -3129544572134400), (3, 9, 0, 8, 0, -3129544572134400), (3, 9, 8, 0, 0, -3129544572134400), (3, 17, 0, 0, 0, 12949839608832000), (11, 1, 0, 0, 8, -218852289389260800), (11, 1, 0, 8, 0, -218852289389260800), (11, 1, 8, 0, 0, -218852289389260800), (11, 9, 0, 0, 0, 34101244303257600), (19, 1, 0, 0, 0, -488208953252966400), (12, 0, 0, 0, 8, 185182706406297600), (12, 0, 0, 8, 0, 185182706406297600), (12, 0, 8, 0, 0, 185182706406297600), (12, 8, 0, 0, 0, 185182706406297600), (20, 0, 0, 0, 0, 309639318772694400)]
private def n6L4V_triv_1 : List N6L4Tag := [(10, 0, 8, 8, 8, 1), (10, 8, 0, 8, 8, 1), (10, 8, 8, 0, 8, 1), (10, 8, 8, 8, 0, 1), (34, 0, 0, 0, 0, -4)]
private def n6L4Vc_triv_1 : List N6L4Tag := [(10, 0, 8, 8, 8, 4), (34, 0, 0, 0, 0, -4)]
private def n6L4U_triv_1 : List N6L4Tag := [(0, 1, 1, 1, 17, 8147607420556800), (0, 1, 1, 9, 9, -36315936664693056), (0, 1, 1, 17, 1, 8147607420556800), (0, 1, 9, 1, 9, -36315936664693056), (0, 1, 9, 9, 1, -36315936664693056), (0, 1, 17, 1, 1, 8147607420556800), (0, 9, 1, 1, 9, -36315936664693056), (0, 9, 1, 9, 1, -36315936664693056), (0, 9, 9, 1, 1, -36315936664693056), (0, 17, 1, 1, 1, 8147607420556800), (8, 1, 1, 1, 9, -20908595201760000), (8, 1, 1, 9, 1, -20908595201760000), (8, 1, 9, 1, 1, -20908595201760000), (8, 9, 1, 1, 1, -20908595201760000), (16, 1, 1, 1, 1, -551231506015948800), (1, 0, 1, 1, 17, -12221411130835200), (1, 0, 1, 9, 9, 54473904997039584), (1, 0, 1, 17, 1, -12221411130835200), (1, 0, 9, 1, 9, 54473904997039584), (1, 0, 9, 9, 1, 54473904997039584), (1, 0, 17, 1, 1, -12221411130835200), (1, 8, 1, 1, 9, 54473904997039584), (1, 8, 1, 9, 1, 54473904997039584), (1, 8, 9, 1, 1, 54473904997039584), (1, 16, 1, 1, 1, -12221411130835200), (9, 0, 1, 1, 9, 31362892802640000), (9, 0, 1, 9, 1, 31362892802640000), (9, 0, 9, 1, 1, 31362892802640000), (9, 8, 1, 1, 1, -40144502787379200), (17, 0, 1, 1, 1, 793933083351475200), (1, 1, 0, 1, 17, -12221411130835200), (1, 1, 0, 9, 9, 54473904997039584), (1, 1, 0, 17, 1, -12221411130835200), (1, 1, 8, 1, 9, 54473904997039584), (1, 1, 8, 9, 1, 54473904997039584), (1, 1, 16, 1, 1, -12221411130835200), (1, 9, 0, 1, 9, 54473904997039584), (1, 9, 0, 9, 1, 54473904997039584), (1, 9, 8, 1, 1, 54473904997039584), (1, 17, 0, 1, 1, -12221411130835200), (9, 1, 0, 1, 9, 31362892802640000), (9, 1, 0, 9, 1, 31362892802640000), (9, 1, 8, 1, 1, -40144502787379200), (9, 9, 0, 1, 1, 31362892802640000), (17, 1, 0, 1, 1, 793933083351475200), (1, 1, 1, 0, 17, -12221411130835200), (1, 1, 1, 8, 9, 54473904997039584), (1, 1, 1, 16, 1, -12221411130835200), (1, 1, 9, 0, 9, 54473904997039584), (1, 1, 9, 8, 1, 54473904997039584), (1, 1, 17, 0, 1, -12221411130835200), (1, 9, 1, 0, 9, 54473904997039584), (1, 9, 1, 8, 1, 54473904997039584), (1, 9, 9, 0, 1, 54473904997039584), (1, 17, 1, 0, 1, -12221411130835200), (9, 1, 1, 0, 9, 31362892802640000), (9, 1, 1, 8, 1, -40144502787379200), (9, 1, 9, 0, 1, 31362892802640000), (9, 9, 1, 0, 1, 31362892802640000), (17, 1, 1, 0, 1, 793933083351475200), (1, 1, 1, 1, 16, -12221411130835200), (1, 1, 1, 9, 8, 54473904997039584), (1, 1, 1, 17, 0, -12221411130835200), (1, 1, 9, 1, 8, 54473904997039584), (1, 1, 9, 9, 0, 54473904997039584), (1, 1, 17, 1, 0, -12221411130835200), (1, 9, 1, 1, 8, 54473904997039584), (1, 9, 1, 9, 0, 54473904997039584), (1, 9, 9, 1, 0, 54473904997039584), (1, 17, 1, 1, 0, -12221411130835200), (9, 1, 1, 1, 8, -40144502787379200), (9, 1, 1, 9, 0, 31362892802640000), (9, 1, 9, 1, 0, 31362892802640000), (9, 9, 1, 1, 0, 31362892802640000), (17, 1, 1, 1, 0, 793933083351475200), (2, 0, 0, 1, 17, 20369018551392000), (2, 0, 0, 9, 9, -90789841661732640), (2, 0, 0, 17, 1, 20369018551392000), (2, 0, 8, 1, 9, -90789841661732640), (2, 0, 8, 9, 1, -90789841661732640), (2, 0, 16, 1, 1, 20369018551392000), (2, 8, 0, 1, 9, -90789841661732640), (2, 8, 0, 9, 1, -90789841661732640), (2, 8, 8, 1, 1, -18831225097843200), (2, 16, 0, 1, 1, 20369018551392000), (10, 0, 0, 1, 9, -29325990947500800), (10, 0, 0, 9, 1, -29325990947500800), (10, 0, 8, 1, 1, -59515304535590400), (10, 8, 0, 1, 1, -59515304535590400), (18, 0, 0, 1, 1, -893646848339481600), (2, 0, 1, 0, 17, 20369018551392000), (2, 0, 1, 8, 9, -90789841661732640), (2, 0, 1, 16, 1, 20369018551392000), (2, 0, 9, 0, 9, -90789841661732640), (2, 0, 9, 8, 1, -90789841661732640), (2, 0, 17, 0, 1, 20369018551392000), (2, 8, 1, 0, 9, -90789841661732640), (2, 8, 1, 8, 1, -18831225097843200), (2, 8, 9, 0, 1, -90789841661732640), (2, 16, 1, 0, 1, 20369018551392000), (10, 0, 1, 0, 9, -29325990947500800), (10, 0, 1, 8, 1, -59515304535590400), (10, 0, 9, 0, 1, -29325990947500800), (10, 8, 1, 0, 1, -59515304535590400), (18, 0, 1, 0, 1, -893646848339481600), (2, 0, 1, 1, 16, 20369018551392000), (2, 0, 1, 9, 8, -90789841661732640), (2, 0, 1, 17, 0, 20369018551392000), (2, 0, 9, 1, 8, -90789841661732640), (2, 0, 9, 9, 0, -90789841661732640), (2, 0, 17, 1, 0, 20369018551392000), (2, 8, 1, 1, 8, -18831225097843200), (2, 8, 1, 9, 0, -90789841661732640), (2, 8, 9, 1, 0, -90789841661732640), (2, 16, 1, 1, 0, 20369018551392000), (10, 0, 1, 1, 8, -59515304535590400), (10, 0, 1, 9, 0, -29325990947500800), (10, 0, 9, 1, 0, -29325990947500800), (10, 8, 1, 1, 0, -59515304535590400), (18, 0, 1, 1, 0, -893646848339481600), (2, 1, 0, 0, 17, 20369018551392000), (2, 1, 0, 8, 9, -90789841661732640), (2, 1, 0, 16, 1, 20369018551392000), (2, 1, 8, 0, 9, -90789841661732640), (2, 1, 8, 8, 1, -18831225097843200), (2, 1, 16, 0, 1, 20369018551392000), (2, 9, 0, 0, 9, -90789841661732640), (2, 9, 0, 8, 1, -90789841661732640), (2, 9, 8, 0, 1, -90789841661732640), (2, 17, 0, 0, 1, 20369018551392000), (10, 1, 0, 0, 9, -29325990947500800), (10, 1, 0, 8, 1, -59515304535590400), (10, 1, 8, 0, 1, -59515304535590400), (10, 9, 0, 0, 1, -29325990947500800), (18, 1, 0, 0, 1, -893646848339481600), (2, 1, 0, 1, 16, 20369018551392000), (2, 1, 0, 9, 8, -90789841661732640), (2, 1, 0, 17, 0, 20369018551392000), (2, 1, 8, 1, 8, -18831225097843200), (2, 1, 8, 9, 0, -90789841661732640), (2, 1, 16, 1, 0, 20369018551392000), (2, 9, 0, 1, 8, -90789841661732640), (2, 9, 0, 9, 0, -90789841661732640), (2, 9, 8, 1, 0, -90789841661732640), (2, 17, 0, 1, 0, 20369018551392000), (10, 1, 0, 1, 8, -59515304535590400), (10, 1, 0, 9, 0, -29325990947500800), (10, 1, 8, 1, 0, -59515304535590400), (10, 9, 0, 1, 0, -29325990947500800), (18, 1, 0, 1, 0, -893646848339481600), (2, 1, 1, 0, 16, 20369018551392000), (2, 1, 1, 8, 8, -18831225097843200), (2, 1, 1, 16, 0, 20369018551392000), (2, 1, 9, 0, 8, -90789841661732640), (2, 1, 9, 8, 0, -90789841661732640), (2, 1, 17, 0, 0, 20369018551392000), (2, 9, 1, 0, 8, -90789841661732640), (2, 9, 1, 8, 0, -90789841661732640), (2, 9, 9, 0, 0, -90789841661732640), (2, 17, 1, 0, 0, 20369018551392000), (10, 1, 1, 0, 8, -59515304535590400), (10, 1, 1, 8, 0, -59515304535590400), (10, 1, 9, 0, 0, -29325990947500800), (10, 9, 1, 0, 0, -29325990947500800), (18, 1, 1, 0, 0, -893646848339481600), (3, 0, 0, 0, 17, -88598485990425600), (3, 0, 0, 8, 9, 124831058062636800), (3, 0, 0, 16, 1, -57383976766636800), (3, 0, 8, 0, 9, 124831058062636800), (3, 0, 8, 8, 1, 22230557995161600), (3, 0, 16, 0, 1, -57383976766636800), (3, 8, 0, 0, 9, 124831058062636800), (3, 8, 0, 8, 1, 22230557995161600), (3, 8, 8, 0, 1, 22230557995161600), (3, 16, 0, 0, 1, -57383976766636800), (11, 0, 0, 0, 9, -89030147310720000), (11, 0, 0, 8, 1, 289482872922432000), (11, 0, 8, 0, 1, 289482872922432000), (11, 8, 0, 0, 1, 289482872922432000), (19, 0, 0, 0, 1, 830948041566720000), (3, 0, 0, 1, 16, -57383976766636800), (3, 0, 0, 9, 8, 124831058062636800), (3, 0, 0, 17, 0, -88598485990425600), (3, 0, 8, 1, 8, 22230557995161600), (3, 0, 8, 9, 0, 124831058062636800), (3, 0, 16, 1, 0, -57383976766636800), (3, 8, 0, 1, 8, 22230557995161600), (3, 8, 0, 9, 0, 124831058062636800), (3, 8, 8, 1, 0, 22230557995161600), (3, 16, 0, 1, 0, -57383976766636800), (11, 0, 0, 1, 8, 289482872922432000), (11, 0, 0, 9, 0, -89030147310720000), (11, 0, 8, 1, 0, 289482872922432000), (11, 8, 0, 1, 0, 289482872922432000), (19, 0, 0, 1, 0, 830948041566720000), (3, 0, 1, 0, 16, -57383976766636800), (3, 0, 1, 8, 8, 22230557995161600), (3, 0, 1, 16, 0, -57383976766636800), (3, 0, 9, 0, 8, 124831058062636800), (3, 0, 9, 8, 0, 124831058062636800), (3, 0, 17, 0, 0, -88598485990425600), (3, 8, 1, 0, 8, 22230557995161600), (3, 8, 1, 8, 0, 22230557995161600), (3, 8, 9, 0, 0, 124831058062636800), (3, 16, 1, 0, 0, -57383976766636800), (11, 0, 1, 0, 8, 289482872922432000), (11, 0, 1, 8, 0, 289482872922432000), (11, 0, 9, 0, 0, -89030147310720000), (11, 8, 1, 0, 0, 289482872922432000), (19, 0, 1, 0, 0, 830948041566720000), (3, 1, 0, 0, 16, -57383976766636800), (3, 1, 0, 8, 8, 22230557995161600), (3, 1, 0, 16, 0, -57383976766636800), (3, 1, 8, 0, 8, 22230557995161600), (3, 1, 8, 8, 0, 22230557995161600), (3, 1, 16, 0, 0, -57383976766636800), (3, 9, 0, 0, 8, 124831058062636800), (3, 9, 0, 8, 0, 124831058062636800), (3, 9, 8, 0, 0, 124831058062636800), (3, 17, 0, 0, 0, -88598485990425600), (11, 1, 0, 0, 8, 289482872922432000), (11, 1, 0, 8, 0, 289482872922432000), (11, 1, 8, 0, 0, 289482872922432000), (11, 9, 0, 0, 0, -89030147310720000), (19, 1, 0, 0, 0, 830948041566720000), (4, 0, 0, 0, 16, 139642437115238400), (4, 0, 0, 8, 8, -123958742477875200), (4, 0, 0, 16, 0, 139642437115238400), (4, 0, 8, 0, 8, -123958742477875200), (4, 0, 8, 8, 0, -123958742477875200), (4, 0, 16, 0, 0, 139642437115238400), (4, 8, 0, 0, 8, -123958742477875200), (4, 8, 0, 8, 0, -123958742477875200), (4, 8, 8, 0, 0, -123958742477875200), (4, 16, 0, 0, 0, 139642437115238400), (12, 0, 0, 0, 8, -345868632885888000), (12, 0, 0, 8, 0, -345868632885888000), (12, 0, 8, 0, 0, -345868632885888000), (12, 8, 0, 0, 0, -345868632885888000), (20, 0, 0, 0, 0, -501912851230687680)]
private def n6L4V_triv_2 : List N6L4Tag := [(26, 0, 0, 0, 8, 1), (26, 0, 0, 8, 0, 1), (26, 0, 8, 0, 0, 1), (26, 8, 0, 0, 0, 1), (34, 0, 0, 0, 0, -4)]
private def n6L4Vc_triv_2 : List N6L4Tag := [(26, 0, 0, 0, 8, 4), (34, 0, 0, 0, 0, -4)]
private def n6L4U_triv_2 : List N6L4Tag := [(0, 1, 1, 1, 17, -4910147518348800), (0, 1, 1, 9, 9, -67501038961036800), (0, 1, 1, 17, 1, -4910147518348800), (0, 1, 9, 1, 9, -67501038961036800), (0, 1, 9, 9, 1, -67501038961036800), (0, 1, 17, 1, 1, -4910147518348800), (0, 9, 1, 1, 9, -67501038961036800), (0, 9, 1, 9, 1, -67501038961036800), (0, 9, 9, 1, 1, -67501038961036800), (0, 17, 1, 1, 1, -4910147518348800), (8, 1, 1, 1, 9, -13543373924236800), (8, 1, 1, 9, 1, -13543373924236800), (8, 1, 9, 1, 1, -13543373924236800), (8, 9, 1, 1, 1, -13543373924236800), (16, 1, 1, 1, 1, -488208953252966400), (1, 0, 1, 1, 17, 7365221277523200), (1, 0, 1, 9, 9, 101251558441555200), (1, 0, 1, 17, 1, 7365221277523200), (1, 0, 9, 1, 9, 101251558441555200), (1, 0, 9, 9, 1, 101251558441555200), (1, 0, 17, 1, 1, 7365221277523200), (1, 8, 1, 1, 9, 101251558441555200), (1, 8, 1, 9, 1, 101251558441555200), (1, 8, 9, 1, 1, 101251558441555200), (1, 16, 1, 1, 1, 7365221277523200), (9, 0, 1, 1, 9, 20315060886355200), (9, 0, 1, 9, 1, 20315060886355200), (9, 0, 9, 1, 1, 20315060886355200), (9, 8, 1, 1, 1, -52123104425548800), (17, 0, 1, 1, 1, 830948041566720000), (1, 1, 0, 1, 17, 7365221277523200), (1, 1, 0, 9, 9, 101251558441555200), (1, 1, 0, 17, 1, 7365221277523200), (1, 1, 8, 1, 9, 101251558441555200), (1, 1, 8, 9, 1, 101251558441555200), (1, 1, 16, 1, 1, 7365221277523200), (1, 9, 0, 1, 9, 101251558441555200), (1, 9, 0, 9, 1, 101251558441555200), (1, 9, 8, 1, 1, 101251558441555200), (1, 17, 0, 1, 1, 7365221277523200), (9, 1, 0, 1, 9, 20315060886355200), (9, 1, 0, 9, 1, 20315060886355200), (9, 1, 8, 1, 1, -52123104425548800), (9, 9, 0, 1, 1, 20315060886355200), (17, 1, 0, 1, 1, 830948041566720000), (1, 1, 1, 0, 17, 7365221277523200), (1, 1, 1, 8, 9, 101251558441555200), (1, 1, 1, 16, 1, 7365221277523200), (1, 1, 9, 0, 9, 101251558441555200), (1, 1, 9, 8, 1, 101251558441555200), (1, 1, 17, 0, 1, 7365221277523200), (1, 9, 1, 0, 9, 101251558441555200), (1, 9, 1, 8, 1, 101251558441555200), (1, 9, 9, 0, 1, 101251558441555200), (1, 17, 1, 0, 1, 7365221277523200), (9, 1, 1, 0, 9, 20315060886355200), (9, 1, 1, 8, 1, -52123104425548800), (9, 1, 9, 0, 1, 20315060886355200), (9, 9, 1, 0, 1, 20315060886355200), (17, 1, 1, 0, 1, 830948041566720000), (1, 1, 1, 1, 16, 7365221277523200), (1, 1, 1, 9, 8, 101251558441555200), (1, 1, 1, 17, 0, 7365221277523200), (1, 1, 9, 1, 8, 101251558441555200), (1, 1, 9, 9, 0, 101251558441555200), (1, 1, 17, 1, 0, 7365221277523200), (1, 9, 1, 1, 8, 101251558441555200), (1, 9, 1, 9, 0, 101251558441555200), (1, 9, 9, 1, 0, 101251558441555200), (1, 17, 1, 1, 0, 7365221277523200), (9, 1, 1, 1, 8, -52123104425548800), (9, 1, 1, 9, 0, 20315060886355200), (9, 1, 9, 1, 0, 20315060886355200), (9, 9, 1, 1, 0, 20315060886355200), (17, 1, 1, 1, 0, 830948041566720000), (2, 0, 0, 1, 17, -12275368795872000), (2, 0, 0, 9, 9, -168752597402592000), (2, 0, 0, 17, 1, -12275368795872000), (2, 0, 8, 1, 9, -168752597402592000), (2, 0, 8, 9, 1, -168752597402592000), (2, 0, 16, 1, 1, -12275368795872000), (2, 8, 0, 1, 9, -168752597402592000), (2, 8, 0, 9, 1, -168752597402592000), (2, 8, 8, 1, 1, -98688569352307200), (2, 16, 0, 1, 1, -12275368795872000), (10, 0, 0, 1, 9, -38471815171238400), (10, 0, 0, 9, 1, -38471815171238400), (10, 0, 8, 1, 1, 11573919150393600), (10, 8, 0, 1, 1, 11573919150393600), (18, 0, 0, 1, 1, -1081365565002508800), (2, 0, 1, 0, 17, -12275368795872000), (2, 0, 1, 8, 9, -168752597402592000), (2, 0, 1, 16, 1, -12275368795872000), (2, 0, 9, 0, 9, -168752597402592000), (2, 0, 9, 8, 1, -168752597402592000), (2, 0, 17, 0, 1, -12275368795872000), (2, 8, 1, 0, 9, -168752597402592000), (2, 8, 1, 8, 1, -98688569352307200), (2, 8, 9, 0, 1, -168752597402592000), (2, 16, 1, 0, 1, -12275368795872000), (10, 0, 1, 0, 9, -38471815171238400), (10, 0, 1, 8, 1, 11573919150393600), (10, 0, 9, 0, 1, -38471815171238400), (10, 8, 1, 0, 1, 11573919150393600), (18, 0, 1, 0, 1, -1081365565002508800), (2, 0, 1, 1, 16, -12275368795872000), (2, 0, 1, 9, 8, -168752597402592000), (2, 0, 1, 17, 0, -12275368795872000), (2, 0, 9, 1, 8, -168752597402592000), (2, 0, 9, 9, 0, -168752597402592000), (2, 0, 17, 1, 0, -12275368795872000), (2, 8, 1, 1, 8, -98688569352307200), (2, 8, 1, 9, 0, -168752597402592000), (2, 8, 9, 1, 0, -168752597402592000), (2, 16, 1, 1, 0, -12275368795872000), (10, 0, 1, 1, 8, 11573919150393600), (10, 0, 1, 9, 0, -38471815171238400), (10, 0, 9, 1, 0, -38471815171238400), (10, 8, 1, 1, 0, 11573919150393600), (18, 0, 1, 1, 0, -1081365565002508800), (2, 1, 0, 0, 17, -12275368795872000), (2, 1, 0, 8, 9, -168752597402592000), (2, 1, 0, 16, 1, -12275368795872000), (2, 1, 8, 0, 9, -168752597402592000), (2, 1, 8, 8, 1, -98688569352307200), (2, 1, 16, 0, 1, -12275368795872000), (2, 9, 0, 0, 9, -168752597402592000), (2, 9, 0, 8, 1, -168752597402592000), (2, 9, 8, 0, 1, -168752597402592000), (2, 17, 0, 0, 1, -12275368795872000), (10, 1, 0, 0, 9, -38471815171238400), (10, 1, 0, 8, 1, 11573919150393600), (10, 1, 8, 0, 1, 11573919150393600), (10, 9, 0, 0, 1, -38471815171238400), (18, 1, 0, 0, 1, -1081365565002508800), (2, 1, 0, 1, 16, -12275368795872000), (2, 1, 0, 9, 8, -168752597402592000), (2, 1, 0, 17, 0, -12275368795872000), (2, 1, 8, 1, 8, -98688569352307200), (2, 1, 8, 9, 0, -168752597402592000), (2, 1, 16, 1, 0, -12275368795872000), (2, 9, 0, 1, 8, -168752597402592000), (2, 9, 0, 9, 0, -168752597402592000), (2, 9, 8, 1, 0, -168752597402592000), (2, 17, 0, 1, 0, -12275368795872000), (10, 1, 0, 1, 8, 11573919150393600), (10, 1, 0, 9, 0, -38471815171238400), (10, 1, 8, 1, 0, 11573919150393600), (10, 9, 0, 1, 0, -38471815171238400), (18, 1, 0, 1, 0, -1081365565002508800), (2, 1, 1, 0, 16, -12275368795872000), (2, 1, 1, 8, 8, -98688569352307200), (2, 1, 1, 16, 0, -12275368795872000), (2, 1, 9, 0, 8, -168752597402592000), (2, 1, 9, 8, 0, -168752597402592000), (2, 1, 17, 0, 0, -12275368795872000), (2, 9, 1, 0, 8, -168752597402592000), (2, 9, 1, 8, 0, -168752597402592000), (2, 9, 9, 0, 0, -168752597402592000), (2, 17, 1, 0, 0, -12275368795872000), (10, 1, 1, 0, 8, 11573919150393600), (10, 1, 1, 8, 0, 11573919150393600), (10, 1, 9, 0, 0, -38471815171238400), (10, 9, 1, 0, 0, -38471815171238400), (18, 1, 1, 0, 0, -1081365565002508800), (3, 0, 0, 0, 17, -46727337921868800), (3, 0, 0, 8, 9, 319186567525190400), (3, 0, 0, 16, 1, 5045041680940800), (3, 0, 8, 0, 9, 319186567525190400), (3, 0, 8, 8, 1, 145442886106694400), (3, 0, 16, 0, 1, 5045041680940800), (3, 8, 0, 0, 9, 319186567525190400), (3, 8, 0, 8, 1, 145442886106694400), (3, 8, 8, 0, 1, 145442886106694400), (3, 16, 0, 0, 1, 5045041680940800), (11, 0, 0, 0, 9, 6798665794636800), (11, 0, 0, 8, 1, 186180923209478400), (11, 0, 8, 0, 1, 186180923209478400), (11, 8, 0, 0, 1, 186180923209478400), (19, 0, 0, 0, 1, 1213723717337779200), (3, 0, 0, 1, 16, 5045041680940800), (3, 0, 0, 9, 8, 319186567525190400), (3, 0, 0, 17, 0, -46727337921868800), (3, 0, 8, 1, 8, 145442886106694400), (3, 0, 8, 9, 0, 319186567525190400), (3, 0, 16, 1, 0, 5045041680940800), (3, 8, 0, 1, 8, 145442886106694400), (3, 8, 0, 9, 0, 319186567525190400), (3, 8, 8, 1, 0, 145442886106694400), (3, 16, 0, 1, 0, 5045041680940800), (11, 0, 0, 1, 8, 186180923209478400), (11, 0, 0, 9, 0, 6798665794636800), (11, 0, 8, 1, 0, 186180923209478400), (11, 8, 0, 1, 0, 186180923209478400), (19, 0, 0, 1, 0, 1213723717337779200), (3, 0, 1, 0, 16, 5045041680940800), (3, 0, 1, 8, 8, 145442886106694400), (3, 0, 1, 16, 0, 5045041680940800), (3, 0, 9, 0, 8, 319186567525190400), (3, 0, 9, 8, 0, 319186567525190400), (3, 0, 17, 0, 0, -46727337921868800), (3, 8, 1, 0, 8, 145442886106694400), (3, 8, 1, 8, 0, 145442886106694400), (3, 8, 9, 0, 0, 319186567525190400), (3, 16, 1, 0, 0, 5045041680940800), (11, 0, 1, 0, 8, 186180923209478400), (11, 0, 1, 8, 0, 186180923209478400), (11, 0, 9, 0, 0, 6798665794636800), (11, 8, 1, 0, 0, 186180923209478400), (19, 0, 1, 0, 0, 1213723717337779200), (3, 1, 0, 0, 16, 5045041680940800), (3, 1, 0, 8, 8, 145442886106694400), (3, 1, 0, 16, 0, 5045041680940800), (3, 1, 8, 0, 8, 145442886106694400), (3, 1, 8, 8, 0, 145442886106694400), (3, 1, 16, 0, 0, 5045041680940800), (3, 9, 0, 0, 8, 319186567525190400), (3, 9, 0, 8, 0, 319186567525190400), (3, 9, 8, 0, 0, 319186567525190400), (3, 17, 0, 0, 0, -46727337921868800), (11, 1, 0, 0, 8, 186180923209478400), (11, 1, 0, 8, 0, 186180923209478400), (11, 1, 8, 0, 0, 186180923209478400), (11, 9, 0, 0, 0, 6798665794636800), (19, 1, 0, 0, 0, 1213723717337779200), (4, 0, 0, 0, 16, -35719974254361600), (4, 0, 0, 8, 8, -354339986296665600), (4, 0, 0, 16, 0, -35719974254361600), (4, 0, 8, 0, 8, -354339986296665600), (4, 0, 8, 8, 0, -354339986296665600), (4, 0, 16, 0, 0, -35719974254361600), (4, 8, 0, 0, 8, -354339986296665600), (4, 8, 0, 8, 0, -354339986296665600), (4, 8, 8, 0, 0, -354339986296665600), (4, 16, 0, 0, 0, -35719974254361600), (12, 0, 0, 0, 8, -360113456455603200), (12, 0, 0, 8, 0, -360113456455603200), (12, 0, 8, 0, 0, -360113456455603200), (12, 8, 0, 0, 0, -360113456455603200), (20, 0, 0, 0, 0, -1035717380381376000)]
private def n6L4V_triv_3 : List N6L4Tag := [(9, 1, 8, 8, 8, 1), (9, 8, 1, 8, 8, 1), (9, 8, 8, 1, 8, 1), (9, 8, 8, 8, 1, 1), (34, 0, 0, 0, 0, -4)]
private def n6L4Vc_triv_3 : List N6L4Tag := [(9, 1, 8, 8, 8, 4), (34, 0, 0, 0, 0, -4)]
private def n6L4U_triv_3 : List N6L4Tag := [(0, 1, 1, 1, 17, -3291417567244800), (0, 1, 1, 9, 9, 4065619292044800), (0, 1, 1, 17, 1, -3291417567244800), (0, 1, 9, 1, 9, 4065619292044800), (0, 1, 9, 9, 1, 4065619292044800), (0, 1, 17, 1, 1, -3291417567244800), (0, 9, 1, 1, 9, 4065619292044800), (0, 9, 1, 9, 1, 4065619292044800), (0, 9, 9, 1, 1, 4065619292044800), (0, 17, 1, 1, 1, -3291417567244800), (8, 1, 1, 1, 9, -1160089798291200), (8, 1, 1, 9, 1, -1160089798291200), (8, 1, 9, 1, 1, -1160089798291200), (8, 9, 1, 1, 1, -1160089798291200), (16, 1, 1, 1, 1, 18129775452364800), (1, 0, 1, 1, 17, 4937126350867200), (1, 0, 1, 9, 9, -6098428938067200), (1, 0, 1, 17, 1, 4937126350867200), (1, 0, 9, 1, 9, -6098428938067200), (1, 0, 9, 9, 1, -6098428938067200), (1, 0, 17, 1, 1, 4937126350867200), (1, 8, 1, 1, 9, -6098428938067200), (1, 8, 1, 9, 1, -6098428938067200), (1, 8, 9, 1, 1, -6098428938067200), (1, 16, 1, 1, 1, 4937126350867200), (9, 0, 1, 1, 9, 1740134697436800), (9, 0, 1, 9, 1, 1740134697436800), (9, 0, 9, 1, 1, 1740134697436800), (9, 8, 1, 1, 1, 12949839608832000), (17, 0, 1, 1, 1, -40144502787379200), (1, 1, 0, 1, 17, 4937126350867200), (1, 1, 0, 9, 9, -6098428938067200), (1, 1, 0, 17, 1, 4937126350867200), (1, 1, 8, 1, 9, -6098428938067200), (1, 1, 8, 9, 1, -6098428938067200), (1, 1, 16, 1, 1, 4937126350867200), (1, 9, 0, 1, 9, -6098428938067200), (1, 9, 0, 9, 1, -6098428938067200), (1, 9, 8, 1, 1, -6098428938067200), (1, 17, 0, 1, 1, 4937126350867200), (9, 1, 0, 1, 9, 1740134697436800), (9, 1, 0, 9, 1, 1740134697436800), (9, 1, 8, 1, 1, 12949839608832000), (9, 9, 0, 1, 1, 1740134697436800), (17, 1, 0, 1, 1, -40144502787379200), (1, 1, 1, 0, 17, 4937126350867200), (1, 1, 1, 8, 9, -6098428938067200), (1, 1, 1, 16, 1, 4937126350867200), (1, 1, 9, 0, 9, -6098428938067200), (1, 1, 9, 8, 1, -6098428938067200), (1, 1, 17, 0, 1, 4937126350867200), (1, 9, 1, 0, 9, -6098428938067200), (1, 9, 1, 8, 1, -6098428938067200), (1, 9, 9, 0, 1, -6098428938067200), (1, 17, 1, 0, 1, 4937126350867200), (9, 1, 1, 0, 9, 1740134697436800), (9, 1, 1, 8, 1, 12949839608832000), (9, 1, 9, 0, 1, 1740134697436800), (9, 9, 1, 0, 1, 1740134697436800), (17, 1, 1, 0, 1, -40144502787379200), (1, 1, 1, 1, 16, 4937126350867200), (1, 1, 1, 9, 8, -6098428938067200), (1, 1, 1, 17, 0, 4937126350867200), (1, 1, 9, 1, 8, -6098428938067200), (1, 1, 9, 9, 0, -6098428938067200), (1, 1, 17, 1, 0, 4937126350867200), (1, 9, 1, 1, 8, -6098428938067200), (1, 9, 1, 9, 0, -6098428938067200), (1, 9, 9, 1, 0, -6098428938067200), (1, 17, 1, 1, 0, 4937126350867200), (9, 1, 1, 1, 8, 12949839608832000), (9, 1, 1, 9, 0, 1740134697436800), (9, 1, 9, 1, 0, 1740134697436800), (9, 9, 1, 1, 0, 1740134697436800), (17, 1, 1, 1, 0, -40144502787379200), (2, 0, 0, 1, 17, -8228543918112000), (2, 0, 0, 9, 9, 10164048230112000), (2, 0, 0, 17, 1, -8228543918112000), (2, 0, 8, 1, 9, 10164048230112000), (2, 0, 8, 9, 1, 10164048230112000), (2, 0, 16, 1, 1, -8228543918112000), (2, 8, 0, 1, 9, 10164048230112000), (2, 8, 0, 9, 1, 10164048230112000), (2, 8, 8, 1, 1, 13213356265334400), (2, 16, 0, 1, 1, -8228543918112000), (10, 0, 0, 1, 9, -620513147923200), (10, 0, 0, 9, 1, -620513147923200), (10, 0, 8, 1, 1, -15431892200524800), (10, 8, 0, 1, 1, -15431892200524800), (18, 0, 0, 1, 1, 51691443105254400), (2, 0, 1, 0, 17, -8228543918112000), (2, 0, 1, 8, 9, 10164048230112000), (2, 0, 1, 16, 1, -8228543918112000), (2, 0, 9, 0, 9, 10164048230112000), (2, 0, 9, 8, 1, 10164048230112000), (2, 0, 17, 0, 1, -8228543918112000), (2, 8, 1, 0, 9, 10164048230112000), (2, 8, 1, 8, 1, 13213356265334400), (2, 8, 9, 0, 1, 10164048230112000), (2, 16, 1, 0, 1, -8228543918112000), (10, 0, 1, 0, 9, -620513147923200), (10, 0, 1, 8, 1, -15431892200524800), (10, 0, 9, 0, 1, -620513147923200), (10, 8, 1, 0, 1, -15431892200524800), (18, 0, 1, 0, 1, 51691443105254400), (2, 0, 1, 1, 16, -8228543918112000), (2, 0, 1, 9, 8, 10164048230112000), (2, 0, 1, 17, 0, -8228543918112000), (2, 0, 9, 1, 8, 10164048230112000), (2, 0, 9, 9, 0, 10164048230112000), (2, 0, 17, 1, 0, -8228543918112000), (2, 8, 1, 1, 8, 13213356265334400), (2, 8, 1, 9, 0, 10164048230112000), (2, 8, 9, 1, 0, 10164048230112000), (2, 16, 1, 1, 0, -8228543918112000), (10, 0, 1, 1, 8, -15431892200524800), (10, 0, 1, 9, 0, -620513147923200), (10, 0, 9, 1, 0, -620513147923200), (10, 8, 1, 1, 0, -15431892200524800), (18, 0, 1, 1, 0, 51691443105254400), (2, 1, 0, 0, 17, -8228543918112000), (2, 1, 0, 8, 9, 10164048230112000), (2, 1, 0, 16, 1, -8228543918112000), (2, 1, 8, 0, 9, 10164048230112000), (2, 1, 8, 8, 1, 13213356265334400), (2, 1, 16, 0, 1, -8228543918112000), (2, 9, 0, 0, 9, 10164048230112000), (2, 9, 0, 8, 1, 10164048230112000), (2, 9, 8, 0, 1, 10164048230112000), (2, 17, 0, 0, 1, -8228543918112000), (10, 1, 0, 0, 9, -620513147923200), (10, 1, 0, 8, 1, -15431892200524800), (10, 1, 8, 0, 1, -15431892200524800), (10, 9, 0, 0, 1, -620513147923200), (18, 1, 0, 0, 1, 51691443105254400), (2, 1, 0, 1, 16, -8228543918112000), (2, 1, 0, 9, 8, 10164048230112000), (2, 1, 0, 17, 0, -8228543918112000), (2, 1, 8, 1, 8, 13213356265334400), (2, 1, 8, 9, 0, 10164048230112000), (2, 1, 16, 1, 0, -8228543918112000), (2, 9, 0, 1, 8, 10164048230112000), (2, 9, 0, 9, 0, 10164048230112000), (2, 9, 8, 1, 0, 10164048230112000), (2, 17, 0, 1, 0, -8228543918112000), (10, 1, 0, 1, 8, -15431892200524800), (10, 1, 0, 9, 0, -620513147923200), (10, 1, 8, 1, 0, -15431892200524800), (10, 9, 0, 1, 0, -620513147923200), (18, 1, 0, 1, 0, 51691443105254400), (2, 1, 1, 0, 16, -8228543918112000), (2, 1, 1, 8, 8, 13213356265334400), (2, 1, 1, 16, 0, -8228543918112000), (2, 1, 9, 0, 8, 10164048230112000), (2, 1, 9, 8, 0, 10164048230112000), (2, 1, 17, 0, 0, -8228543918112000), (2, 9, 1, 0, 8, 10164048230112000), (2, 9, 1, 8, 0, 10164048230112000), (2, 9, 9, 0, 0, 10164048230112000), (2, 17, 1, 0, 0, -8228543918112000), (10, 1, 1, 0, 8, -15431892200524800), (10, 1, 1, 8, 0, -15431892200524800), (10, 1, 9, 0, 0, -620513147923200), (10, 9, 1, 0, 0, -620513147923200), (18, 1, 1, 0, 0, 51691443105254400), (3, 0, 0, 0, 17, 24604695256780800), (3, 0, 0, 8, 9, -23984182108857600), (3, 0, 0, 16, 1, 18345606112512000), (3, 0, 8, 0, 9, -23984182108857600), (3, 0, 8, 8, 1, -18048838954809600), (3, 0, 16, 0, 1, 18345606112512000), (3, 8, 0, 0, 9, -23984182108857600), (3, 8, 0, 8, 1, -18048838954809600), (3, 8, 8, 0, 1, -18048838954809600), (3, 16, 0, 0, 1, 18345606112512000), (11, 0, 0, 0, 9, 215830660147200), (11, 0, 0, 8, 1, 9712379706624000), (11, 0, 8, 0, 1, 9712379706624000), (11, 8, 0, 0, 1, 9712379706624000), (19, 0, 0, 0, 1, -52123104425548800), (3, 0, 0, 1, 16, 18345606112512000), (3, 0, 0, 9, 8, -23984182108857600), (3, 0, 0, 17, 0, 24604695256780800), (3, 0, 8, 1, 8, -18048838954809600), (3, 0, 8, 9, 0, -23984182108857600), (3, 0, 16, 1, 0, 18345606112512000), (3, 8, 0, 1, 8, -18048838954809600), (3, 8, 0, 9, 0, -23984182108857600), (3, 8, 8, 1, 0, -18048838954809600), (3, 16, 0, 1, 0, 18345606112512000), (11, 0, 0, 1, 8, 9712379706624000), (11, 0, 0, 9, 0, 215830660147200), (11, 0, 8, 1, 0, 9712379706624000), (11, 8, 0, 1, 0, 9712379706624000), (19, 0, 0, 1, 0, -52123104425548800), (3, 0, 1, 0, 16, 18345606112512000), (3, 0, 1, 8, 8, -18048838954809600), (3, 0, 1, 16, 0, 18345606112512000), (3, 0, 9, 0, 8, -23984182108857600), (3, 0, 9, 8, 0, -23984182108857600), (3, 0, 17, 0, 0, 24604695256780800), (3, 8, 1, 0, 8, -18048838954809600), (3, 8, 1, 8, 0, -18048838954809600), (3, 8, 9, 0, 0, -23984182108857600), (3, 16, 1, 0, 0, 18345606112512000), (11, 0, 1, 0, 8, 9712379706624000), (11, 0, 1, 8, 0, 9712379706624000), (11, 0, 9, 0, 0, 215830660147200), (11, 8, 1, 0, 0, 9712379706624000), (19, 0, 1, 0, 0, -52123104425548800), (3, 1, 0, 0, 16, 18345606112512000), (3, 1, 0, 8, 8, -18048838954809600), (3, 1, 0, 16, 0, 18345606112512000), (3, 1, 8, 0, 8, -18048838954809600), (3, 1, 8, 8, 0, -18048838954809600), (3, 1, 16, 0, 0, 18345606112512000), (3, 9, 0, 0, 8, -23984182108857600), (3, 9, 0, 8, 0, -23984182108857600), (3, 9, 8, 0, 0, -23984182108857600), (3, 17, 0, 0, 0, 24604695256780800), (11, 1, 0, 0, 8, 9712379706624000), (11, 1, 0, 8, 0, 9712379706624000), (11, 1, 8, 0, 0, 9712379706624000), (11, 9, 0, 0, 0, 215830660147200), (19, 1, 0, 0, 0, -52123104425548800), (4, 0, 0, 0, 16, -35504143594214400), (4, 0, 0, 8, 8, 33130006332595200), (4, 0, 0, 16, 0, -35504143594214400), (4, 0, 8, 0, 8, 33130006332595200), (4, 0, 8, 8, 0, 33130006332595200), (4, 0, 16, 0, 0, -35504143594214400), (4, 8, 0, 0, 8, 33130006332595200), (4, 8, 0, 8, 0, 33130006332595200), (4, 8, 8, 0, 0, 33130006332595200), (4, 16, 0, 0, 0, -35504143594214400), (12, 0, 0, 0, 8, 4748274523238400), (12, 0, 0, 8, 0, 4748274523238400), (12, 0, 8, 0, 0, 4748274523238400), (12, 8, 0, 0, 0, 4748274523238400), (20, 0, 0, 0, 0, 27465697848556800)]
private def n6L4V_triv_4 : List N6L4Tag := [(25, 0, 0, 0, 9, 1), (25, 0, 0, 9, 0, 1), (25, 0, 9, 0, 0, 1), (25, 9, 0, 0, 0, 1), (34, 0, 0, 0, 0, -4)]
private def n6L4Vc_triv_4 : List N6L4Tag := [(25, 0, 0, 0, 9, 4), (34, 0, 0, 0, 0, -4)]
private def n6L4U_triv_4 : List N6L4Tag := [(0, 1, 1, 1, 17, -19249397001878400), (0, 1, 1, 9, 9, -2090859520176000), (0, 1, 1, 17, 1, -19249397001878400), (0, 1, 9, 1, 9, -2090859520176000), (0, 1, 9, 9, 1, -2090859520176000), (0, 1, 17, 1, 1, -19249397001878400), (0, 9, 1, 1, 9, -2090859520176000), (0, 9, 1, 9, 1, -2090859520176000), (0, 9, 9, 1, 1, -2090859520176000), (0, 17, 1, 1, 1, -19249397001878400), (8, 1, 1, 1, 9, 4883168685830400), (8, 1, 1, 9, 1, 4883168685830400), (8, 1, 9, 1, 1, 4883168685830400), (8, 9, 1, 1, 1, 4883168685830400), (16, 1, 1, 1, 1, 34101244303257600), (1, 0, 1, 1, 17, 28874095502817600), (1, 0, 1, 9, 9, 3136289280264000), (1, 0, 1, 17, 1, 28874095502817600), (1, 0, 9, 1, 9, 3136289280264000), (1, 0, 9, 9, 1, 3136289280264000), (1, 0, 17, 1, 1, 28874095502817600), (1, 8, 1, 1, 9, 3136289280264000), (1, 8, 1, 9, 1, 3136289280264000), (1, 8, 9, 1, 1, 3136289280264000), (1, 16, 1, 1, 1, 28874095502817600), (9, 0, 1, 1, 9, -7324753028745600), (9, 0, 1, 9, 1, -7324753028745600), (9, 0, 9, 1, 1, -7324753028745600), (9, 8, 1, 1, 1, 215830660147200), (17, 0, 1, 1, 1, -89030147310720000), (1, 1, 0, 1, 17, 28874095502817600), (1, 1, 0, 9, 9, 3136289280264000), (1, 1, 0, 17, 1, 28874095502817600), (1, 1, 8, 1, 9, 3136289280264000), (1, 1, 8, 9, 1, 3136289280264000), (1, 1, 16, 1, 1, 28874095502817600), (1, 9, 0, 1, 9, 3136289280264000), (1, 9, 0, 9, 1, 3136289280264000), (1, 9, 8, 1, 1, 3136289280264000), (1, 17, 0, 1, 1, 28874095502817600), (9, 1, 0, 1, 9, -7324753028745600), (9, 1, 0, 9, 1, -7324753028745600), (9, 1, 8, 1, 1, 215830660147200), (9, 9, 0, 1, 1, -7324753028745600), (17, 1, 0, 1, 1, -89030147310720000), (1, 1, 1, 0, 17, 28874095502817600), (1, 1, 1, 8, 9, 3136289280264000), (1, 1, 1, 16, 1, 28874095502817600), (1, 1, 9, 0, 9, 3136289280264000), (1, 1, 9, 8, 1, 3136289280264000), (1, 1, 17, 0, 1, 28874095502817600), (1, 9, 1, 0, 9, 3136289280264000), (1, 9, 1, 8, 1, 3136289280264000), (1, 9, 9, 0, 1, 3136289280264000), (1, 17, 1, 0, 1, 28874095502817600), (9, 1, 1, 0, 9, -7324753028745600), (9, 1, 1, 8, 1, 215830660147200), (9, 1, 9, 0, 1, -7324753028745600), (9, 9, 1, 0, 1, -7324753028745600), (17, 1, 1, 0, 1, -89030147310720000), (1, 1, 1, 1, 16, 28874095502817600), (1, 1, 1, 9, 8, 3136289280264000), (1, 1, 1, 17, 0, 28874095502817600), (1, 1, 9, 1, 8, 3136289280264000), (1, 1, 9, 9, 0, 3136289280264000), (1, 1, 17, 1, 0, 28874095502817600), (1, 9, 1, 1, 8, 3136289280264000), (1, 9, 1, 9, 0, 3136289280264000), (1, 9, 9, 1, 0, 3136289280264000), (1, 17, 1, 1, 0, 28874095502817600), (9, 1, 1, 1, 8, 215830660147200), (9, 1, 1, 9, 0, -7324753028745600), (9, 1, 9, 1, 0, -7324753028745600), (9, 9, 1, 1, 0, -7324753028745600), (17, 1, 1, 1, 0, -89030147310720000), (2, 0, 0, 1, 17, -48123492504696000), (2, 0, 0, 9, 9, -5227148800440000), (2, 0, 0, 17, 1, -48123492504696000), (2, 0, 8, 1, 9, -5227148800440000), (2, 0, 8, 9, 1, -5227148800440000), (2, 0, 16, 1, 1, -48123492504696000), (2, 8, 0, 1, 9, -5227148800440000), (2, 8, 0, 9, 1, -5227148800440000), (2, 8, 8, 1, 1, -25575933227443200), (2, 16, 0, 1, 1, -48123492504696000), (10, 0, 0, 1, 9, -20638806876576000), (10, 0, 0, 9, 1, -20638806876576000), (10, 0, 8, 1, 1, 59164579712851200), (10, 8, 0, 1, 1, 59164579712851200), (18, 0, 0, 1, 1, 77159461002624000), (2, 0, 1, 0, 17, -48123492504696000), (2, 0, 1, 8, 9, -5227148800440000), (2, 0, 1, 16, 1, -48123492504696000), (2, 0, 9, 0, 9, -5227148800440000), (2, 0, 9, 8, 1, -5227148800440000), (2, 0, 17, 0, 1, -48123492504696000), (2, 8, 1, 0, 9, -5227148800440000), (2, 8, 1, 8, 1, -25575933227443200), (2, 8, 9, 0, 1, -5227148800440000), (2, 16, 1, 0, 1, -48123492504696000), (10, 0, 1, 0, 9, -20638806876576000), (10, 0, 1, 8, 1, 59164579712851200), (10, 0, 9, 0, 1, -20638806876576000), (10, 8, 1, 0, 1, 59164579712851200), (18, 0, 1, 0, 1, 77159461002624000), (2, 0, 1, 1, 16, -48123492504696000), (2, 0, 1, 9, 8, -5227148800440000), (2, 0, 1, 17, 0, -48123492504696000), (2, 0, 9, 1, 8, -5227148800440000), (2, 0, 9, 9, 0, -5227148800440000), (2, 0, 17, 1, 0, -48123492504696000), (2, 8, 1, 1, 8, -25575933227443200), (2, 8, 1, 9, 0, -5227148800440000), (2, 8, 9, 1, 0, -5227148800440000), (2, 16, 1, 1, 0, -48123492504696000), (10, 0, 1, 1, 8, 59164579712851200), (10, 0, 1, 9, 0, -20638806876576000), (10, 0, 9, 1, 0, -20638806876576000), (10, 8, 1, 1, 0, 59164579712851200), (18, 0, 1, 1, 0, 77159461002624000), (2, 1, 0, 0, 17, -48123492504696000), (2, 1, 0, 8, 9, -5227148800440000), (2, 1, 0, 16, 1, -48123492504696000), (2, 1, 8, 0, 9, -5227148800440000), (2, 1, 8, 8, 1, -25575933227443200), (2, 1, 16, 0, 1, -48123492504696000), (2, 9, 0, 0, 9, -5227148800440000), (2, 9, 0, 8, 1, -5227148800440000), (2, 9, 8, 0, 1, -5227148800440000), (2, 17, 0, 0, 1, -48123492504696000), (10, 1, 0, 0, 9, -20638806876576000), (10, 1, 0, 8, 1, 59164579712851200), (10, 1, 8, 0, 1, 59164579712851200), (10, 9, 0, 0, 1, -20638806876576000), (18, 1, 0, 0, 1, 77159461002624000), (2, 1, 0, 1, 16, -48123492504696000), (2, 1, 0, 9, 8, -5227148800440000), (2, 1, 0, 17, 0, -48123492504696000), (2, 1, 8, 1, 8, -25575933227443200), (2, 1, 8, 9, 0, -5227148800440000), (2, 1, 16, 1, 0, -48123492504696000), (2, 9, 0, 1, 8, -5227148800440000), (2, 9, 0, 9, 0, -5227148800440000), (2, 9, 8, 1, 0, -5227148800440000), (2, 17, 0, 1, 0, -48123492504696000), (10, 1, 0, 1, 8, 59164579712851200), (10, 1, 0, 9, 0, -20638806876576000), (10, 1, 8, 1, 0, 59164579712851200), (10, 9, 0, 1, 0, -20638806876576000), (18, 1, 0, 1, 0, 77159461002624000), (2, 1, 1, 0, 16, -48123492504696000), (2, 1, 1, 8, 8, -25575933227443200), (2, 1, 1, 16, 0, -48123492504696000), (2, 1, 9, 0, 8, -5227148800440000), (2, 1, 9, 8, 0, -5227148800440000), (2, 1, 17, 0, 0, -48123492504696000), (2, 9, 1, 0, 8, -5227148800440000), (2, 9, 1, 8, 0, -5227148800440000), (2, 9, 9, 0, 0, -5227148800440000), (2, 17, 1, 0, 0, -48123492504696000), (10, 1, 1, 0, 8, 59164579712851200), (10, 1, 1, 8, 0, 59164579712851200), (10, 1, 9, 0, 0, -20638806876576000), (10, 9, 1, 0, 0, -20638806876576000), (18, 1, 1, 0, 0, 77159461002624000), (3, 0, 0, 0, 17, 91296369242265600), (3, 0, 0, 8, 9, -6555856301971200), (3, 0, 0, 16, 1, 116251789321785600), (3, 0, 8, 0, 9, -6555856301971200), (3, 0, 8, 8, 1, 53957665036800000), (3, 0, 16, 0, 1, 116251789321785600), (3, 8, 0, 0, 9, -6555856301971200), (3, 8, 0, 8, 1, 53957665036800000), (3, 8, 8, 0, 1, 53957665036800000), (3, 16, 0, 0, 1, 116251789321785600), (11, 0, 0, 0, 9, 197808800024908800), (11, 0, 0, 8, 1, -138698177977094400), (11, 0, 8, 0, 1, -138698177977094400), (11, 8, 0, 0, 1, -138698177977094400), (19, 0, 0, 0, 1, 6798665794636800), (3, 0, 0, 1, 16, 116251789321785600), (3, 0, 0, 9, 8, -6555856301971200), (3, 0, 0, 17, 0, 91296369242265600), (3, 0, 8, 1, 8, 53957665036800000), (3, 0, 8, 9, 0, -6555856301971200), (3, 0, 16, 1, 0, 116251789321785600), (3, 8, 0, 1, 8, 53957665036800000), (3, 8, 0, 9, 0, -6555856301971200), (3, 8, 8, 1, 0, 53957665036800000), (3, 16, 0, 1, 0, 116251789321785600), (11, 0, 0, 1, 8, -138698177977094400), (11, 0, 0, 9, 0, 197808800024908800), (11, 0, 8, 1, 0, -138698177977094400), (11, 8, 0, 1, 0, -138698177977094400), (19, 0, 0, 1, 0, 6798665794636800), (3, 0, 1, 0, 16, 116251789321785600), (3, 0, 1, 8, 8, 53957665036800000), (3, 0, 1, 16, 0, 116251789321785600), (3, 0, 9, 0, 8, -6555856301971200), (3, 0, 9, 8, 0, -6555856301971200), (3, 0, 17, 0, 0, 91296369242265600), (3, 8, 1, 0, 8, 53957665036800000), (3, 8, 1, 8, 0, 53957665036800000), (3, 8, 9, 0, 0, -6555856301971200), (3, 16, 1, 0, 0, 116251789321785600), (11, 0, 1, 0, 8, -138698177977094400), (11, 0, 1, 8, 0, -138698177977094400), (11, 0, 9, 0, 0, 197808800024908800), (11, 8, 1, 0, 0, -138698177977094400), (19, 0, 1, 0, 0, 6798665794636800), (3, 1, 0, 0, 16, 116251789321785600), (3, 1, 0, 8, 8, 53957665036800000), (3, 1, 0, 16, 0, 116251789321785600), (3, 1, 8, 0, 8, 53957665036800000), (3, 1, 8, 8, 0, 53957665036800000), (3, 1, 16, 0, 0, 116251789321785600), (3, 9, 0, 0, 8, -6555856301971200), (3, 9, 0, 8, 0, -6555856301971200), (3, 9, 8, 0, 0, -6555856301971200), (3, 17, 0, 0, 0, 91296369242265600), (11, 1, 0, 0, 8, -138698177977094400), (11, 1, 0, 8, 0, -138698177977094400), (11, 1, 8, 0, 0, -138698177977094400), (11, 9, 0, 0, 0, 197808800024908800), (19, 1, 0, 0, 0, 6798665794636800), (4, 0, 0, 0, 16, -295148427751296000), (4, 0, 0, 8, 8, -25629890892480000), (4, 0, 0, 16, 0, -295148427751296000), (4, 0, 8, 0, 8, -25629890892480000), (4, 0, 8, 8, 0, -25629890892480000), (4, 0, 16, 0, 0, -295148427751296000), (4, 8, 0, 0, 8, -25629890892480000), (4, 8, 0, 8, 0, -25629890892480000), (4, 8, 8, 0, 0, -25629890892480000), (4, 16, 0, 0, 0, -295148427751296000), (12, 0, 0, 0, 8, 157880127897676800), (12, 0, 0, 8, 0, 157880127897676800), (12, 0, 8, 0, 0, 157880127897676800), (12, 8, 0, 0, 0, 157880127897676800), (20, 0, 0, 0, 0, -298453334734800000)]
private def n6L4V_triv_5 : List N6L4Tag := [(33, 0, 0, 0, 1, -1), (33, 0, 0, 1, 0, -1), (33, 0, 1, 0, 0, -1), (33, 1, 0, 0, 0, -1), (34, 0, 0, 0, 0, 4)]
private def n6L4Vc_triv_5 : List N6L4Tag := [(33, 0, 0, 0, 1, -4), (34, 0, 0, 0, 0, 4)]
private def n6L4U_triv_5 : List N6L4Tag := [(0, 1, 1, 1, 17, 12100006384502400), (0, 1, 1, 9, 9, -13192649101497600), (0, 1, 1, 17, 1, 12100006384502400), (0, 1, 9, 1, 9, -13192649101497600), (0, 1, 9, 9, 1, -13192649101497600), (0, 1, 17, 1, 1, 12100006384502400), (0, 9, 1, 1, 9, -13192649101497600), (0, 9, 1, 9, 1, -13192649101497600), (0, 9, 9, 1, 1, -13192649101497600), (0, 17, 1, 1, 1, 12100006384502400), (8, 1, 1, 1, 9, -12150651785227200), (8, 1, 1, 9, 1, -12150651785227200), (8, 1, 9, 1, 1, -12150651785227200), (8, 9, 1, 1, 1, -12150651785227200), (16, 1, 1, 1, 1, -185182706406297600), (1, 0, 1, 1, 17, -18150009576753600), (1, 0, 1, 9, 9, 19788973652246400), (1, 0, 1, 17, 1, -18150009576753600), (1, 0, 9, 1, 9, 19788973652246400), (1, 0, 9, 9, 1, 19788973652246400), (1, 0, 17, 1, 1, -18150009576753600), (1, 8, 1, 1, 9, 19788973652246400), (1, 8, 1, 9, 1, 19788973652246400), (1, 8, 9, 1, 1, 19788973652246400), (1, 16, 1, 1, 1, -18150009576753600), (9, 0, 1, 1, 9, 18225977677840800), (9, 0, 1, 9, 1, 18225977677840800), (9, 0, 9, 1, 1, 18225977677840800), (9, 8, 1, 1, 1, -4748274523238400), (17, 0, 1, 1, 1, 345868632885888000), (1, 1, 0, 1, 17, -18150009576753600), (1, 1, 0, 9, 9, 19788973652246400), (1, 1, 0, 17, 1, -18150009576753600), (1, 1, 8, 1, 9, 19788973652246400), (1, 1, 8, 9, 1, 19788973652246400), (1, 1, 16, 1, 1, -18150009576753600), (1, 9, 0, 1, 9, 19788973652246400), (1, 9, 0, 9, 1, 19788973652246400), (1, 9, 8, 1, 1, 19788973652246400), (1, 17, 0, 1, 1, -18150009576753600), (9, 1, 0, 1, 9, 18225977677840800), (9, 1, 0, 9, 1, 18225977677840800), (9, 1, 8, 1, 1, -4748274523238400), (9, 9, 0, 1, 1, 18225977677840800), (17, 1, 0, 1, 1, 345868632885888000), (1, 1, 1, 0, 17, -18150009576753600), (1, 1, 1, 8, 9, 19788973652246400), (1, 1, 1, 16, 1, -18150009576753600), (1, 1, 9, 0, 9, 19788973652246400), (1, 1, 9, 8, 1, 19788973652246400), (1, 1, 17, 0, 1, -18150009576753600), (1, 9, 1, 0, 9, 19788973652246400), (1, 9, 1, 8, 1, 19788973652246400), (1, 9, 9, 0, 1, 19788973652246400), (1, 17, 1, 0, 1, -18150009576753600), (9, 1, 1, 0, 9, 18225977677840800), (9, 1, 1, 8, 1, -4748274523238400), (9, 1, 9, 0, 1, 18225977677840800), (9, 9, 1, 0, 1, 18225977677840800), (17, 1, 1, 0, 1, 345868632885888000), (1, 1, 1, 1, 16, -18150009576753600), (1, 1, 1, 9, 8, 19788973652246400), (1, 1, 1, 17, 0, -18150009576753600), (1, 1, 9, 1, 8, 19788973652246400), (1, 1, 9, 9, 0, 19788973652246400), (1, 1, 17, 1, 0, -18150009576753600), (1, 9, 1, 1, 8, 19788973652246400), (1, 9, 1, 9, 0, 19788973652246400), (1, 9, 9, 1, 0, 19788973652246400), (1, 17, 1, 1, 0, -18150009576753600), (9, 1, 1, 1, 8, -4748274523238400), (9, 1, 1, 9, 0, 18225977677840800), (9, 1, 9, 1, 0, 18225977677840800), (9, 9, 1, 1, 0, 18225977677840800), (17, 1, 1, 1, 0, 345868632885888000), (2, 0, 0, 1, 17, 30250015961256000), (2, 0, 0, 9, 9, -32981622753744000), (2, 0, 0, 17, 1, 30250015961256000), (2, 0, 8, 1, 9, -32981622753744000), (2, 0, 8, 9, 1, -32981622753744000), (2, 0, 16, 1, 1, 30250015961256000), (2, 8, 0, 1, 9, -32981622753744000), (2, 8, 0, 9, 1, -32981622753744000), (2, 8, 8, 1, 1, 5611597163827200), (2, 16, 0, 1, 1, 30250015961256000), (10, 0, 0, 1, 9, 323745990220800), (10, 0, 0, 9, 1, 323745990220800), (10, 0, 8, 1, 1, -65639499517267200), (10, 8, 0, 1, 1, -65639499517267200), (18, 0, 0, 1, 1, -416876920074316800), (2, 0, 1, 0, 17, 30250015961256000), (2, 0, 1, 8, 9, -32981622753744000), (2, 0, 1, 16, 1, 30250015961256000), (2, 0, 9, 0, 9, -32981622753744000), (2, 0, 9, 8, 1, -32981622753744000), (2, 0, 17, 0, 1, 30250015961256000), (2, 8, 1, 0, 9, -32981622753744000), (2, 8, 1, 8, 1, 5611597163827200), (2, 8, 9, 0, 1, -32981622753744000), (2, 16, 1, 0, 1, 30250015961256000), (10, 0, 1, 0, 9, 323745990220800), (10, 0, 1, 8, 1, -65639499517267200), (10, 0, 9, 0, 1, 323745990220800), (10, 8, 1, 0, 1, -65639499517267200), (18, 0, 1, 0, 1, -416876920074316800), (2, 0, 1, 1, 16, 30250015961256000), (2, 0, 1, 9, 8, -32981622753744000), (2, 0, 1, 17, 0, 30250015961256000), (2, 0, 9, 1, 8, -32981622753744000), (2, 0, 9, 9, 0, -32981622753744000), (2, 0, 17, 1, 0, 30250015961256000), (2, 8, 1, 1, 8, 5611597163827200), (2, 8, 1, 9, 0, -32981622753744000), (2, 8, 9, 1, 0, -32981622753744000), (2, 16, 1, 1, 0, 30250015961256000), (10, 0, 1, 1, 8, -65639499517267200), (10, 0, 1, 9, 0, 323745990220800), (10, 0, 9, 1, 0, 323745990220800), (10, 8, 1, 1, 0, -65639499517267200), (18, 0, 1, 1, 0, -416876920074316800), (2, 1, 0, 0, 17, 30250015961256000), (2, 1, 0, 8, 9, -32981622753744000), (2, 1, 0, 16, 1, 30250015961256000), (2, 1, 8, 0, 9, -32981622753744000), (2, 1, 8, 8, 1, 5611597163827200), (2, 1, 16, 0, 1, 30250015961256000), (2, 9, 0, 0, 9, -32981622753744000), (2, 9, 0, 8, 1, -32981622753744000), (2, 9, 8, 0, 1, -32981622753744000), (2, 17, 0, 0, 1, 30250015961256000), (10, 1, 0, 0, 9, 323745990220800), (10, 1, 0, 8, 1, -65639499517267200), (10, 1, 8, 0, 1, -65639499517267200), (10, 9, 0, 0, 1, 323745990220800), (18, 1, 0, 0, 1, -416876920074316800), (2, 1, 0, 1, 16, 30250015961256000), (2, 1, 0, 9, 8, -32981622753744000), (2, 1, 0, 17, 0, 30250015961256000), (2, 1, 8, 1, 8, 5611597163827200), (2, 1, 8, 9, 0, -32981622753744000), (2, 1, 16, 1, 0, 30250015961256000), (2, 9, 0, 1, 8, -32981622753744000), (2, 9, 0, 9, 0, -32981622753744000), (2, 9, 8, 1, 0, -32981622753744000), (2, 17, 0, 1, 0, 30250015961256000), (10, 1, 0, 1, 8, -65639499517267200), (10, 1, 0, 9, 0, 323745990220800), (10, 1, 8, 1, 0, -65639499517267200), (10, 9, 0, 1, 0, 323745990220800), (18, 1, 0, 1, 0, -416876920074316800), (2, 1, 1, 0, 16, 30250015961256000), (2, 1, 1, 8, 8, 5611597163827200), (2, 1, 1, 16, 0, 30250015961256000), (2, 1, 9, 0, 8, -32981622753744000), (2, 1, 9, 8, 0, -32981622753744000), (2, 1, 17, 0, 0, 30250015961256000), (2, 9, 1, 0, 8, -32981622753744000), (2, 9, 1, 8, 0, -32981622753744000), (2, 9, 9, 0, 0, -32981622753744000), (2, 17, 1, 0, 0, 30250015961256000), (10, 1, 1, 0, 8, -65639499517267200), (10, 1, 1, 8, 0, -65639499517267200), (10, 1, 9, 0, 0, 323745990220800), (10, 9, 1, 0, 0, 323745990220800), (18, 1, 1, 0, 0, -416876920074316800), (3, 0, 0, 0, 17, -94749659804620800), (3, 0, 0, 8, 9, 83526465476966400), (3, 0, 0, 16, 1, -96880987573574400), (3, 0, 8, 0, 9, 83526465476966400), (3, 0, 8, 8, 1, -32455535519635200), (3, 0, 16, 0, 1, -96880987573574400), (3, 8, 0, 0, 9, 83526465476966400), (3, 8, 0, 8, 1, -32455535519635200), (3, 8, 8, 0, 1, -32455535519635200), (3, 16, 0, 0, 1, -96880987573574400), (11, 0, 0, 0, 9, -157880127897676800), (11, 0, 0, 8, 1, 217044707610528000), (11, 0, 8, 0, 1, 217044707610528000), (11, 8, 0, 0, 1, 217044707610528000), (19, 0, 0, 0, 1, 360113456455603200), (3, 0, 0, 1, 16, -96880987573574400), (3, 0, 0, 9, 8, 83526465476966400), (3, 0, 0, 17, 0, -94749659804620800), (3, 0, 8, 1, 8, -32455535519635200), (3, 0, 8, 9, 0, 83526465476966400), (3, 0, 16, 1, 0, -96880987573574400), (3, 8, 0, 1, 8, -32455535519635200), (3, 8, 0, 9, 0, 83526465476966400), (3, 8, 8, 1, 0, -32455535519635200), (3, 16, 0, 1, 0, -96880987573574400), (11, 0, 0, 1, 8, 217044707610528000), (11, 0, 0, 9, 0, -157880127897676800), (11, 0, 8, 1, 0, 217044707610528000), (11, 8, 0, 1, 0, 217044707610528000), (19, 0, 0, 1, 0, 360113456455603200), (3, 0, 1, 0, 16, -96880987573574400), (3, 0, 1, 8, 8, -32455535519635200), (3, 0, 1, 16, 0, -96880987573574400), (3, 0, 9, 0, 8, 83526465476966400), (3, 0, 9, 8, 0, 83526465476966400), (3, 0, 17, 0, 0, -94749659804620800), (3, 8, 1, 0, 8, -32455535519635200), (3, 8, 1, 8, 0, -32455535519635200), (3, 8, 9, 0, 0, 83526465476966400), (3, 16, 1, 0, 0, -96880987573574400), (11, 0, 1, 0, 8, 217044707610528000), (11, 0, 1, 8, 0, 217044707610528000), (11, 0, 9, 0, 0, -157880127897676800), (11, 8, 1, 0, 0, 217044707610528000), (19, 0, 1, 0, 0, 360113456455603200), (3, 1, 0, 0, 16, -96880987573574400), (3, 1, 0, 8, 8, -32455535519635200), (3, 1, 0, 16, 0, -96880987573574400), (3, 1, 8, 0, 8, -32455535519635200), (3, 1, 8, 8, 0, -32455535519635200), (3, 1, 16, 0, 0, -96880987573574400), (3, 9, 0, 0, 8, 83526465476966400), (3, 9, 0, 8, 0, 83526465476966400), (3, 9, 8, 0, 0, 83526465476966400), (3, 17, 0, 0, 0, -94749659804620800), (11, 1, 0, 0, 8, 217044707610528000), (11, 1, 0, 8, 0, 217044707610528000), (11, 1, 8, 0, 0, 217044707610528000), (11, 9, 0, 0, 0, -157880127897676800), (19, 1, 0, 0, 0, 360113456455603200), (4, 0, 0, 0, 16, 284464810074009600), (4, 0, 0, 8, 8, -49533136503782400), (4, 0, 0, 16, 0, 284464810074009600), (4, 0, 8, 0, 8, -49533136503782400), (4, 0, 8, 8, 0, -49533136503782400), (4, 0, 16, 0, 0, 284464810074009600), (4, 8, 0, 0, 8, -49533136503782400), (4, 8, 0, 8, 0, -49533136503782400), (4, 8, 8, 0, 0, -49533136503782400), (4, 16, 0, 0, 0, 284464810074009600), (12, 0, 0, 0, 8, -326120127482419200), (12, 0, 0, 8, 0, -326120127482419200), (12, 0, 8, 0, 0, -326120127482419200), (12, 8, 0, 0, 0, -326120127482419200), (20, 0, 0, 0, 0, -9288304350998400)]
private def n6L4V_triv_6 : List N6L4Tag := [(24, 0, 0, 0, 10, 1), (24, 0, 0, 10, 0, 1), (24, 0, 10, 0, 0, 1), (24, 10, 0, 0, 0, 1), (34, 0, 0, 0, 0, -4)]
private def n6L4Vc_triv_6 : List N6L4Tag := [(24, 0, 0, 0, 10, 4), (34, 0, 0, 0, 0, -4)]
private def n6L4U_triv_6 : List N6L4Tag := [(0, 1, 1, 1, 17, -20126209058726400), (0, 1, 1, 9, 9, 4469493253881600), (0, 1, 1, 17, 1, -20126209058726400), (0, 1, 9, 1, 9, 4469493253881600), (0, 1, 9, 9, 1, 4469493253881600), (0, 1, 17, 1, 1, -20126209058726400), (0, 9, 1, 1, 9, 4469493253881600), (0, 9, 1, 9, 1, 4469493253881600), (0, 9, 9, 1, 1, 4469493253881600), (0, 17, 1, 1, 1, -20126209058726400), (8, 1, 1, 1, 9, 458640152812800), (8, 1, 1, 9, 1, 458640152812800), (8, 1, 9, 1, 1, 458640152812800), (8, 9, 1, 1, 1, 458640152812800), (16, 1, 1, 1, 1, 12949839608832000), (1, 0, 1, 1, 17, 30189313588089600), (1, 0, 1, 9, 9, -6704239880822400), (1, 0, 1, 17, 1, 30189313588089600), (1, 0, 9, 1, 9, -6704239880822400), (1, 0, 9, 9, 1, -6704239880822400), (1, 0, 17, 1, 1, 30189313588089600), (1, 8, 1, 1, 9, -6704239880822400), (1, 8, 1, 9, 1, -6704239880822400), (1, 8, 9, 1, 1, -6704239880822400), (1, 16, 1, 1, 1, 30189313588089600), (9, 0, 1, 1, 9, -687960229219200), (9, 0, 1, 9, 1, -687960229219200), (9, 0, 9, 1, 1, -687960229219200), (9, 8, 1, 1, 1, 24604695256780800), (17, 0, 1, 1, 1, -88598485990425600), (1, 1, 0, 1, 17, 30189313588089600), (1, 1, 0, 9, 9, -6704239880822400), (1, 1, 0, 17, 1, 30189313588089600), (1, 1, 8, 1, 9, -6704239880822400), (1, 1, 8, 9, 1, -6704239880822400), (1, 1, 16, 1, 1, 30189313588089600), (1, 9, 0, 1, 9, -6704239880822400), (1, 9, 0, 9, 1, -6704239880822400), (1, 9, 8, 1, 1, -6704239880822400), (1, 17, 0, 1, 1, 30189313588089600), (9, 1, 0, 1, 9, -687960229219200), (9, 1, 0, 9, 1, -687960229219200), (9, 1, 8, 1, 1, 24604695256780800), (9, 9, 0, 1, 1, -687960229219200), (17, 1, 0, 1, 1, -88598485990425600), (1, 1, 1, 0, 17, 30189313588089600), (1, 1, 1, 8, 9, -6704239880822400), (1, 1, 1, 16, 1, 30189313588089600), (1, 1, 9, 0, 9, -6704239880822400), (1, 1, 9, 8, 1, -6704239880822400), (1, 1, 17, 0, 1, 30189313588089600), (1, 9, 1, 0, 9, -6704239880822400), (1, 9, 1, 8, 1, -6704239880822400), (1, 9, 9, 0, 1, -6704239880822400), (1, 17, 1, 0, 1, 30189313588089600), (9, 1, 1, 0, 9, -687960229219200), (9, 1, 1, 8, 1, 24604695256780800), (9, 1, 9, 0, 1, -687960229219200), (9, 9, 1, 0, 1, -687960229219200), (17, 1, 1, 0, 1, -88598485990425600), (1, 1, 1, 1, 16, 30189313588089600), (1, 1, 1, 9, 8, -6704239880822400), (1, 1, 1, 17, 0, 30189313588089600), (1, 1, 9, 1, 8, -6704239880822400), (1, 1, 9, 9, 0, -6704239880822400), (1, 1, 17, 1, 0, 30189313588089600), (1, 9, 1, 1, 8, -6704239880822400), (1, 9, 1, 9, 0, -6704239880822400), (1, 9, 9, 1, 0, -6704239880822400), (1, 17, 1, 1, 0, 30189313588089600), (9, 1, 1, 1, 8, 24604695256780800), (9, 1, 1, 9, 0, -687960229219200), (9, 1, 9, 1, 0, -687960229219200), (9, 9, 1, 1, 0, -687960229219200), (17, 1, 1, 1, 0, -88598485990425600), (2, 0, 0, 1, 17, -50315522646816000), (2, 0, 0, 9, 9, 11173733134704000), (2, 0, 0, 17, 1, -50315522646816000), (2, 0, 8, 1, 9, 11173733134704000), (2, 0, 8, 9, 1, 11173733134704000), (2, 0, 16, 1, 1, -50315522646816000), (2, 8, 0, 1, 9, 11173733134704000), (2, 8, 0, 9, 1, 11173733134704000), (2, 8, 8, 1, 1, 11173733134704000), (2, 16, 0, 1, 1, -50315522646816000), (10, 0, 0, 1, 9, -7877819095372800), (10, 0, 0, 9, 1, -7877819095372800), (10, 0, 8, 1, 1, -8822078233516800), (10, 8, 0, 1, 1, -8822078233516800), (18, 0, 0, 1, 1, 101872071589478400), (2, 0, 1, 0, 17, -50315522646816000), (2, 0, 1, 8, 9, 11173733134704000), (2, 0, 1, 16, 1, -50315522646816000), (2, 0, 9, 0, 9, 11173733134704000), (2, 0, 9, 8, 1, 11173733134704000), (2, 0, 17, 0, 1, -50315522646816000), (2, 8, 1, 0, 9, 11173733134704000), (2, 8, 1, 8, 1, 11173733134704000), (2, 8, 9, 0, 1, 11173733134704000), (2, 16, 1, 0, 1, -50315522646816000), (10, 0, 1, 0, 9, -7877819095372800), (10, 0, 1, 8, 1, -8822078233516800), (10, 0, 9, 0, 1, -7877819095372800), (10, 8, 1, 0, 1, -8822078233516800), (18, 0, 1, 0, 1, 101872071589478400), (2, 0, 1, 1, 16, -50315522646816000), (2, 0, 1, 9, 8, 11173733134704000), (2, 0, 1, 17, 0, -50315522646816000), (2, 0, 9, 1, 8, 11173733134704000), (2, 0, 9, 9, 0, 11173733134704000), (2, 0, 17, 1, 0, -50315522646816000), (2, 8, 1, 1, 8, 11173733134704000), (2, 8, 1, 9, 0, 11173733134704000), (2, 8, 9, 1, 0, 11173733134704000), (2, 16, 1, 1, 0, -50315522646816000), (10, 0, 1, 1, 8, -8822078233516800), (10, 0, 1, 9, 0, -7877819095372800), (10, 0, 9, 1, 0, -7877819095372800), (10, 8, 1, 1, 0, -8822078233516800), (18, 0, 1, 1, 0, 101872071589478400), (2, 1, 0, 0, 17, -50315522646816000), (2, 1, 0, 8, 9, 11173733134704000), (2, 1, 0, 16, 1, -50315522646816000), (2, 1, 8, 0, 9, 11173733134704000), (2, 1, 8, 8, 1, 11173733134704000), (2, 1, 16, 0, 1, -50315522646816000), (2, 9, 0, 0, 9, 11173733134704000), (2, 9, 0, 8, 1, 11173733134704000), (2, 9, 8, 0, 1, 11173733134704000), (2, 17, 0, 0, 1, -50315522646816000), (10, 1, 0, 0, 9, -7877819095372800), (10, 1, 0, 8, 1, -8822078233516800), (10, 1, 8, 0, 1, -8822078233516800), (10, 9, 0, 0, 1, -7877819095372800), (18, 1, 0, 0, 1, 101872071589478400), (2, 1, 0, 1, 16, -50315522646816000), (2, 1, 0, 9, 8, 11173733134704000), (2, 1, 0, 17, 0, -50315522646816000), (2, 1, 8, 1, 8, 11173733134704000), (2, 1, 8, 9, 0, 11173733134704000), (2, 1, 16, 1, 0, -50315522646816000), (2, 9, 0, 1, 8, 11173733134704000), (2, 9, 0, 9, 0, 11173733134704000), (2, 9, 8, 1, 0, 11173733134704000), (2, 17, 0, 1, 0, -50315522646816000), (10, 1, 0, 1, 8, -8822078233516800), (10, 1, 0, 9, 0, -7877819095372800), (10, 1, 8, 1, 0, -8822078233516800), (10, 9, 0, 1, 0, -7877819095372800), (18, 1, 0, 1, 0, 101872071589478400), (2, 1, 1, 0, 16, -50315522646816000), (2, 1, 1, 8, 8, 11173733134704000), (2, 1, 1, 16, 0, -50315522646816000), (2, 1, 9, 0, 8, 11173733134704000), (2, 1, 9, 8, 0, 11173733134704000), (2, 1, 17, 0, 0, -50315522646816000), (2, 9, 1, 0, 8, 11173733134704000), (2, 9, 1, 8, 0, 11173733134704000), (2, 9, 9, 0, 0, 11173733134704000), (2, 17, 1, 0, 0, -50315522646816000), (10, 1, 1, 0, 8, -8822078233516800), (10, 1, 1, 8, 0, -8822078233516800), (10, 1, 9, 0, 0, -7877819095372800), (10, 9, 1, 0, 0, -7877819095372800), (18, 1, 1, 0, 0, 101872071589478400), (3, 0, 0, 0, 17, 136081231222809600), (3, 0, 0, 8, 9, -55711289150496000), (3, 0, 0, 16, 1, 117276984957484800), (3, 0, 8, 0, 9, -55711289150496000), (3, 0, 8, 8, 1, 269788325184000), (3, 0, 16, 0, 1, 117276984957484800), (3, 8, 0, 0, 9, -55711289150496000), (3, 8, 0, 8, 1, 269788325184000), (3, 8, 8, 0, 1, 269788325184000), (3, 16, 0, 0, 1, 117276984957484800), (11, 0, 0, 0, 9, 91296369242265600), (11, 0, 0, 8, 1, -39146285984198400), (11, 0, 8, 0, 1, -39146285984198400), (11, 8, 0, 0, 1, -39146285984198400), (19, 0, 0, 0, 1, -46727337921868800), (3, 0, 0, 1, 16, 117276984957484800), (3, 0, 0, 9, 8, -55711289150496000), (3, 0, 0, 17, 0, 136081231222809600), (3, 0, 8, 1, 8, 269788325184000), (3, 0, 8, 9, 0, -55711289150496000), (3, 0, 16, 1, 0, 117276984957484800), (3, 8, 0, 1, 8, 269788325184000), (3, 8, 0, 9, 0, -55711289150496000), (3, 8, 8, 1, 0, 269788325184000), (3, 16, 0, 1, 0, 117276984957484800), (11, 0, 0, 1, 8, -39146285984198400), (11, 0, 0, 9, 0, 91296369242265600), (11, 0, 8, 1, 0, -39146285984198400), (11, 8, 0, 1, 0, -39146285984198400), (19, 0, 0, 1, 0, -46727337921868800), (3, 0, 1, 0, 16, 117276984957484800), (3, 0, 1, 8, 8, 269788325184000), (3, 0, 1, 16, 0, 117276984957484800), (3, 0, 9, 0, 8, -55711289150496000), (3, 0, 9, 8, 0, -55711289150496000), (3, 0, 17, 0, 0, 136081231222809600), (3, 8, 1, 0, 8, 269788325184000), (3, 8, 1, 8, 0, 269788325184000), (3, 8, 9, 0, 0, -55711289150496000), (3, 16, 1, 0, 0, 117276984957484800), (11, 0, 1, 0, 8, -39146285984198400), (11, 0, 1, 8, 0, -39146285984198400), (11, 0, 9, 0, 0, 91296369242265600), (11, 8, 1, 0, 0, -39146285984198400), (19, 0, 1, 0, 0, -46727337921868800), (3, 1, 0, 0, 16, 117276984957484800), (3, 1, 0, 8, 8, 269788325184000), (3, 1, 0, 16, 0, 117276984957484800), (3, 1, 8, 0, 8, 269788325184000), (3, 1, 8, 8, 0, 269788325184000), (3, 1, 16, 0, 0, 117276984957484800), (3, 9, 0, 0, 8, -55711289150496000), (3, 9, 0, 8, 0, -55711289150496000), (3, 9, 8, 0, 0, -55711289150496000), (3, 17, 0, 0, 0, 136081231222809600), (11, 1, 0, 0, 8, -39146285984198400), (11, 1, 0, 8, 0, -39146285984198400), (11, 1, 8, 0, 0, -39146285984198400), (11, 9, 0, 0, 0, 91296369242265600), (19, 1, 0, 0, 0, -46727337921868800), (4, 0, 0, 0, 16, -277989890269593600), (4, 0, 0, 8, 8, 47212956907200000), (4, 0, 0, 16, 0, -277989890269593600), (4, 0, 8, 0, 8, 47212956907200000), (4, 0, 8, 8, 0, 47212956907200000), (4, 0, 16, 0, 0, -277989890269593600), (4, 8, 0, 0, 8, 47212956907200000), (4, 8, 0, 8, 0, 47212956907200000), (4, 8, 8, 0, 0, 47212956907200000), (4, 16, 0, 0, 0, -277989890269593600), (12, 0, 0, 0, 8, 94749659804620800), (12, 0, 0, 8, 0, 94749659804620800), (12, 0, 8, 0, 0, 94749659804620800), (12, 8, 0, 0, 0, 94749659804620800), (20, 0, 0, 0, 0, -169696856540736000)]
private def n6L4V_triv_7 : List N6L4Tag := [(32, 0, 0, 0, 2, -1), (32, 0, 0, 2, 0, -1), (32, 0, 2, 0, 0, -1), (32, 2, 0, 0, 0, -1), (34, 0, 0, 0, 0, 4)]
private def n6L4Vc_triv_7 : List N6L4Tag := [(32, 0, 0, 0, 2, -4), (34, 0, 0, 0, 0, 4)]
private def n6L4U_triv_7 : List N6L4Tag := [(0, 1, 1, 1, 17, -45877504697539200), (0, 1, 1, 9, 9, -3271183442856000), (0, 1, 1, 17, 1, -45877504697539200), (0, 1, 9, 1, 9, -3271183442856000), (0, 1, 9, 9, 1, -3271183442856000), (0, 1, 17, 1, 1, -45877504697539200), (0, 9, 1, 1, 9, -3271183442856000), (0, 9, 1, 9, 1, -3271183442856000), (0, 9, 9, 1, 1, -3271183442856000), (0, 17, 1, 1, 1, -45877504697539200), (8, 1, 1, 1, 9, 2562989089248000), (8, 1, 1, 9, 1, 2562989089248000), (8, 1, 9, 1, 1, 2562989089248000), (8, 9, 1, 1, 1, 2562989089248000), (1, 0, 1, 1, 17, 68816257046308800), (1, 0, 1, 9, 9, 4906775164284000), (1, 0, 1, 17, 1, 68816257046308800), (1, 0, 9, 1, 9, 4906775164284000), (1, 0, 9, 9, 1, 4906775164284000), (1, 0, 17, 1, 1, 68816257046308800), (1, 8, 1, 1, 9, 4906775164284000), (1, 8, 1, 9, 1, 4906775164284000), (1, 8, 9, 1, 1, 4906775164284000), (1, 16, 1, 1, 1, 68816257046308800), (9, 0, 1, 1, 9, -3844483633872000), (9, 0, 1, 9, 1, -3844483633872000), (9, 0, 9, 1, 1, -3844483633872000), (9, 8, 1, 1, 1, 35504143594214400), (17, 0, 1, 1, 1, -139642437115238400), (1, 1, 0, 1, 17, 68816257046308800), (1, 1, 0, 9, 9, 4906775164284000), (1, 1, 0, 17, 1, 68816257046308800), (1, 1, 8, 1, 9, 4906775164284000), (1, 1, 8, 9, 1, 4906775164284000), (1, 1, 16, 1, 1, 68816257046308800), (1, 9, 0, 1, 9, 4906775164284000), (1, 9, 0, 9, 1, 4906775164284000), (1, 9, 8, 1, 1, 4906775164284000), (1, 17, 0, 1, 1, 68816257046308800), (9, 1, 0, 1, 9, -3844483633872000), (9, 1, 0, 9, 1, -3844483633872000), (9, 1, 8, 1, 1, 35504143594214400), (9, 9, 0, 1, 1, -3844483633872000), (17, 1, 0, 1, 1, -139642437115238400), (1, 1, 1, 0, 17, 68816257046308800), (1, 1, 1, 8, 9, 4906775164284000), (1, 1, 1, 16, 1, 68816257046308800), (1, 1, 9, 0, 9, 4906775164284000), (1, 1, 9, 8, 1, 4906775164284000), (1, 1, 17, 0, 1, 68816257046308800), (1, 9, 1, 0, 9, 4906775164284000), (1, 9, 1, 8, 1, 4906775164284000), (1, 9, 9, 0, 1, 4906775164284000), (1, 17, 1, 0, 1, 68816257046308800), (9, 1, 1, 0, 9, -3844483633872000), (9, 1, 1, 8, 1, 35504143594214400), (9, 1, 9, 0, 1, -3844483633872000), (9, 9, 1, 0, 1, -3844483633872000), (17, 1, 1, 0, 1, -139642437115238400), (1, 1, 1, 1, 16, 68816257046308800), (1, 1, 1, 9, 8, 4906775164284000), (1, 1, 1, 17, 0, 68816257046308800), (1, 1, 9, 1, 8, 4906775164284000), (1, 1, 9, 9, 0, 4906775164284000), (1, 1, 17, 1, 0, 68816257046308800), (1, 9, 1, 1, 8, 4906775164284000), (1, 9, 1, 9, 0, 4906775164284000), (1, 9, 9, 1, 0, 4906775164284000), (1, 17, 1, 1, 0, 68816257046308800), (9, 1, 1, 1, 8, 35504143594214400), (9, 1, 1, 9, 0, -3844483633872000), (9, 1, 9, 1, 0, -3844483633872000), (9, 9, 1, 1, 0, -3844483633872000), (17, 1, 1, 1, 0, -139642437115238400), (2, 0, 0, 1, 17, -114693761743848000), (2, 0, 0, 9, 9, -8177958607140000), (2, 0, 0, 17, 1, -114693761743848000), (2, 0, 8, 1, 9, -8177958607140000), (2, 0, 8, 9, 1, -8177958607140000), (2, 0, 16, 1, 1, -114693761743848000), (2, 8, 0, 1, 9, -8177958607140000), (2, 8, 0, 9, 1, -8177958607140000), (2, 8, 8, 1, 1, -7554073105152000), (2, 16, 0, 1, 1, -114693761743848000), (10, 0, 0, 1, 9, -35666016589324800), (10, 0, 0, 9, 1, -35666016589324800), (10, 0, 8, 1, 1, 30674932573420800), (10, 8, 0, 1, 1, 30674932573420800), (18, 0, 0, 1, 1, 138833072139686400), (2, 0, 1, 0, 17, -114693761743848000), (2, 0, 1, 8, 9, -8177958607140000), (2, 0, 1, 16, 1, -114693761743848000), (2, 0, 9, 0, 9, -8177958607140000), (2, 0, 9, 8, 1, -8177958607140000), (2, 0, 17, 0, 1, -114693761743848000), (2, 8, 1, 0, 9, -8177958607140000), (2, 8, 1, 8, 1, -7554073105152000), (2, 8, 9, 0, 1, -8177958607140000), (2, 16, 1, 0, 1, -114693761743848000), (10, 0, 1, 0, 9, -35666016589324800), (10, 0, 1, 8, 1, 30674932573420800), (10, 0, 9, 0, 1, -35666016589324800), (10, 8, 1, 0, 1, 30674932573420800), (18, 0, 1, 0, 1, 138833072139686400), (2, 0, 1, 1, 16, -114693761743848000), (2, 0, 1, 9, 8, -8177958607140000), (2, 0, 1, 17, 0, -114693761743848000), (2, 0, 9, 1, 8, -8177958607140000), (2, 0, 9, 9, 0, -8177958607140000), (2, 0, 17, 1, 0, -114693761743848000), (2, 8, 1, 1, 8, -7554073105152000), (2, 8, 1, 9, 0, -8177958607140000), (2, 8, 9, 1, 0, -8177958607140000), (2, 16, 1, 1, 0, -114693761743848000), (10, 0, 1, 1, 8, 30674932573420800), (10, 0, 1, 9, 0, -35666016589324800), (10, 0, 9, 1, 0, -35666016589324800), (10, 8, 1, 1, 0, 30674932573420800), (18, 0, 1, 1, 0, 138833072139686400), (2, 1, 0, 0, 17, -114693761743848000), (2, 1, 0, 8, 9, -8177958607140000), (2, 1, 0, 16, 1, -114693761743848000), (2, 1, 8, 0, 9, -8177958607140000), (2, 1, 8, 8, 1, -7554073105152000), (2, 1, 16, 0, 1, -114693761743848000), (2, 9, 0, 0, 9, -8177958607140000), (2, 9, 0, 8, 1, -8177958607140000), (2, 9, 8, 0, 1, -8177958607140000), (2, 17, 0, 0, 1, -114693761743848000), (10, 1, 0, 0, 9, -35666016589324800), (10, 1, 0, 8, 1, 30674932573420800), (10, 1, 8, 0, 1, 30674932573420800), (10, 9, 0, 0, 1, -35666016589324800), (18, 1, 0, 0, 1, 138833072139686400), (2, 1, 0, 1, 16, -114693761743848000), (2, 1, 0, 9, 8, -8177958607140000), (2, 1, 0, 17, 0, -114693761743848000), (2, 1, 8, 1, 8, -7554073105152000), (2, 1, 8, 9, 0, -8177958607140000), (2, 1, 16, 1, 0, -114693761743848000), (2, 9, 0, 1, 8, -8177958607140000), (2, 9, 0, 9, 0, -8177958607140000), (2, 9, 8, 1, 0, -8177958607140000), (2, 17, 0, 1, 0, -114693761743848000), (10, 1, 0, 1, 8, 30674932573420800), (10, 1, 0, 9, 0, -35666016589324800), (10, 1, 8, 1, 0, 30674932573420800), (10, 9, 0, 1, 0, -35666016589324800), (18, 1, 0, 1, 0, 138833072139686400), (2, 1, 1, 0, 16, -114693761743848000), (2, 1, 1, 8, 8, -7554073105152000), (2, 1, 1, 16, 0, -114693761743848000), (2, 1, 9, 0, 8, -8177958607140000), (2, 1, 9, 8, 0, -8177958607140000), (2, 1, 17, 0, 0, -114693761743848000), (2, 9, 1, 0, 8, -8177958607140000), (2, 9, 1, 8, 0, -8177958607140000), (2, 9, 9, 0, 0, -8177958607140000), (2, 17, 1, 0, 0, -114693761743848000), (10, 1, 1, 0, 8, 30674932573420800), (10, 1, 1, 8, 0, 30674932573420800), (10, 1, 9, 0, 0, -35666016589324800), (10, 9, 1, 0, 0, -35666016589324800), (18, 1, 1, 0, 0, 138833072139686400), (3, 0, 0, 0, 17, 277989890269593600), (3, 0, 0, 8, 9, -58274278239744000), (3, 0, 0, 16, 1, 282171609309945600), (3, 0, 8, 0, 9, -58274278239744000), (3, 0, 8, 8, 1, 57977511082041600), (3, 0, 16, 0, 1, 282171609309945600), (3, 8, 0, 0, 9, -58274278239744000), (3, 8, 0, 8, 1, 57977511082041600), (3, 8, 8, 0, 1, 57977511082041600), (3, 16, 0, 0, 1, 282171609309945600), (11, 0, 0, 0, 9, 295148427751296000), (11, 0, 0, 8, 1, -158446683380563200), (11, 0, 8, 0, 1, -158446683380563200), (11, 8, 0, 0, 1, -158446683380563200), (19, 0, 0, 0, 1, 35719974254361600), (3, 0, 0, 1, 16, 282171609309945600), (3, 0, 0, 9, 8, -58274278239744000), (3, 0, 0, 17, 0, 277989890269593600), (3, 0, 8, 1, 8, 57977511082041600), (3, 0, 8, 9, 0, -58274278239744000), (3, 0, 16, 1, 0, 282171609309945600), (3, 8, 0, 1, 8, 57977511082041600), (3, 8, 0, 9, 0, -58274278239744000), (3, 8, 8, 1, 0, 57977511082041600), (3, 16, 0, 1, 0, 282171609309945600), (11, 0, 0, 1, 8, -158446683380563200), (11, 0, 0, 9, 0, 295148427751296000), (11, 0, 8, 1, 0, -158446683380563200), (11, 8, 0, 1, 0, -158446683380563200), (19, 0, 0, 1, 0, 35719974254361600), (3, 0, 1, 0, 16, 282171609309945600), (3, 0, 1, 8, 8, 57977511082041600), (3, 0, 1, 16, 0, 282171609309945600), (3, 0, 9, 0, 8, -58274278239744000), (3, 0, 9, 8, 0, -58274278239744000), (3, 0, 17, 0, 0, 277989890269593600), (3, 8, 1, 0, 8, 57977511082041600), (3, 8, 1, 8, 0, 57977511082041600), (3, 8, 9, 0, 0, -58274278239744000), (3, 16, 1, 0, 0, 282171609309945600), (11, 0, 1, 0, 8, -158446683380563200), (11, 0, 1, 8, 0, -158446683380563200), (11, 0, 9, 0, 0, 295148427751296000), (11, 8, 1, 0, 0, -158446683380563200), (19, 0, 1, 0, 0, 35719974254361600), (3, 1, 0, 0, 16, 282171609309945600), (3, 1, 0, 8, 8, 57977511082041600), (3, 1, 0, 16, 0, 282171609309945600), (3, 1, 8, 0, 8, 57977511082041600), (3, 1, 8, 8, 0, 57977511082041600), (3, 1, 16, 0, 0, 282171609309945600), (3, 9, 0, 0, 8, -58274278239744000), (3, 9, 0, 8, 0, -58274278239744000), (3, 9, 8, 0, 0, -58274278239744000), (3, 17, 0, 0, 0, 277989890269593600), (11, 1, 0, 0, 8, -158446683380563200), (11, 1, 0, 8, 0, -158446683380563200), (11, 1, 8, 0, 0, -158446683380563200), (11, 9, 0, 0, 0, 295148427751296000), (19, 1, 0, 0, 0, 35719974254361600), (4, 0, 0, 0, 16, -716773622348851200), (4, 0, 0, 8, 8, 20719743374131200), (4, 0, 0, 16, 0, -716773622348851200), (4, 0, 8, 0, 8, 20719743374131200), (4, 0, 8, 8, 0, 20719743374131200), (4, 0, 16, 0, 0, -716773622348851200), (4, 8, 0, 0, 8, 20719743374131200), (4, 8, 0, 8, 0, 20719743374131200), (4, 8, 8, 0, 0, 20719743374131200), (4, 16, 0, 0, 0, -716773622348851200), (12, 0, 0, 0, 8, 284464810074009600), (12, 0, 0, 8, 0, 284464810074009600), (12, 0, 8, 0, 0, 284464810074009600), (12, 8, 0, 0, 0, 284464810074009600), (20, 0, 0, 0, 0, -604696807359288000)]
private def n6L4V_triv_8 : List N6L4Tag := [(18, 0, 0, 8, 8, 1), (18, 0, 8, 0, 8, 1), (18, 0, 8, 8, 0, 1), (18, 8, 0, 0, 8, 1), (18, 8, 0, 8, 0, 1), (18, 8, 8, 0, 0, 1), (34, 0, 0, 0, 0, -6)]
private def n6L4Vc_triv_8 : List N6L4Tag := [(18, 0, 0, 8, 8, 6), (34, 0, 0, 0, 0, -6)]
private def n6L4U_triv_8 : List N6L4Tag := [(0, 1, 1, 1, 17, -6535622177582400), (0, 1, 1, 9, 9, 53479874704076800), (0, 1, 1, 17, 1, -6535622177582400), (0, 1, 9, 1, 9, 53479874704076800), (0, 1, 9, 9, 1, 53479874704076800), (0, 1, 17, 1, 1, -6535622177582400), (0, 9, 1, 1, 9, 53479874704076800), (0, 9, 1, 9, 1, 53479874704076800), (0, 9, 9, 1, 1, 53479874704076800), (0, 17, 1, 1, 1, -6535622177582400), (8, 1, 1, 1, 9, 19721526570950400), (8, 1, 1, 9, 1, 19721526570950400), (8, 1, 9, 1, 1, 19721526570950400), (8, 9, 1, 1, 1, 19721526570950400), (16, 1, 1, 1, 1, 568713789487872000), (1, 0, 1, 1, 17, 9803433266373600), (1, 0, 1, 9, 9, -80219812056115200), (1, 0, 1, 17, 1, 9803433266373600), (1, 0, 9, 1, 9, -80219812056115200), (1, 0, 9, 9, 1, -80219812056115200), (1, 0, 17, 1, 1, 9803433266373600), (1, 8, 1, 1, 9, -80219812056115200), (1, 8, 1, 9, 1, -80219812056115200), (1, 8, 9, 1, 1, -80219812056115200), (1, 16, 1, 1, 1, 9803433266373600), (9, 0, 1, 1, 9, -29582289856425600), (9, 0, 1, 9, 1, -29582289856425600), (9, 0, 9, 1, 1, -29582289856425600), (9, 8, 1, 1, 1, 51691443105254400), (17, 0, 1, 1, 1, -893646848339481600), (1, 1, 0, 1, 17, 9803433266373600), (1, 1, 0, 9, 9, -80219812056115200), (1, 1, 0, 17, 1, 9803433266373600), (1, 1, 8, 1, 9, -80219812056115200), (1, 1, 8, 9, 1, -80219812056115200), (1, 1, 16, 1, 1, 9803433266373600), (1, 9, 0, 1, 9, -80219812056115200), (1, 9, 0, 9, 1, -80219812056115200), (1, 9, 8, 1, 1, -80219812056115200), (1, 17, 0, 1, 1, 9803433266373600), (9, 1, 0, 1, 9, -29582289856425600), (9, 1, 0, 9, 1, -29582289856425600), (9, 1, 8, 1, 1, 51691443105254400), (9, 9, 0, 1, 1, -29582289856425600), (17, 1, 0, 1, 1, -893646848339481600), (1, 1, 1, 0, 17, 9803433266373600), (1, 1, 1, 8, 9, -80219812056115200), (1, 1, 1, 16, 1, 9803433266373600), (1, 1, 9, 0, 9, -80219812056115200), (1, 1, 9, 8, 1, -80219812056115200), (1, 1, 17, 0, 1, 9803433266373600), (1, 9, 1, 0, 9, -80219812056115200), (1, 9, 1, 8, 1, -80219812056115200), (1, 9, 9, 0, 1, -80219812056115200), (1, 17, 1, 0, 1, 9803433266373600), (9, 1, 1, 0, 9, -29582289856425600), (9, 1, 1, 8, 1, 51691443105254400), (9, 1, 9, 0, 1, -29582289856425600), (9, 9, 1, 0, 1, -29582289856425600), (17, 1, 1, 0, 1, -893646848339481600), (1, 1, 1, 1, 16, 9803433266373600), (1, 1, 1, 9, 8, -80219812056115200), (1, 1, 1, 17, 0, 9803433266373600), (1, 1, 9, 1, 8, -80219812056115200), (1, 1, 9, 9, 0, -80219812056115200), (1, 1, 17, 1, 0, 9803433266373600), (1, 9, 1, 1, 8, -80219812056115200), (1, 9, 1, 9, 0, -80219812056115200), (1, 9, 9, 1, 0, -80219812056115200), (1, 17, 1, 1, 0, 9803433266373600), (9, 1, 1, 1, 8, 51691443105254400), (9, 1, 1, 9, 0, -29582289856425600), (9, 1, 9, 1, 0, -29582289856425600), (9, 9, 1, 1, 0, -29582289856425600), (17, 1, 1, 1, 0, -893646848339481600), (2, 0, 0, 1, 17, -16339055443956000), (2, 0, 0, 9, 9, 133699686760192000), (2, 0, 0, 17, 1, -16339055443956000), (2, 0, 8, 1, 9, 133699686760192000), (2, 0, 8, 9, 1, 133699686760192000), (2, 0, 16, 1, 1, -16339055443956000), (2, 8, 0, 1, 9, 133699686760192000), (2, 8, 0, 9, 1, 133699686760192000), (2, 8, 8, 1, 1, 56898357781305600), (2, 16, 0, 1, 1, -16339055443956000), (10, 0, 0, 1, 9, 33278389911446400), (10, 0, 0, 9, 1, 33278389911446400), (10, 0, 8, 1, 1, 34924098695068800), (10, 8, 0, 1, 1, 34924098695068800), (18, 0, 0, 1, 1, 1075619073676089600), (2, 0, 1, 0, 17, -16339055443956000), (2, 0, 1, 8, 9, 133699686760192000), (2, 0, 1, 16, 1, -16339055443956000), (2, 0, 9, 0, 9, 133699686760192000), (2, 0, 9, 8, 1, 133699686760192000), (2, 0, 17, 0, 1, -16339055443956000), (2, 8, 1, 0, 9, 133699686760192000), (2, 8, 1, 8, 1, 56898357781305600), (2, 8, 9, 0, 1, 133699686760192000), (2, 16, 1, 0, 1, -16339055443956000), (10, 0, 1, 0, 9, 33278389911446400), (10, 0, 1, 8, 1, 34924098695068800), (10, 0, 9, 0, 1, 33278389911446400), (10, 8, 1, 0, 1, 34924098695068800), (18, 0, 1, 0, 1, 1075619073676089600), (2, 0, 1, 1, 16, -16339055443956000), (2, 0, 1, 9, 8, 133699686760192000), (2, 0, 1, 17, 0, -16339055443956000), (2, 0, 9, 1, 8, 133699686760192000), (2, 0, 9, 9, 0, 133699686760192000), (2, 0, 17, 1, 0, -16339055443956000), (2, 8, 1, 1, 8, 56898357781305600), (2, 8, 1, 9, 0, 133699686760192000), (2, 8, 9, 1, 0, 133699686760192000), (2, 16, 1, 1, 0, -16339055443956000), (10, 0, 1, 1, 8, 34924098695068800), (10, 0, 1, 9, 0, 33278389911446400), (10, 0, 9, 1, 0, 33278389911446400), (10, 8, 1, 1, 0, 34924098695068800), (18, 0, 1, 1, 0, 1075619073676089600), (2, 1, 0, 0, 17, -16339055443956000), (2, 1, 0, 8, 9, 133699686760192000), (2, 1, 0, 16, 1, -16339055443956000), (2, 1, 8, 0, 9, 133699686760192000), (2, 1, 8, 8, 1, 56898357781305600), (2, 1, 16, 0, 1, -16339055443956000), (2, 9, 0, 0, 9, 133699686760192000), (2, 9, 0, 8, 1, 133699686760192000), (2, 9, 8, 0, 1, 133699686760192000), (2, 17, 0, 0, 1, -16339055443956000), (10, 1, 0, 0, 9, 33278389911446400), (10, 1, 0, 8, 1, 34924098695068800), (10, 1, 8, 0, 1, 34924098695068800), (10, 9, 0, 0, 1, 33278389911446400), (18, 1, 0, 0, 1, 1075619073676089600), (2, 1, 0, 1, 16, -16339055443956000), (2, 1, 0, 9, 8, 133699686760192000), (2, 1, 0, 17, 0, -16339055443956000), (2, 1, 8, 1, 8, 56898357781305600), (2, 1, 8, 9, 0, 133699686760192000), (2, 1, 16, 1, 0, -16339055443956000), (2, 9, 0, 1, 8, 133699686760192000), (2, 9, 0, 9, 0, 133699686760192000), (2, 9, 8, 1, 0, 133699686760192000), (2, 17, 0, 1, 0, -16339055443956000), (10, 1, 0, 1, 8, 34924098695068800), (10, 1, 0, 9, 0, 33278389911446400), (10, 1, 8, 1, 0, 34924098695068800), (10, 9, 0, 1, 0, 33278389911446400), (18, 1, 0, 1, 0, 1075619073676089600), (2, 1, 1, 0, 16, -16339055443956000), (2, 1, 1, 8, 8, 56898357781305600), (2, 1, 1, 16, 0, -16339055443956000), (2, 1, 9, 0, 8, 133699686760192000), (2, 1, 9, 8, 0, 133699686760192000), (2, 1, 17, 0, 0, -16339055443956000), (2, 9, 1, 0, 8, 133699686760192000), (2, 9, 1, 8, 0, 133699686760192000), (2, 9, 9, 0, 0, 133699686760192000), (2, 17, 1, 0, 0, -16339055443956000), (10, 1, 1, 0, 8, 34924098695068800), (10, 1, 1, 8, 0, 34924098695068800), (10, 1, 9, 0, 0, 33278389911446400), (10, 9, 1, 0, 0, 33278389911446400), (18, 1, 1, 0, 0, 1075619073676089600), (3, 0, 0, 0, 17, 101872071589478400), (3, 0, 0, 8, 9, -231937023160684800), (3, 0, 0, 16, 1, 58557555981187200), (3, 0, 8, 0, 9, -231937023160684800), (3, 0, 8, 8, 1, -75028133233670400), (3, 0, 16, 0, 1, 58557555981187200), (3, 8, 0, 0, 9, -231937023160684800), (3, 8, 0, 8, 1, -75028133233670400), (3, 8, 8, 0, 1, -75028133233670400), (3, 16, 0, 0, 1, 58557555981187200), (11, 0, 0, 0, 9, 77159461002624000), (11, 0, 0, 8, 1, -283210294361904000), (11, 0, 8, 0, 1, -283210294361904000), (11, 8, 0, 0, 1, -283210294361904000), (19, 0, 0, 0, 1, -1081365565002508800), (3, 0, 0, 1, 16, 58557555981187200), (3, 0, 0, 9, 8, -231937023160684800), (3, 0, 0, 17, 0, 101872071589478400), (3, 0, 8, 1, 8, -75028133233670400), (3, 0, 8, 9, 0, -231937023160684800), (3, 0, 16, 1, 0, 58557555981187200), (3, 8, 0, 1, 8, -75028133233670400), (3, 8, 0, 9, 0, -231937023160684800), (3, 8, 8, 1, 0, -75028133233670400), (3, 16, 0, 1, 0, 58557555981187200), (11, 0, 0, 1, 8, -283210294361904000), (11, 0, 0, 9, 0, 77159461002624000), (11, 0, 8, 1, 0, -283210294361904000), (11, 8, 0, 1, 0, -283210294361904000), (19, 0, 0, 1, 0, -1081365565002508800), (3, 0, 1, 0, 16, 58557555981187200), (3, 0, 1, 8, 8, -75028133233670400), (3, 0, 1, 16, 0, 58557555981187200), (3, 0, 9, 0, 8, -231937023160684800), (3, 0, 9, 8, 0, -231937023160684800), (3, 0, 17, 0, 0, 101872071589478400), (3, 8, 1, 0, 8, -75028133233670400), (3, 8, 1, 8, 0, -75028133233670400), (3, 8, 9, 0, 0, -231937023160684800), (3, 16, 1, 0, 0, 58557555981187200), (11, 0, 1, 0, 8, -283210294361904000), (11, 0, 1, 8, 0, -283210294361904000), (11, 0, 9, 0, 0, 77159461002624000), (11, 8, 1, 0, 0, -283210294361904000), (19, 0, 1, 0, 0, -1081365565002508800), (3, 1, 0, 0, 16, 58557555981187200), (3, 1, 0, 8, 8, -75028133233670400), (3, 1, 0, 16, 0, 58557555981187200), (3, 1, 8, 0, 8, -75028133233670400), (3, 1, 8, 8, 0, -75028133233670400), (3, 1, 16, 0, 0, 58557555981187200), (3, 9, 0, 0, 8, -231937023160684800), (3, 9, 0, 8, 0, -231937023160684800), (3, 9, 8, 0, 0, -231937023160684800), (3, 17, 0, 0, 0, 101872071589478400), (11, 1, 0, 0, 8, -283210294361904000), (11, 1, 0, 8, 0, -283210294361904000), (11, 1, 8, 0, 0, -283210294361904000), (11, 9, 0, 0, 0, 77159461002624000), (19, 1, 0, 0, 0, -1081365565002508800), (4, 0, 0, 0, 16, -138833072139686400), (4, 0, 0, 8, 8, 243429165902647200), (4, 0, 0, 16, 0, -138833072139686400), (4, 0, 8, 0, 8, 243429165902647200), (4, 0, 8, 8, 0, 243429165902647200), (4, 0, 16, 0, 0, -138833072139686400), (4, 8, 0, 0, 8, 243429165902647200), (4, 8, 0, 8, 0, 243429165902647200), (4, 8, 8, 0, 0, 243429165902647200), (4, 16, 0, 0, 0, -138833072139686400), (12, 0, 0, 0, 8, 416876920074316800), (12, 0, 0, 8, 0, 416876920074316800), (12, 0, 8, 0, 0, 416876920074316800), (12, 8, 0, 0, 0, 416876920074316800), (20, 0, 0, 0, 0, 732505756627713600)]
private def n6L4V_triv_9 : List N6L4Tag := [(16, 1, 1, 8, 8, 1), (16, 1, 8, 1, 8, 1), (16, 1, 8, 8, 1, 1), (16, 8, 1, 1, 8, 1), (16, 8, 1, 8, 1, 1), (16, 8, 8, 1, 1, 1), (34, 0, 0, 0, 0, -6)]
private def n6L4Vc_triv_9 : List N6L4Tag := [(16, 1, 1, 8, 8, 6), (34, 0, 0, 0, 0, -6)]
private def n6L4U_triv_9 : List N6L4Tag := [(0, 1, 1, 9, 9, 8834315741552896), (0, 1, 9, 1, 9, 8834315741552896), (0, 1, 9, 9, 1, 8834315741552896), (0, 9, 1, 1, 9, 8834315741552896), (0, 9, 1, 9, 1, 8834315741552896), (0, 9, 9, 1, 1, 8834315741552896), (8, 1, 1, 1, 9, -3492130127159520), (8, 1, 1, 9, 1, -3492130127159520), (8, 1, 9, 1, 1, -3492130127159520), (8, 9, 1, 1, 1, -3492130127159520), (16, 1, 1, 1, 1, -14001481279968000), (1, 0, 1, 9, 9, -13251473612329344), (1, 0, 9, 1, 9, -13251473612329344), (1, 0, 9, 9, 1, -13251473612329344), (1, 8, 1, 1, 9, -13251473612329344), (1, 8, 1, 9, 1, -13251473612329344), (1, 8, 9, 1, 1, -13251473612329344), (9, 0, 1, 1, 9, 5238195190739280), (9, 0, 1, 9, 1, 5238195190739280), (9, 0, 9, 1, 1, 5238195190739280), (9, 8, 1, 1, 1, 13213356265334400), (17, 0, 1, 1, 1, -18831225097843200), (1, 1, 0, 9, 9, -13251473612329344), (1, 1, 8, 1, 9, -13251473612329344), (1, 1, 8, 9, 1, -13251473612329344), (1, 9, 0, 1, 9, -13251473612329344), (1, 9, 0, 9, 1, -13251473612329344), (1, 9, 8, 1, 1, -13251473612329344), (9, 1, 0, 1, 9, 5238195190739280), (9, 1, 0, 9, 1, 5238195190739280), (9, 1, 8, 1, 1, 13213356265334400), (9, 9, 0, 1, 1, 5238195190739280), (17, 1, 0, 1, 1, -18831225097843200), (1, 1, 1, 8, 9, -13251473612329344), (1, 1, 9, 0, 9, -13251473612329344), (1, 1, 9, 8, 1, -13251473612329344), (1, 9, 1, 0, 9, -13251473612329344), (1, 9, 1, 8, 1, -13251473612329344), (1, 9, 9, 0, 1, -13251473612329344), (9, 1, 1, 0, 9, 5238195190739280), (9, 1, 1, 8, 1, 13213356265334400), (9, 1, 9, 0, 1, 5238195190739280), (9, 9, 1, 0, 1, 5238195190739280), (17, 1, 1, 0, 1, -18831225097843200), (1, 1, 1, 9, 8, -13251473612329344), (1, 1, 9, 1, 8, -13251473612329344), (1, 1, 9, 9, 0, -13251473612329344), (1, 9, 1, 1, 8, -13251473612329344), (1, 9, 1, 9, 0, -13251473612329344), (1, 9, 9, 1, 0, -13251473612329344), (9, 1, 1, 1, 8, 13213356265334400), (9, 1, 1, 9, 0, 5238195190739280), (9, 1, 9, 1, 0, 5238195190739280), (9, 9, 1, 1, 0, 5238195190739280), (17, 1, 1, 1, 0, -18831225097843200), (2, 0, 0, 9, 9, 22085789353882240), (2, 0, 8, 1, 9, 22085789353882240), (2, 0, 8, 9, 1, 22085789353882240), (2, 8, 0, 1, 9, 22085789353882240), (2, 8, 0, 9, 1, 22085789353882240), (2, 8, 8, 1, 1, 29325990947500800), (10, 0, 0, 1, 9, 310256573961600), (10, 0, 0, 9, 1, 310256573961600), (10, 0, 8, 1, 1, -32725323844819200), (10, 8, 0, 1, 1, -32725323844819200), (18, 0, 0, 1, 1, 56898357781305600), (2, 0, 1, 8, 9, 22085789353882240), (2, 0, 9, 0, 9, 22085789353882240), (2, 0, 9, 8, 1, 22085789353882240), (2, 8, 1, 0, 9, 22085789353882240), (2, 8, 1, 8, 1, 29325990947500800), (2, 8, 9, 0, 1, 22085789353882240), (10, 0, 1, 0, 9, 310256573961600), (10, 0, 1, 8, 1, -32725323844819200), (10, 0, 9, 0, 1, 310256573961600), (10, 8, 1, 0, 1, -32725323844819200), (18, 0, 1, 0, 1, 56898357781305600), (2, 0, 1, 9, 8, 22085789353882240), (2, 0, 9, 1, 8, 22085789353882240), (2, 0, 9, 9, 0, 22085789353882240), (2, 8, 1, 1, 8, 29325990947500800), (2, 8, 1, 9, 0, 22085789353882240), (2, 8, 9, 1, 0, 22085789353882240), (10, 0, 1, 1, 8, -32725323844819200), (10, 0, 1, 9, 0, 310256573961600), (10, 0, 9, 1, 0, 310256573961600), (10, 8, 1, 1, 0, -32725323844819200), (18, 0, 1, 1, 0, 56898357781305600), (2, 1, 0, 8, 9, 22085789353882240), (2, 1, 8, 0, 9, 22085789353882240), (2, 1, 8, 8, 1, 29325990947500800), (2, 9, 0, 0, 9, 22085789353882240), (2, 9, 0, 8, 1, 22085789353882240), (2, 9, 8, 0, 1, 22085789353882240), (10, 1, 0, 0, 9, 310256573961600), (10, 1, 0, 8, 1, -32725323844819200), (10, 1, 8, 0, 1, -32725323844819200), (10, 9, 0, 0, 1, 310256573961600), (18, 1, 0, 0, 1, 56898357781305600), (2, 1, 0, 9, 8, 22085789353882240), (2, 1, 8, 1, 8, 29325990947500800), (2, 1, 8, 9, 0, 22085789353882240), (2, 9, 0, 1, 8, 22085789353882240), (2, 9, 0, 9, 0, 22085789353882240), (2, 9, 8, 1, 0, 22085789353882240), (10, 1, 0, 1, 8, -32725323844819200), (10, 1, 0, 9, 0, 310256573961600), (10, 1, 8, 1, 0, -32725323844819200), (10, 9, 0, 1, 0, 310256573961600), (18, 1, 0, 1, 0, 56898357781305600), (2, 1, 1, 8, 8, 29325990947500800), (2, 1, 9, 0, 8, 22085789353882240), (2, 1, 9, 8, 0, 22085789353882240), (2, 9, 1, 0, 8, 22085789353882240), (2, 9, 1, 8, 0, 22085789353882240), (2, 9, 9, 0, 0, 22085789353882240), (10, 1, 1, 0, 8, -32725323844819200), (10, 1, 1, 8, 0, -32725323844819200), (10, 1, 9, 0, 0, 310256573961600), (10, 9, 1, 0, 0, 310256573961600), (18, 1, 1, 0, 0, 56898357781305600), (3, 0, 0, 0, 17, 11173733134704000), (3, 0, 0, 8, 9, -57127677857712000), (3, 0, 0, 16, 1, 2050391271398400), (3, 0, 8, 0, 9, -57127677857712000), (3, 0, 8, 8, 1, -42478171800220800), (3, 0, 16, 0, 1, 2050391271398400), (3, 8, 0, 0, 9, -57127677857712000), (3, 8, 0, 8, 1, -42478171800220800), (3, 8, 8, 0, 1, -42478171800220800), (3, 16, 0, 0, 1, 2050391271398400), (11, 0, 0, 0, 9, -25575933227443200), (11, 0, 0, 8, 1, 42491661216480000), (11, 0, 8, 0, 1, 42491661216480000), (11, 8, 0, 0, 1, 42491661216480000), (19, 0, 0, 0, 1, -98688569352307200), (3, 0, 0, 1, 16, 2050391271398400), (3, 0, 0, 9, 8, -57127677857712000), (3, 0, 0, 17, 0, 11173733134704000), (3, 0, 8, 1, 8, -42478171800220800), (3, 0, 8, 9, 0, -57127677857712000), (3, 0, 16, 1, 0, 2050391271398400), (3, 8, 0, 1, 8, -42478171800220800), (3, 8, 0, 9, 0, -57127677857712000), (3, 8, 8, 1, 0, -42478171800220800), (3, 16, 0, 1, 0, 2050391271398400), (11, 0, 0, 1, 8, 42491661216480000), (11, 0, 0, 9, 0, -25575933227443200), (11, 0, 8, 1, 0, 42491661216480000), (11, 8, 0, 1, 0, 42491661216480000), (19, 0, 0, 1, 0, -98688569352307200), (3, 0, 1, 0, 16, 2050391271398400), (3, 0, 1, 8, 8, -42478171800220800), (3, 0, 1, 16, 0, 2050391271398400), (3, 0, 9, 0, 8, -57127677857712000), (3, 0, 9, 8, 0, -57127677857712000), (3, 0, 17, 0, 0, 11173733134704000), (3, 8, 1, 0, 8, -42478171800220800), (3, 8, 1, 8, 0, -42478171800220800), (3, 8, 9, 0, 0, -57127677857712000), (3, 16, 1, 0, 0, 2050391271398400), (11, 0, 1, 0, 8, 42491661216480000), (11, 0, 1, 8, 0, 42491661216480000), (11, 0, 9, 0, 0, -25575933227443200), (11, 8, 1, 0, 0, 42491661216480000), (19, 0, 1, 0, 0, -98688569352307200), (3, 1, 0, 0, 16, 2050391271398400), (3, 1, 0, 8, 8, -42478171800220800), (3, 1, 0, 16, 0, 2050391271398400), (3, 1, 8, 0, 8, -42478171800220800), (3, 1, 8, 8, 0, -42478171800220800), (3, 1, 16, 0, 0, 2050391271398400), (3, 9, 0, 0, 8, -57127677857712000), (3, 9, 0, 8, 0, -57127677857712000), (3, 9, 8, 0, 0, -57127677857712000), (3, 17, 0, 0, 0, 11173733134704000), (11, 1, 0, 0, 8, 42491661216480000), (11, 1, 0, 8, 0, 42491661216480000), (11, 1, 8, 0, 0, 42491661216480000), (11, 9, 0, 0, 0, -25575933227443200), (19, 1, 0, 0, 0, -98688569352307200), (4, 0, 0, 0, 16, 7554073105152000), (4, 0, 0, 8, 8, 74353662420710400), (4, 0, 0, 16, 0, 7554073105152000), (4, 0, 8, 0, 8, 74353662420710400), (4, 0, 8, 8, 0, 74353662420710400), (4, 0, 16, 0, 0, 7554073105152000), (4, 8, 0, 0, 8, 74353662420710400), (4, 8, 0, 8, 0, 74353662420710400), (4, 8, 8, 0, 0, 74353662420710400), (4, 16, 0, 0, 0, 7554073105152000), (12, 0, 0, 0, 8, -5611597163827200), (12, 0, 0, 8, 0, -5611597163827200), (12, 0, 8, 0, 0, -5611597163827200), (12, 8, 0, 0, 0, -5611597163827200), (20, 0, 0, 0, 0, 120910406868619200)]
private def n6L4V_triv_10 : List N6L4Tag := [(32, 0, 0, 1, 1, -1), (32, 0, 1, 0, 1, -1), (32, 0, 1, 1, 0, -1), (32, 1, 0, 0, 1, -1), (32, 1, 0, 1, 0, -1), (32, 1, 1, 0, 0, -1), (34, 0, 0, 0, 0, 6)]
private def n6L4Vc_triv_10 : List N6L4Tag := [(32, 0, 0, 1, 1, -6), (34, 0, 0, 0, 0, 6)]
private def n6L4U_triv_10 : List N6L4Tag := [(0, 1, 1, 1, 17, 2569733797377600), (0, 1, 1, 9, 9, -28503136555689600), (0, 1, 1, 17, 1, 2569733797377600), (0, 1, 9, 1, 9, -28503136555689600), (0, 1, 9, 9, 1, -28503136555689600), (0, 1, 17, 1, 1, 2569733797377600), (0, 9, 1, 1, 9, -28503136555689600), (0, 9, 1, 9, 1, -28503136555689600), (0, 9, 9, 1, 1, -28503136555689600), (0, 17, 1, 1, 1, 2569733797377600), (8, 1, 1, 1, 9, 6059736646252800), (8, 1, 1, 9, 1, 6059736646252800), (8, 1, 9, 1, 1, 6059736646252800), (8, 9, 1, 1, 1, 6059736646252800), (1, 0, 1, 1, 17, -3854600696066400), (1, 0, 1, 9, 9, 42754704833534400), (1, 0, 1, 17, 1, -3854600696066400), (1, 0, 9, 1, 9, 42754704833534400), (1, 0, 9, 9, 1, 42754704833534400), (1, 0, 17, 1, 1, -3854600696066400), (1, 8, 1, 1, 9, 42754704833534400), (1, 8, 1, 9, 1, 42754704833534400), (1, 8, 9, 1, 1, 42754704833534400), (1, 16, 1, 1, 1, -3854600696066400), (9, 0, 1, 1, 9, -9089604969379200), (9, 0, 1, 9, 1, -9089604969379200), (9, 0, 9, 1, 1, -9089604969379200), (9, 8, 1, 1, 1, -33130006332595200), (17, 0, 1, 1, 1, 123958742477875200), (1, 1, 0, 1, 17, -3854600696066400), (1, 1, 0, 9, 9, 42754704833534400), (1, 1, 0, 17, 1, -3854600696066400), (1, 1, 8, 1, 9, 42754704833534400), (1, 1, 8, 9, 1, 42754704833534400), (1, 1, 16, 1, 1, -3854600696066400), (1, 9, 0, 1, 9, 42754704833534400), (1, 9, 0, 9, 1, 42754704833534400), (1, 9, 8, 1, 1, 42754704833534400), (1, 17, 0, 1, 1, -3854600696066400), (9, 1, 0, 1, 9, -9089604969379200), (9, 1, 0, 9, 1, -9089604969379200), (9, 1, 8, 1, 1, -33130006332595200), (9, 9, 0, 1, 1, -9089604969379200), (17, 1, 0, 1, 1, 123958742477875200), (1, 1, 1, 0, 17, -3854600696066400), (1, 1, 1, 8, 9, 42754704833534400), (1, 1, 1, 16, 1, -3854600696066400), (1, 1, 9, 0, 9, 42754704833534400), (1, 1, 9, 8, 1, 42754704833534400), (1, 1, 17, 0, 1, -3854600696066400), (1, 9, 1, 0, 9, 42754704833534400), (1, 9, 1, 8, 1, 42754704833534400), (1, 9, 9, 0, 1, 42754704833534400), (1, 17, 1, 0, 1, -3854600696066400), (9, 1, 1, 0, 9, -9089604969379200), (9, 1, 1, 8, 1, -33130006332595200), (9, 1, 9, 0, 1, -9089604969379200), (9, 9, 1, 0, 1, -9089604969379200), (17, 1, 1, 0, 1, 123958742477875200), (1, 1, 1, 1, 16, -3854600696066400), (1, 1, 1, 9, 8, 42754704833534400), (1, 1, 1, 17, 0, -3854600696066400), (1, 1, 9, 1, 8, 42754704833534400), (1, 1, 9, 9, 0, 42754704833534400), (1, 1, 17, 1, 0, -3854600696066400), (1, 9, 1, 1, 8, 42754704833534400), (1, 9, 1, 9, 0, 42754704833534400), (1, 9, 9, 1, 0, 42754704833534400), (1, 17, 1, 1, 0, -3854600696066400), (9, 1, 1, 1, 8, -33130006332595200), (9, 1, 1, 9, 0, -9089604969379200), (9, 1, 9, 1, 0, -9089604969379200), (9, 9, 1, 1, 0, -9089604969379200), (17, 1, 1, 1, 0, 123958742477875200), (2, 0, 0, 1, 17, 6424334493444000), (2, 0, 0, 9, 9, -71257841389224000), (2, 0, 0, 17, 1, 6424334493444000), (2, 0, 8, 1, 9, -71257841389224000), (2, 0, 8, 9, 1, -71257841389224000), (2, 0, 16, 1, 1, 6424334493444000), (2, 8, 0, 1, 9, -71257841389224000), (2, 8, 0, 9, 1, -71257841389224000), (2, 8, 8, 1, 1, -74353662420710400), (2, 16, 0, 1, 1, 6424334493444000), (10, 0, 0, 1, 9, -1834560611251200), (10, 0, 0, 9, 1, -1834560611251200), (10, 0, 8, 1, 1, 67811295534998400), (10, 8, 0, 1, 1, 67811295534998400), (18, 0, 0, 1, 1, -243429165902647200), (2, 0, 1, 0, 17, 6424334493444000), (2, 0, 1, 8, 9, -71257841389224000), (2, 0, 1, 16, 1, 6424334493444000), (2, 0, 9, 0, 9, -71257841389224000), (2, 0, 9, 8, 1, -71257841389224000), (2, 0, 17, 0, 1, 6424334493444000), (2, 8, 1, 0, 9, -71257841389224000), (2, 8, 1, 8, 1, -74353662420710400), (2, 8, 9, 0, 1, -71257841389224000), (2, 16, 1, 0, 1, 6424334493444000), (10, 0, 1, 0, 9, -1834560611251200), (10, 0, 1, 8, 1, 67811295534998400), (10, 0, 9, 0, 1, -1834560611251200), (10, 8, 1, 0, 1, 67811295534998400), (18, 0, 1, 0, 1, -243429165902647200), (2, 0, 1, 1, 16, 6424334493444000), (2, 0, 1, 9, 8, -71257841389224000), (2, 0, 1, 17, 0, 6424334493444000), (2, 0, 9, 1, 8, -71257841389224000), (2, 0, 9, 9, 0, -71257841389224000), (2, 0, 17, 1, 0, 6424334493444000), (2, 8, 1, 1, 8, -74353662420710400), (2, 8, 1, 9, 0, -71257841389224000), (2, 8, 9, 1, 0, -71257841389224000), (2, 16, 1, 1, 0, 6424334493444000), (10, 0, 1, 1, 8, 67811295534998400), (10, 0, 1, 9, 0, -1834560611251200), (10, 0, 9, 1, 0, -1834560611251200), (10, 8, 1, 1, 0, 67811295534998400), (18, 0, 1, 1, 0, -243429165902647200), (2, 1, 0, 0, 17, 6424334493444000), (2, 1, 0, 8, 9, -71257841389224000), (2, 1, 0, 16, 1, 6424334493444000), (2, 1, 8, 0, 9, -71257841389224000), (2, 1, 8, 8, 1, -74353662420710400), (2, 1, 16, 0, 1, 6424334493444000), (2, 9, 0, 0, 9, -71257841389224000), (2, 9, 0, 8, 1, -71257841389224000), (2, 9, 8, 0, 1, -71257841389224000), (2, 17, 0, 0, 1, 6424334493444000), (10, 1, 0, 0, 9, -1834560611251200), (10, 1, 0, 8, 1, 67811295534998400), (10, 1, 8, 0, 1, 67811295534998400), (10, 9, 0, 0, 1, -1834560611251200), (18, 1, 0, 0, 1, -243429165902647200), (2, 1, 0, 1, 16, 6424334493444000), (2, 1, 0, 9, 8, -71257841389224000), (2, 1, 0, 17, 0, 6424334493444000), (2, 1, 8, 1, 8, -74353662420710400), (2, 1, 8, 9, 0, -71257841389224000), (2, 1, 16, 1, 0, 6424334493444000), (2, 9, 0, 1, 8, -71257841389224000), (2, 9, 0, 9, 0, -71257841389224000), (2, 9, 8, 1, 0, -71257841389224000), (2, 17, 0, 1, 0, 6424334493444000), (10, 1, 0, 1, 8, 67811295534998400), (10, 1, 0, 9, 0, -1834560611251200), (10, 1, 8, 1, 0, 67811295534998400), (10, 9, 0, 1, 0, -1834560611251200), (18, 1, 0, 1, 0, -243429165902647200), (2, 1, 1, 0, 16, 6424334493444000), (2, 1, 1, 8, 8, -74353662420710400), (2, 1, 1, 16, 0, 6424334493444000), (2, 1, 9, 0, 8, -71257841389224000), (2, 1, 9, 8, 0, -71257841389224000), (2, 1, 17, 0, 0, 6424334493444000), (2, 9, 1, 0, 8, -71257841389224000), (2, 9, 1, 8, 0, -71257841389224000), (2, 9, 9, 0, 0, -71257841389224000), (2, 17, 1, 0, 0, 6424334493444000), (10, 1, 1, 0, 8, 67811295534998400), (10, 1, 1, 8, 0, 67811295534998400), (10, 1, 9, 0, 0, -1834560611251200), (10, 9, 1, 0, 0, -1834560611251200), (18, 1, 1, 0, 0, -243429165902647200), (3, 0, 0, 0, 17, -47212956907200000), (3, 0, 0, 8, 9, 180286048304208000), (3, 0, 0, 16, 1, -22055195583792000), (3, 0, 8, 0, 9, 180286048304208000), (3, 0, 8, 8, 1, 106822687356604800), (3, 0, 16, 0, 1, -22055195583792000), (3, 8, 0, 0, 9, 180286048304208000), (3, 8, 0, 8, 1, 106822687356604800), (3, 8, 8, 0, 1, 106822687356604800), (3, 16, 0, 0, 1, -22055195583792000), (11, 0, 0, 0, 9, 25629890892480000), (11, 0, 0, 8, 1, -61606164055766400), (11, 0, 8, 0, 1, -61606164055766400), (11, 8, 0, 0, 1, -61606164055766400), (19, 0, 0, 0, 1, 354339986296665600), (3, 0, 0, 1, 16, -22055195583792000), (3, 0, 0, 9, 8, 180286048304208000), (3, 0, 0, 17, 0, -47212956907200000), (3, 0, 8, 1, 8, 106822687356604800), (3, 0, 8, 9, 0, 180286048304208000), (3, 0, 16, 1, 0, -22055195583792000), (3, 8, 0, 1, 8, 106822687356604800), (3, 8, 0, 9, 0, 180286048304208000), (3, 8, 8, 1, 0, 106822687356604800), (3, 16, 0, 1, 0, -22055195583792000), (11, 0, 0, 1, 8, -61606164055766400), (11, 0, 0, 9, 0, 25629890892480000), (11, 0, 8, 1, 0, -61606164055766400), (11, 8, 0, 1, 0, -61606164055766400), (19, 0, 0, 1, 0, 354339986296665600), (3, 0, 1, 0, 16, -22055195583792000), (3, 0, 1, 8, 8, 106822687356604800), (3, 0, 1, 16, 0, -22055195583792000), (3, 0, 9, 0, 8, 180286048304208000), (3, 0, 9, 8, 0, 180286048304208000), (3, 0, 17, 0, 0, -47212956907200000), (3, 8, 1, 0, 8, 106822687356604800), (3, 8, 1, 8, 0, 106822687356604800), (3, 8, 9, 0, 0, 180286048304208000), (3, 16, 1, 0, 0, -22055195583792000), (11, 0, 1, 0, 8, -61606164055766400), (11, 0, 1, 8, 0, -61606164055766400), (11, 0, 9, 0, 0, 25629890892480000), (11, 8, 1, 0, 0, -61606164055766400), (19, 0, 1, 0, 0, 354339986296665600), (3, 1, 0, 0, 16, -22055195583792000), (3, 1, 0, 8, 8, 106822687356604800), (3, 1, 0, 16, 0, -22055195583792000), (3, 1, 8, 0, 8, 106822687356604800), (3, 1, 8, 8, 0, 106822687356604800), (3, 1, 16, 0, 0, -22055195583792000), (3, 9, 0, 0, 8, 180286048304208000), (3, 9, 0, 8, 0, 180286048304208000), (3, 9, 8, 0, 0, 180286048304208000), (3, 17, 0, 0, 0, -47212956907200000), (11, 1, 0, 0, 8, -61606164055766400), (11, 1, 0, 8, 0, -61606164055766400), (11, 1, 8, 0, 0, -61606164055766400), (11, 9, 0, 0, 0, 25629890892480000), (19, 1, 0, 0, 0, 354339986296665600), (4, 0, 0, 0, 16, 20719743374131200), (4, 0, 0, 8, 8, -215183168166758400), (4, 0, 0, 16, 0, 20719743374131200), (4, 0, 8, 0, 8, -215183168166758400), (4, 0, 8, 8, 0, -215183168166758400), (4, 0, 16, 0, 0, 20719743374131200), (4, 8, 0, 0, 8, -215183168166758400), (4, 8, 0, 8, 0, -215183168166758400), (4, 8, 8, 0, 0, -215183168166758400), (4, 16, 0, 0, 0, 20719743374131200), (12, 0, 0, 0, 8, -49533136503782400), (12, 0, 0, 8, 0, -49533136503782400), (12, 0, 8, 0, 0, -49533136503782400), (12, 8, 0, 0, 0, -49533136503782400), (20, 0, 0, 0, 0, -349694299431153600)]
private def n6L4V_triv_11 : List N6L4Tag := [(17, 0, 0, 8, 9, 1), (17, 0, 0, 9, 8, 1), (17, 0, 8, 0, 9, 1), (17, 0, 9, 0, 8, 1), (17, 0, 8, 9, 0, 1), (17, 0, 9, 8, 0, 1), (17, 8, 0, 0, 9, 1), (17, 9, 0, 0, 8, 1), (17, 8, 0, 9, 0, 1), (17, 9, 0, 8, 0, 1), (17, 8, 9, 0, 0, 1), (17, 9, 8, 0, 0, 1), (34, 0, 0, 0, 0, -12)]
private def n6L4Vc_triv_11 : List N6L4Tag := [(17, 0, 0, 8, 9, 12), (34, 0, 0, 0, 0, -12)]
private def n6L4U_triv_11 : List N6L4Tag := [(0, 1, 1, 1, 17, 2347158429100800), (0, 1, 1, 9, 9, 1556341400905200), (0, 1, 1, 17, 1, 2347158429100800), (0, 1, 9, 1, 9, 1556341400905200), (0, 1, 9, 9, 1, 1556341400905200), (0, 1, 17, 1, 1, 2347158429100800), (0, 9, 1, 1, 9, 1556341400905200), (0, 9, 1, 9, 1, 1556341400905200), (0, 9, 9, 1, 1, 1556341400905200), (0, 17, 1, 1, 1, 2347158429100800), (8, 1, 1, 1, 9, 1301728669012800), (8, 1, 1, 9, 1, 1301728669012800), (8, 1, 9, 1, 1, 1301728669012800), (8, 9, 1, 1, 1, 1301728669012800), (16, 1, 1, 1, 1, 26007594547737600), (1, 0, 1, 1, 17, -3520737643651200), (1, 0, 1, 9, 9, -2334512101357800), (1, 0, 1, 17, 1, -3520737643651200), (1, 0, 9, 1, 9, -2334512101357800), (1, 0, 9, 9, 1, -2334512101357800), (1, 0, 17, 1, 1, -3520737643651200), (1, 8, 1, 1, 9, -2334512101357800), (1, 8, 1, 9, 1, -2334512101357800), (1, 8, 9, 1, 1, -2334512101357800), (1, 16, 1, 1, 1, -3520737643651200), (9, 0, 1, 1, 9, -1952593003519200), (9, 0, 1, 9, 1, -1952593003519200), (9, 0, 9, 1, 1, -1952593003519200), (9, 8, 1, 1, 1, -620513147923200), (17, 0, 1, 1, 1, -29325990947500800), (1, 1, 0, 1, 17, -3520737643651200), (1, 1, 0, 9, 9, -2334512101357800), (1, 1, 0, 17, 1, -3520737643651200), (1, 1, 8, 1, 9, -2334512101357800), (1, 1, 8, 9, 1, -2334512101357800), (1, 1, 16, 1, 1, -3520737643651200), (1, 9, 0, 1, 9, -2334512101357800), (1, 9, 0, 9, 1, -2334512101357800), (1, 9, 8, 1, 1, -2334512101357800), (1, 17, 0, 1, 1, -3520737643651200), (9, 1, 0, 1, 9, -1952593003519200), (9, 1, 0, 9, 1, -1952593003519200), (9, 1, 8, 1, 1, -620513147923200), (9, 9, 0, 1, 1, -1952593003519200), (17, 1, 0, 1, 1, -29325990947500800), (1, 1, 1, 0, 17, -3520737643651200), (1, 1, 1, 8, 9, -2334512101357800), (1, 1, 1, 16, 1, -3520737643651200), (1, 1, 9, 0, 9, -2334512101357800), (1, 1, 9, 8, 1, -2334512101357800), (1, 1, 17, 0, 1, -3520737643651200), (1, 9, 1, 0, 9, -2334512101357800), (1, 9, 1, 8, 1, -2334512101357800), (1, 9, 9, 0, 1, -2334512101357800), (1, 17, 1, 0, 1, -3520737643651200), (9, 1, 1, 0, 9, -1952593003519200), (9, 1, 1, 8, 1, -620513147923200), (9, 1, 9, 0, 1, -1952593003519200), (9, 9, 1, 0, 1, -1952593003519200), (17, 1, 1, 0, 1, -29325990947500800), (1, 1, 1, 1, 16, -3520737643651200), (1, 1, 1, 9, 8, -2334512101357800), (1, 1, 1, 17, 0, -3520737643651200), (1, 1, 9, 1, 8, -2334512101357800), (1, 1, 9, 9, 0, -2334512101357800), (1, 1, 17, 1, 0, -3520737643651200), (1, 9, 1, 1, 8, -2334512101357800), (1, 9, 1, 9, 0, -2334512101357800), (1, 9, 9, 1, 0, -2334512101357800), (1, 17, 1, 1, 0, -3520737643651200), (9, 1, 1, 1, 8, -620513147923200), (9, 1, 1, 9, 0, -1952593003519200), (9, 1, 9, 1, 0, -1952593003519200), (9, 9, 1, 1, 0, -1952593003519200), (17, 1, 1, 1, 0, -29325990947500800), (2, 0, 0, 1, 17, 5867896072752000), (2, 0, 0, 9, 9, 3890853502263000), (2, 0, 0, 17, 1, 5867896072752000), (2, 0, 8, 1, 9, 3890853502263000), (2, 0, 8, 9, 1, 3890853502263000), (2, 0, 16, 1, 1, 5867896072752000), (2, 8, 0, 1, 9, 3890853502263000), (2, 8, 0, 9, 1, 3890853502263000), (2, 8, 8, 1, 1, 310256573961600), (2, 16, 0, 1, 1, 5867896072752000), (10, 0, 0, 1, 9, 5867896072752000), (10, 0, 0, 9, 1, 5867896072752000), (10, 0, 8, 1, 1, 168617703240000), (10, 8, 0, 1, 1, 168617703240000), (18, 0, 0, 1, 1, 33278389911446400), (2, 0, 1, 0, 17, 5867896072752000), (2, 0, 1, 8, 9, 3890853502263000), (2, 0, 1, 16, 1, 5867896072752000), (2, 0, 9, 0, 9, 3890853502263000), (2, 0, 9, 8, 1, 3890853502263000), (2, 0, 17, 0, 1, 5867896072752000), (2, 8, 1, 0, 9, 3890853502263000), (2, 8, 1, 8, 1, 310256573961600), (2, 8, 9, 0, 1, 3890853502263000), (2, 16, 1, 0, 1, 5867896072752000), (10, 0, 1, 0, 9, 5867896072752000), (10, 0, 1, 8, 1, 168617703240000), (10, 0, 9, 0, 1, 5867896072752000), (10, 8, 1, 0, 1, 168617703240000), (18, 0, 1, 0, 1, 33278389911446400), (2, 0, 1, 1, 16, 5867896072752000), (2, 0, 1, 9, 8, 3890853502263000), (2, 0, 1, 17, 0, 5867896072752000), (2, 0, 9, 1, 8, 3890853502263000), (2, 0, 9, 9, 0, 3890853502263000), (2, 0, 17, 1, 0, 5867896072752000), (2, 8, 1, 1, 8, 310256573961600), (2, 8, 1, 9, 0, 3890853502263000), (2, 8, 9, 1, 0, 3890853502263000), (2, 16, 1, 1, 0, 5867896072752000), (10, 0, 1, 1, 8, 168617703240000), (10, 0, 1, 9, 0, 5867896072752000), (10, 0, 9, 1, 0, 5867896072752000), (10, 8, 1, 1, 0, 168617703240000), (18, 0, 1, 1, 0, 33278389911446400), (2, 1, 0, 0, 17, 5867896072752000), (2, 1, 0, 8, 9, 3890853502263000), (2, 1, 0, 16, 1, 5867896072752000), (2, 1, 8, 0, 9, 3890853502263000), (2, 1, 8, 8, 1, 310256573961600), (2, 1, 16, 0, 1, 5867896072752000), (2, 9, 0, 0, 9, 3890853502263000), (2, 9, 0, 8, 1, 3890853502263000), (2, 9, 8, 0, 1, 3890853502263000), (2, 17, 0, 0, 1, 5867896072752000), (10, 1, 0, 0, 9, 5867896072752000), (10, 1, 0, 8, 1, 168617703240000), (10, 1, 8, 0, 1, 168617703240000), (10, 9, 0, 0, 1, 5867896072752000), (18, 1, 0, 0, 1, 33278389911446400), (2, 1, 0, 1, 16, 5867896072752000), (2, 1, 0, 9, 8, 3890853502263000), (2, 1, 0, 17, 0, 5867896072752000), (2, 1, 8, 1, 8, 310256573961600), (2, 1, 8, 9, 0, 3890853502263000), (2, 1, 16, 1, 0, 5867896072752000), (2, 9, 0, 1, 8, 3890853502263000), (2, 9, 0, 9, 0, 3890853502263000), (2, 9, 8, 1, 0, 3890853502263000), (2, 17, 0, 1, 0, 5867896072752000), (10, 1, 0, 1, 8, 168617703240000), (10, 1, 0, 9, 0, 5867896072752000), (10, 1, 8, 1, 0, 168617703240000), (10, 9, 0, 1, 0, 5867896072752000), (18, 1, 0, 1, 0, 33278389911446400), (2, 1, 1, 0, 16, 5867896072752000), (2, 1, 1, 8, 8, 310256573961600), (2, 1, 1, 16, 0, 5867896072752000), (2, 1, 9, 0, 8, 3890853502263000), (2, 1, 9, 8, 0, 3890853502263000), (2, 1, 17, 0, 0, 5867896072752000), (2, 9, 1, 0, 8, 3890853502263000), (2, 9, 1, 8, 0, 3890853502263000), (2, 9, 9, 0, 0, 3890853502263000), (2, 17, 1, 0, 0, 5867896072752000), (10, 1, 1, 0, 8, 168617703240000), (10, 1, 1, 8, 0, 168617703240000), (10, 1, 9, 0, 0, 5867896072752000), (10, 9, 1, 0, 0, 5867896072752000), (18, 1, 1, 0, 0, 33278389911446400), (3, 0, 0, 0, 17, -7877819095372800), (3, 0, 0, 8, 9, -1753624113696000), (3, 0, 0, 16, 1, -14366228316048000), (3, 0, 8, 0, 9, -1753624113696000), (3, 0, 8, 8, 1, -2536010256729600), (3, 0, 16, 0, 1, -14366228316048000), (3, 8, 0, 0, 9, -1753624113696000), (3, 8, 0, 8, 1, -2536010256729600), (3, 8, 8, 0, 1, -2536010256729600), (3, 16, 0, 0, 1, -14366228316048000), (11, 0, 0, 0, 9, -20638806876576000), (11, 0, 0, 8, 1, -3574695308688000), (11, 0, 8, 0, 1, -3574695308688000), (11, 8, 0, 0, 1, -3574695308688000), (19, 0, 0, 0, 1, -38471815171238400), (3, 0, 0, 1, 16, -14366228316048000), (3, 0, 0, 9, 8, -1753624113696000), (3, 0, 0, 17, 0, -7877819095372800), (3, 0, 8, 1, 8, -2536010256729600), (3, 0, 8, 9, 0, -1753624113696000), (3, 0, 16, 1, 0, -14366228316048000), (3, 8, 0, 1, 8, -2536010256729600), (3, 8, 0, 9, 0, -1753624113696000), (3, 8, 8, 1, 0, -2536010256729600), (3, 16, 0, 1, 0, -14366228316048000), (11, 0, 0, 1, 8, -3574695308688000), (11, 0, 0, 9, 0, -20638806876576000), (11, 0, 8, 1, 0, -3574695308688000), (11, 8, 0, 1, 0, -3574695308688000), (19, 0, 0, 1, 0, -38471815171238400), (3, 0, 1, 0, 16, -14366228316048000), (3, 0, 1, 8, 8, -2536010256729600), (3, 0, 1, 16, 0, -14366228316048000), (3, 0, 9, 0, 8, -1753624113696000), (3, 0, 9, 8, 0, -1753624113696000), (3, 0, 17, 0, 0, -7877819095372800), (3, 8, 1, 0, 8, -2536010256729600), (3, 8, 1, 8, 0, -2536010256729600), (3, 8, 9, 0, 0, -1753624113696000), (3, 16, 1, 0, 0, -14366228316048000), (11, 0, 1, 0, 8, -3574695308688000), (11, 0, 1, 8, 0, -3574695308688000), (11, 0, 9, 0, 0, -20638806876576000), (11, 8, 1, 0, 0, -3574695308688000), (19, 0, 1, 0, 0, -38471815171238400), (3, 1, 0, 0, 16, -14366228316048000), (3, 1, 0, 8, 8, -2536010256729600), (3, 1, 0, 16, 0, -14366228316048000), (3, 1, 8, 0, 8, -2536010256729600), (3, 1, 8, 8, 0, -2536010256729600), (3, 1, 16, 0, 0, -14366228316048000), (3, 9, 0, 0, 8, -1753624113696000), (3, 9, 0, 8, 0, -1753624113696000), (3, 9, 8, 0, 0, -1753624113696000), (3, 17, 0, 0, 0, -7877819095372800), (11, 1, 0, 0, 8, -3574695308688000), (11, 1, 0, 8, 0, -3574695308688000), (11, 1, 8, 0, 0, -3574695308688000), (11, 9, 0, 0, 0, -20638806876576000), (19, 1, 0, 0, 0, -38471815171238400), (4, 0, 0, 0, 16, 35666016589324800), (4, 0, 0, 8, 8, 1834560611251200), (4, 0, 0, 16, 0, 35666016589324800), (4, 0, 8, 0, 8, 1834560611251200), (4, 0, 8, 8, 0, 1834560611251200), (4, 0, 16, 0, 0, 35666016589324800), (4, 8, 0, 0, 8, 1834560611251200), (4, 8, 0, 8, 0, 1834560611251200), (4, 8, 8, 0, 0, 1834560611251200), (4, 16, 0, 0, 0, 35666016589324800), (12, 0, 0, 0, 8, -323745990220800), (12, 0, 0, 8, 0, -323745990220800), (12, 0, 8, 0, 0, -323745990220800), (12, 8, 0, 0, 0, -323745990220800), (20, 0, 0, 0, 0, 56454893221784400)]
private def n6L4V_triv_12 : List N6L4Tag := [(17, 0, 1, 8, 8, 1), (17, 1, 0, 8, 8, 1), (17, 0, 8, 1, 8, 1), (17, 1, 8, 0, 8, 1), (17, 0, 8, 8, 1, 1), (17, 1, 8, 8, 0, 1), (17, 8, 0, 1, 8, 1), (17, 8, 1, 0, 8, 1), (17, 8, 0, 8, 1, 1), (17, 8, 1, 8, 0, 1), (17, 8, 8, 0, 1, 1), (17, 8, 8, 1, 0, 1), (34, 0, 0, 0, 0, -12)]
private def n6L4Vc_triv_12 : List N6L4Tag := [(17, 0, 1, 8, 8, 12), (34, 0, 0, 0, 0, -12)]
private def n6L4U_triv_12 : List N6L4Tag := [(0, 1, 1, 1, 17, -566555482886400), (0, 1, 1, 9, 9, -5370473848194000), (0, 1, 1, 17, 1, -566555482886400), (0, 1, 9, 1, 9, -5370473848194000), (0, 1, 9, 9, 1, -5370473848194000), (0, 1, 17, 1, 1, -566555482886400), (0, 9, 1, 1, 9, -5370473848194000), (0, 9, 1, 9, 1, -5370473848194000), (0, 9, 9, 1, 1, -5370473848194000), (0, 17, 1, 1, 1, -566555482886400), (8, 1, 1, 1, 9, 6549111593841600), (8, 1, 1, 9, 1, 6549111593841600), (8, 1, 9, 1, 1, 6549111593841600), (8, 9, 1, 1, 1, 6549111593841600), (16, 1, 1, 1, 1, 64209621393792000), (1, 0, 1, 1, 17, 849833224329600), (1, 0, 1, 9, 9, 8055710772291000), (1, 0, 1, 17, 1, 849833224329600), (1, 0, 9, 1, 9, 8055710772291000), (1, 0, 9, 9, 1, 8055710772291000), (1, 0, 17, 1, 1, 849833224329600), (1, 8, 1, 1, 9, 8055710772291000), (1, 8, 1, 9, 1, 8055710772291000), (1, 8, 9, 1, 1, 8055710772291000), (1, 16, 1, 1, 1, 849833224329600), (9, 0, 1, 1, 9, -9823667390762400), (9, 0, 1, 9, 1, -9823667390762400), (9, 0, 9, 1, 1, -9823667390762400), (9, 8, 1, 1, 1, -15431892200524800), (17, 0, 1, 1, 1, -59515304535590400), (1, 1, 0, 1, 17, 849833224329600), (1, 1, 0, 9, 9, 8055710772291000), (1, 1, 0, 17, 1, 849833224329600), (1, 1, 8, 1, 9, 8055710772291000), (1, 1, 8, 9, 1, 8055710772291000), (1, 1, 16, 1, 1, 849833224329600), (1, 9, 0, 1, 9, 8055710772291000), (1, 9, 0, 9, 1, 8055710772291000), (1, 9, 8, 1, 1, 8055710772291000), (1, 17, 0, 1, 1, 849833224329600), (9, 1, 0, 1, 9, -9823667390762400), (9, 1, 0, 9, 1, -9823667390762400), (9, 1, 8, 1, 1, -15431892200524800), (9, 9, 0, 1, 1, -9823667390762400), (17, 1, 0, 1, 1, -59515304535590400), (1, 1, 1, 0, 17, 849833224329600), (1, 1, 1, 8, 9, 8055710772291000), (1, 1, 1, 16, 1, 849833224329600), (1, 1, 9, 0, 9, 8055710772291000), (1, 1, 9, 8, 1, 8055710772291000), (1, 1, 17, 0, 1, 849833224329600), (1, 9, 1, 0, 9, 8055710772291000), (1, 9, 1, 8, 1, 8055710772291000), (1, 9, 9, 0, 1, 8055710772291000), (1, 17, 1, 0, 1, 849833224329600), (9, 1, 1, 0, 9, -9823667390762400), (9, 1, 1, 8, 1, -15431892200524800), (9, 1, 9, 0, 1, -9823667390762400), (9, 9, 1, 0, 1, -9823667390762400), (17, 1, 1, 0, 1, -59515304535590400), (1, 1, 1, 1, 16, 849833224329600), (1, 1, 1, 9, 8, 8055710772291000), (1, 1, 1, 17, 0, 849833224329600), (1, 1, 9, 1, 8, 8055710772291000), (1, 1, 9, 9, 0, 8055710772291000), (1, 1, 17, 1, 0, 849833224329600), (1, 9, 1, 1, 8, 8055710772291000), (1, 9, 1, 9, 0, 8055710772291000), (1, 9, 9, 1, 0, 8055710772291000), (1, 17, 1, 1, 0, 849833224329600), (9, 1, 1, 1, 8, -15431892200524800), (9, 1, 1, 9, 0, -9823667390762400), (9, 1, 9, 1, 0, -9823667390762400), (9, 9, 1, 1, 0, -9823667390762400), (17, 1, 1, 1, 0, -59515304535590400), (2, 0, 0, 1, 17, -1416388707216000), (2, 0, 0, 9, 9, -13426184620485000), (2, 0, 0, 17, 1, -1416388707216000), (2, 0, 8, 1, 9, -13426184620485000), (2, 0, 8, 9, 1, -13426184620485000), (2, 0, 16, 1, 1, -1416388707216000), (2, 8, 0, 1, 9, -13426184620485000), (2, 8, 0, 9, 1, -13426184620485000), (2, 8, 8, 1, 1, -32725323844819200), (2, 16, 0, 1, 1, -1416388707216000), (10, 0, 0, 1, 9, 168617703240000), (10, 0, 0, 9, 1, 168617703240000), (10, 0, 8, 1, 1, 52932469401100800), (10, 8, 0, 1, 1, 52932469401100800), (18, 0, 0, 1, 1, 34924098695068800), (2, 0, 1, 0, 17, -1416388707216000), (2, 0, 1, 8, 9, -13426184620485000), (2, 0, 1, 16, 1, -1416388707216000), (2, 0, 9, 0, 9, -13426184620485000), (2, 0, 9, 8, 1, -13426184620485000), (2, 0, 17, 0, 1, -1416388707216000), (2, 8, 1, 0, 9, -13426184620485000), (2, 8, 1, 8, 1, -32725323844819200), (2, 8, 9, 0, 1, -13426184620485000), (2, 16, 1, 0, 1, -1416388707216000), (10, 0, 1, 0, 9, 168617703240000), (10, 0, 1, 8, 1, 52932469401100800), (10, 0, 9, 0, 1, 168617703240000), (10, 8, 1, 0, 1, 52932469401100800), (18, 0, 1, 0, 1, 34924098695068800), (2, 0, 1, 1, 16, -1416388707216000), (2, 0, 1, 9, 8, -13426184620485000), (2, 0, 1, 17, 0, -1416388707216000), (2, 0, 9, 1, 8, -13426184620485000), (2, 0, 9, 9, 0, -13426184620485000), (2, 0, 17, 1, 0, -1416388707216000), (2, 8, 1, 1, 8, -32725323844819200), (2, 8, 1, 9, 0, -13426184620485000), (2, 8, 9, 1, 0, -13426184620485000), (2, 16, 1, 1, 0, -1416388707216000), (10, 0, 1, 1, 8, 52932469401100800), (10, 0, 1, 9, 0, 168617703240000), (10, 0, 9, 1, 0, 168617703240000), (10, 8, 1, 1, 0, 52932469401100800), (18, 0, 1, 1, 0, 34924098695068800), (2, 1, 0, 0, 17, -1416388707216000), (2, 1, 0, 8, 9, -13426184620485000), (2, 1, 0, 16, 1, -1416388707216000), (2, 1, 8, 0, 9, -13426184620485000), (2, 1, 8, 8, 1, -32725323844819200), (2, 1, 16, 0, 1, -1416388707216000), (2, 9, 0, 0, 9, -13426184620485000), (2, 9, 0, 8, 1, -13426184620485000), (2, 9, 8, 0, 1, -13426184620485000), (2, 17, 0, 0, 1, -1416388707216000), (10, 1, 0, 0, 9, 168617703240000), (10, 1, 0, 8, 1, 52932469401100800), (10, 1, 8, 0, 1, 52932469401100800), (10, 9, 0, 0, 1, 168617703240000), (18, 1, 0, 0, 1, 34924098695068800), (2, 1, 0, 1, 16, -1416388707216000), (2, 1, 0, 9, 8, -13426184620485000), (2, 1, 0, 17, 0, -1416388707216000), (2, 1, 8, 1, 8, -32725323844819200), (2, 1, 8, 9, 0, -13426184620485000), (2, 1, 16, 1, 0, -1416388707216000), (2, 9, 0, 1, 8, -13426184620485000), (2, 9, 0, 9, 0, -13426184620485000), (2, 9, 8, 1, 0, -13426184620485000), (2, 17, 0, 1, 0, -1416388707216000), (10, 1, 0, 1, 8, 52932469401100800), (10, 1, 0, 9, 0, 168617703240000), (10, 1, 8, 1, 0, 52932469401100800), (10, 9, 0, 1, 0, 168617703240000), (18, 1, 0, 1, 0, 34924098695068800), (2, 1, 1, 0, 16, -1416388707216000), (2, 1, 1, 8, 8, -32725323844819200), (2, 1, 1, 16, 0, -1416388707216000), (2, 1, 9, 0, 8, -13426184620485000), (2, 1, 9, 8, 0, -13426184620485000), (2, 1, 17, 0, 0, -1416388707216000), (2, 9, 1, 0, 8, -13426184620485000), (2, 9, 1, 8, 0, -13426184620485000), (2, 9, 9, 0, 0, -13426184620485000), (2, 17, 1, 0, 0, -1416388707216000), (10, 1, 1, 0, 8, 52932469401100800), (10, 1, 1, 8, 0, 52932469401100800), (10, 1, 9, 0, 0, 168617703240000), (10, 9, 1, 0, 0, 168617703240000), (18, 1, 1, 0, 0, 34924098695068800), (3, 0, 0, 0, 17, -8822078233516800), (3, 0, 0, 8, 9, 43516856852179200), (3, 0, 0, 16, 1, 4896658102089600), (3, 0, 8, 0, 9, 43516856852179200), (3, 0, 8, 8, 1, 49721988331411200), (3, 0, 16, 0, 1, 4896658102089600), (3, 8, 0, 0, 9, 43516856852179200), (3, 8, 0, 8, 1, 49721988331411200), (3, 8, 8, 0, 1, 49721988331411200), (3, 16, 0, 0, 1, 4896658102089600), (11, 0, 0, 0, 9, 59164579712851200), (11, 0, 0, 8, 1, -93771677125828800), (11, 0, 8, 0, 1, -93771677125828800), (11, 8, 0, 0, 1, -93771677125828800), (19, 0, 0, 0, 1, 11573919150393600), (3, 0, 0, 1, 16, 4896658102089600), (3, 0, 0, 9, 8, 43516856852179200), (3, 0, 0, 17, 0, -8822078233516800), (3, 0, 8, 1, 8, 49721988331411200), (3, 0, 8, 9, 0, 43516856852179200), (3, 0, 16, 1, 0, 4896658102089600), (3, 8, 0, 1, 8, 49721988331411200), (3, 8, 0, 9, 0, 43516856852179200), (3, 8, 8, 1, 0, 49721988331411200), (3, 16, 0, 1, 0, 4896658102089600), (11, 0, 0, 1, 8, -93771677125828800), (11, 0, 0, 9, 0, 59164579712851200), (11, 0, 8, 1, 0, -93771677125828800), (11, 8, 0, 1, 0, -93771677125828800), (19, 0, 0, 1, 0, 11573919150393600), (3, 0, 1, 0, 16, 4896658102089600), (3, 0, 1, 8, 8, 49721988331411200), (3, 0, 1, 16, 0, 4896658102089600), (3, 0, 9, 0, 8, 43516856852179200), (3, 0, 9, 8, 0, 43516856852179200), (3, 0, 17, 0, 0, -8822078233516800), (3, 8, 1, 0, 8, 49721988331411200), (3, 8, 1, 8, 0, 49721988331411200), (3, 8, 9, 0, 0, 43516856852179200), (3, 16, 1, 0, 0, 4896658102089600), (11, 0, 1, 0, 8, -93771677125828800), (11, 0, 1, 8, 0, -93771677125828800), (11, 0, 9, 0, 0, 59164579712851200), (11, 8, 1, 0, 0, -93771677125828800), (19, 0, 1, 0, 0, 11573919150393600), (3, 1, 0, 0, 16, 4896658102089600), (3, 1, 0, 8, 8, 49721988331411200), (3, 1, 0, 16, 0, 4896658102089600), (3, 1, 8, 0, 8, 49721988331411200), (3, 1, 8, 8, 0, 49721988331411200), (3, 1, 16, 0, 0, 4896658102089600), (3, 9, 0, 0, 8, 43516856852179200), (3, 9, 0, 8, 0, 43516856852179200), (3, 9, 8, 0, 0, 43516856852179200), (3, 17, 0, 0, 0, -8822078233516800), (11, 1, 0, 0, 8, -93771677125828800), (11, 1, 0, 8, 0, -93771677125828800), (11, 1, 8, 0, 0, -93771677125828800), (11, 9, 0, 0, 0, 59164579712851200), (19, 1, 0, 0, 0, 11573919150393600), (4, 0, 0, 0, 16, -30674932573420800), (4, 0, 0, 8, 8, -67811295534998400), (4, 0, 0, 16, 0, -30674932573420800), (4, 0, 8, 0, 8, -67811295534998400), (4, 0, 8, 8, 0, -67811295534998400), (4, 0, 16, 0, 0, -30674932573420800), (4, 8, 0, 0, 8, -67811295534998400), (4, 8, 0, 8, 0, -67811295534998400), (4, 8, 8, 0, 0, -67811295534998400), (4, 16, 0, 0, 0, -30674932573420800), (12, 0, 0, 0, 8, 65639499517267200), (12, 0, 0, 8, 0, 65639499517267200), (12, 0, 8, 0, 0, 65639499517267200), (12, 8, 0, 0, 0, 65639499517267200), (20, 0, 0, 0, 0, -91827515007471600)]
private def n6L4V_triv_13 : List N6L4Tag := [(25, 0, 0, 1, 8, 1), (25, 0, 1, 0, 8, 1), (25, 1, 0, 0, 8, 1), (25, 0, 0, 8, 1, 1), (25, 0, 1, 8, 0, 1), (25, 1, 0, 8, 0, 1), (25, 0, 8, 0, 1, 1), (25, 0, 8, 1, 0, 1), (25, 1, 8, 0, 0, 1), (25, 8, 0, 0, 1, 1), (25, 8, 0, 1, 0, 1), (25, 8, 1, 0, 0, 1), (34, 0, 0, 0, 0, -12)]
private def n6L4Vc_triv_13 : List N6L4Tag := [(25, 0, 0, 1, 8, 12), (34, 0, 0, 0, 0, -12)]
private def n6L4U_triv_13 : List N6L4Tag := [(0, 1, 1, 1, 17, 7446157775078400), (0, 1, 1, 9, 9, -1031940343828800), (0, 1, 1, 17, 1, 7446157775078400), (0, 1, 9, 1, 9, -1031940343828800), (0, 1, 9, 9, 1, -1031940343828800), (0, 1, 17, 1, 1, 7446157775078400), (0, 9, 1, 1, 9, -1031940343828800), (0, 9, 1, 9, 1, -1031940343828800), (0, 9, 9, 1, 1, -1031940343828800), (0, 17, 1, 1, 1, 7446157775078400), (8, 1, 1, 1, 9, -14764166095694400), (8, 1, 1, 9, 1, -14764166095694400), (8, 1, 9, 1, 1, -14764166095694400), (8, 9, 1, 1, 1, -14764166095694400), (16, 1, 1, 1, 1, -218852289389260800), (1, 0, 1, 1, 17, -11169236662617600), (1, 0, 1, 9, 9, 1547910515743200), (1, 0, 1, 17, 1, -11169236662617600), (1, 0, 9, 1, 9, 1547910515743200), (1, 0, 9, 9, 1, 1547910515743200), (1, 0, 17, 1, 1, -11169236662617600), (1, 8, 1, 1, 9, 1547910515743200), (1, 8, 1, 9, 1, 1547910515743200), (1, 8, 9, 1, 1, 1547910515743200), (1, 16, 1, 1, 1, -11169236662617600), (9, 0, 1, 1, 9, 22146249143541600), (9, 0, 1, 9, 1, 22146249143541600), (9, 0, 9, 1, 1, 22146249143541600), (9, 8, 1, 1, 1, 9712379706624000), (17, 0, 1, 1, 1, 289482872922432000), (1, 1, 0, 1, 17, -11169236662617600), (1, 1, 0, 9, 9, 1547910515743200), (1, 1, 0, 17, 1, -11169236662617600), (1, 1, 8, 1, 9, 1547910515743200), (1, 1, 8, 9, 1, 1547910515743200), (1, 1, 16, 1, 1, -11169236662617600), (1, 9, 0, 1, 9, 1547910515743200), (1, 9, 0, 9, 1, 1547910515743200), (1, 9, 8, 1, 1, 1547910515743200), (1, 17, 0, 1, 1, -11169236662617600), (9, 1, 0, 1, 9, 22146249143541600), (9, 1, 0, 9, 1, 22146249143541600), (9, 1, 8, 1, 1, 9712379706624000), (9, 9, 0, 1, 1, 22146249143541600), (17, 1, 0, 1, 1, 289482872922432000), (1, 1, 1, 0, 17, -11169236662617600), (1, 1, 1, 8, 9, 1547910515743200), (1, 1, 1, 16, 1, -11169236662617600), (1, 1, 9, 0, 9, 1547910515743200), (1, 1, 9, 8, 1, 1547910515743200), (1, 1, 17, 0, 1, -11169236662617600), (1, 9, 1, 0, 9, 1547910515743200), (1, 9, 1, 8, 1, 1547910515743200), (1, 9, 9, 0, 1, 1547910515743200), (1, 17, 1, 0, 1, -11169236662617600), (9, 1, 1, 0, 9, 22146249143541600), (9, 1, 1, 8, 1, 9712379706624000), (9, 1, 9, 0, 1, 22146249143541600), (9, 9, 1, 0, 1, 22146249143541600), (17, 1, 1, 0, 1, 289482872922432000), (1, 1, 1, 1, 16, -11169236662617600), (1, 1, 1, 9, 8, 1547910515743200), (1, 1, 1, 17, 0, -11169236662617600), (1, 1, 9, 1, 8, 1547910515743200), (1, 1, 9, 9, 0, 1547910515743200), (1, 1, 17, 1, 0, -11169236662617600), (1, 9, 1, 1, 8, 1547910515743200), (1, 9, 1, 9, 0, 1547910515743200), (1, 9, 9, 1, 0, 1547910515743200), (1, 17, 1, 1, 0, -11169236662617600), (9, 1, 1, 1, 8, 9712379706624000), (9, 1, 1, 9, 0, 22146249143541600), (9, 1, 9, 1, 0, 22146249143541600), (9, 9, 1, 1, 0, 22146249143541600), (17, 1, 1, 1, 0, 289482872922432000), (2, 0, 0, 1, 17, 18615394437696000), (2, 0, 0, 9, 9, -2579850859572000), (2, 0, 0, 17, 1, 18615394437696000), (2, 0, 8, 1, 9, -2579850859572000), (2, 0, 8, 9, 1, -2579850859572000), (2, 0, 16, 1, 1, 18615394437696000), (2, 8, 0, 1, 9, -2579850859572000), (2, 8, 0, 9, 1, -2579850859572000), (2, 8, 8, 1, 1, 42491661216480000), (2, 16, 0, 1, 1, 18615394437696000), (10, 0, 0, 1, 9, -3574695308688000), (10, 0, 0, 9, 1, -3574695308688000), (10, 0, 8, 1, 1, -93771677125828800), (10, 8, 0, 1, 1, -93771677125828800), (18, 0, 0, 1, 1, -283210294361904000), (2, 0, 1, 0, 17, 18615394437696000), (2, 0, 1, 8, 9, -2579850859572000), (2, 0, 1, 16, 1, 18615394437696000), (2, 0, 9, 0, 9, -2579850859572000), (2, 0, 9, 8, 1, -2579850859572000), (2, 0, 17, 0, 1, 18615394437696000), (2, 8, 1, 0, 9, -2579850859572000), (2, 8, 1, 8, 1, 42491661216480000), (2, 8, 9, 0, 1, -2579850859572000), (2, 16, 1, 0, 1, 18615394437696000), (10, 0, 1, 0, 9, -3574695308688000), (10, 0, 1, 8, 1, -93771677125828800), (10, 0, 9, 0, 1, -3574695308688000), (10, 8, 1, 0, 1, -93771677125828800), (18, 0, 1, 0, 1, -283210294361904000), (2, 0, 1, 1, 16, 18615394437696000), (2, 0, 1, 9, 8, -2579850859572000), (2, 0, 1, 17, 0, 18615394437696000), (2, 0, 9, 1, 8, -2579850859572000), (2, 0, 9, 9, 0, -2579850859572000), (2, 0, 17, 1, 0, 18615394437696000), (2, 8, 1, 1, 8, 42491661216480000), (2, 8, 1, 9, 0, -2579850859572000), (2, 8, 9, 1, 0, -2579850859572000), (2, 16, 1, 1, 0, 18615394437696000), (10, 0, 1, 1, 8, -93771677125828800), (10, 0, 1, 9, 0, -3574695308688000), (10, 0, 9, 1, 0, -3574695308688000), (10, 8, 1, 1, 0, -93771677125828800), (18, 0, 1, 1, 0, -283210294361904000), (2, 1, 0, 0, 17, 18615394437696000), (2, 1, 0, 8, 9, -2579850859572000), (2, 1, 0, 16, 1, 18615394437696000), (2, 1, 8, 0, 9, -2579850859572000), (2, 1, 8, 8, 1, 42491661216480000), (2, 1, 16, 0, 1, 18615394437696000), (2, 9, 0, 0, 9, -2579850859572000), (2, 9, 0, 8, 1, -2579850859572000), (2, 9, 8, 0, 1, -2579850859572000), (2, 17, 0, 0, 1, 18615394437696000), (10, 1, 0, 0, 9, -3574695308688000), (10, 1, 0, 8, 1, -93771677125828800), (10, 1, 8, 0, 1, -93771677125828800), (10, 9, 0, 0, 1, -3574695308688000), (18, 1, 0, 0, 1, -283210294361904000), (2, 1, 0, 1, 16, 18615394437696000), (2, 1, 0, 9, 8, -2579850859572000), (2, 1, 0, 17, 0, 18615394437696000), (2, 1, 8, 1, 8, 42491661216480000), (2, 1, 8, 9, 0, -2579850859572000), (2, 1, 16, 1, 0, 18615394437696000), (2, 9, 0, 1, 8, -2579850859572000), (2, 9, 0, 9, 0, -2579850859572000), (2, 9, 8, 1, 0, -2579850859572000), (2, 17, 0, 1, 0, 18615394437696000), (10, 1, 0, 1, 8, -93771677125828800), (10, 1, 0, 9, 0, -3574695308688000), (10, 1, 8, 1, 0, -93771677125828800), (10, 9, 0, 1, 0, -3574695308688000), (18, 1, 0, 1, 0, -283210294361904000), (2, 1, 1, 0, 16, 18615394437696000), (2, 1, 1, 8, 8, 42491661216480000), (2, 1, 1, 16, 0, 18615394437696000), (2, 1, 9, 0, 8, -2579850859572000), (2, 1, 9, 8, 0, -2579850859572000), (2, 1, 17, 0, 0, 18615394437696000), (2, 9, 1, 0, 8, -2579850859572000), (2, 9, 1, 8, 0, -2579850859572000), (2, 9, 9, 0, 0, -2579850859572000), (2, 17, 1, 0, 0, 18615394437696000), (10, 1, 1, 0, 8, -93771677125828800), (10, 1, 1, 8, 0, -93771677125828800), (10, 1, 9, 0, 0, -3574695308688000), (10, 9, 1, 0, 0, -3574695308688000), (18, 1, 1, 0, 0, -283210294361904000), (3, 0, 0, 0, 17, -39146285984198400), (3, 0, 0, 8, 9, -21117681153777600), (3, 0, 0, 16, 1, -51448633612588800), (3, 0, 8, 0, 9, -21117681153777600), (3, 0, 8, 8, 1, -72188611111108800), (3, 0, 16, 0, 1, -51448633612588800), (3, 8, 0, 0, 9, -21117681153777600), (3, 8, 0, 8, 1, -72188611111108800), (3, 8, 8, 0, 1, -72188611111108800), (3, 16, 0, 0, 1, -51448633612588800), (11, 0, 0, 0, 9, -138698177977094400), (11, 0, 0, 8, 1, 222797943645076800), (11, 0, 8, 0, 1, 222797943645076800), (11, 8, 0, 0, 1, 222797943645076800), (19, 0, 0, 0, 1, 186180923209478400), (3, 0, 0, 1, 16, -51448633612588800), (3, 0, 0, 9, 8, -21117681153777600), (3, 0, 0, 17, 0, -39146285984198400), (3, 0, 8, 1, 8, -72188611111108800), (3, 0, 8, 9, 0, -21117681153777600), (3, 0, 16, 1, 0, -51448633612588800), (3, 8, 0, 1, 8, -72188611111108800), (3, 8, 0, 9, 0, -21117681153777600), (3, 8, 8, 1, 0, -72188611111108800), (3, 16, 0, 1, 0, -51448633612588800), (11, 0, 0, 1, 8, 222797943645076800), (11, 0, 0, 9, 0, -138698177977094400), (11, 0, 8, 1, 0, 222797943645076800), (11, 8, 0, 1, 0, 222797943645076800), (19, 0, 0, 1, 0, 186180923209478400), (3, 0, 1, 0, 16, -51448633612588800), (3, 0, 1, 8, 8, -72188611111108800), (3, 0, 1, 16, 0, -51448633612588800), (3, 0, 9, 0, 8, -21117681153777600), (3, 0, 9, 8, 0, -21117681153777600), (3, 0, 17, 0, 0, -39146285984198400), (3, 8, 1, 0, 8, -72188611111108800), (3, 8, 1, 8, 0, -72188611111108800), (3, 8, 9, 0, 0, -21117681153777600), (3, 16, 1, 0, 0, -51448633612588800), (11, 0, 1, 0, 8, 222797943645076800), (11, 0, 1, 8, 0, 222797943645076800), (11, 0, 9, 0, 0, -138698177977094400), (11, 8, 1, 0, 0, 222797943645076800), (19, 0, 1, 0, 0, 186180923209478400), (3, 1, 0, 0, 16, -51448633612588800), (3, 1, 0, 8, 8, -72188611111108800), (3, 1, 0, 16, 0, -51448633612588800), (3, 1, 8, 0, 8, -72188611111108800), (3, 1, 8, 8, 0, -72188611111108800), (3, 1, 16, 0, 0, -51448633612588800), (3, 9, 0, 0, 8, -21117681153777600), (3, 9, 0, 8, 0, -21117681153777600), (3, 9, 8, 0, 0, -21117681153777600), (3, 17, 0, 0, 0, -39146285984198400), (11, 1, 0, 0, 8, 222797943645076800), (11, 1, 0, 8, 0, 222797943645076800), (11, 1, 8, 0, 0, 222797943645076800), (11, 9, 0, 0, 0, -138698177977094400), (19, 1, 0, 0, 0, 186180923209478400), (4, 0, 0, 0, 16, 158446683380563200), (4, 0, 0, 8, 8, 61606164055766400), (4, 0, 0, 16, 0, 158446683380563200), (4, 0, 8, 0, 8, 61606164055766400), (4, 0, 8, 8, 0, 61606164055766400), (4, 0, 16, 0, 0, 158446683380563200), (4, 8, 0, 0, 8, 61606164055766400), (4, 8, 0, 8, 0, 61606164055766400), (4, 8, 8, 0, 0, 61606164055766400), (4, 16, 0, 0, 0, 158446683380563200), (12, 0, 0, 0, 8, -217044707610528000), (12, 0, 0, 8, 0, -217044707610528000), (12, 0, 8, 0, 0, -217044707610528000), (12, 8, 0, 0, 0, -217044707610528000), (20, 0, 0, 0, 0, 71325288470520000)]
private def n6L4V_triv_14 : List N6L4Tag := [(24, 0, 0, 2, 8, 1), (24, 0, 2, 0, 8, 1), (24, 2, 0, 0, 8, 1), (24, 0, 0, 8, 2, 1), (24, 0, 2, 8, 0, 1), (24, 2, 0, 8, 0, 1), (24, 0, 8, 0, 2, 1), (24, 0, 8, 2, 0, 1), (24, 2, 8, 0, 0, 1), (24, 8, 0, 0, 2, 1), (24, 8, 0, 2, 0, 1), (24, 8, 2, 0, 0, 1), (34, 0, 0, 0, 0, -12)]
private def n6L4Vc_triv_14 : List N6L4Tag := [(24, 0, 0, 2, 8, 12), (34, 0, 0, 0, 0, -12)]
private def n6L4U_triv_14 : List N6L4Tag := [(0, 1, 1, 1, 17, -19519185327062400), (0, 1, 1, 9, 9, 647491980441600), (0, 1, 1, 17, 1, -19519185327062400), (0, 1, 9, 1, 9, 647491980441600), (0, 1, 9, 9, 1, 647491980441600), (0, 1, 17, 1, 1, -19519185327062400), (0, 9, 1, 1, 9, 647491980441600), (0, 9, 1, 9, 1, 647491980441600), (0, 9, 9, 1, 1, 647491980441600), (0, 17, 1, 1, 1, -19519185327062400), (8, 1, 1, 1, 9, 185479473564000), (8, 1, 1, 9, 1, 185479473564000), (8, 1, 9, 1, 1, 185479473564000), (8, 9, 1, 1, 1, 185479473564000), (16, 1, 1, 1, 1, -899294417280000), (1, 0, 1, 1, 17, 29278777990593600), (1, 0, 1, 9, 9, -971237970662400), (1, 0, 1, 17, 1, 29278777990593600), (1, 0, 9, 1, 9, -971237970662400), (1, 0, 9, 9, 1, -971237970662400), (1, 0, 17, 1, 1, 29278777990593600), (1, 8, 1, 1, 9, -971237970662400), (1, 8, 1, 9, 1, -971237970662400), (1, 8, 9, 1, 1, -971237970662400), (1, 16, 1, 1, 1, 29278777990593600), (9, 0, 1, 1, 9, -278219210346000), (9, 0, 1, 9, 1, -278219210346000), (9, 0, 9, 1, 1, -278219210346000), (9, 8, 1, 1, 1, 18345606112512000), (17, 0, 1, 1, 1, -57383976766636800), (1, 1, 0, 1, 17, 29278777990593600), (1, 1, 0, 9, 9, -971237970662400), (1, 1, 0, 17, 1, 29278777990593600), (1, 1, 8, 1, 9, -971237970662400), (1, 1, 8, 9, 1, -971237970662400), (1, 1, 16, 1, 1, 29278777990593600), (1, 9, 0, 1, 9, -971237970662400), (1, 9, 0, 9, 1, -971237970662400), (1, 9, 8, 1, 1, -971237970662400), (1, 17, 0, 1, 1, 29278777990593600), (9, 1, 0, 1, 9, -278219210346000), (9, 1, 0, 9, 1, -278219210346000), (9, 1, 8, 1, 1, 18345606112512000), (9, 9, 0, 1, 1, -278219210346000), (17, 1, 0, 1, 1, -57383976766636800), (1, 1, 1, 0, 17, 29278777990593600), (1, 1, 1, 8, 9, -971237970662400), (1, 1, 1, 16, 1, 29278777990593600), (1, 1, 9, 0, 9, -971237970662400), (1, 1, 9, 8, 1, -971237970662400), (1, 1, 17, 0, 1, 29278777990593600), (1, 9, 1, 0, 9, -971237970662400), (1, 9, 1, 8, 1, -971237970662400), (1, 9, 9, 0, 1, -971237970662400), (1, 17, 1, 0, 1, 29278777990593600), (9, 1, 1, 0, 9, -278219210346000), (9, 1, 1, 8, 1, 18345606112512000), (9, 1, 9, 0, 1, -278219210346000), (9, 9, 1, 0, 1, -278219210346000), (17, 1, 1, 0, 1, -57383976766636800), (1, 1, 1, 1, 16, 29278777990593600), (1, 1, 1, 9, 8, -971237970662400), (1, 1, 1, 17, 0, 29278777990593600), (1, 1, 9, 1, 8, -971237970662400), (1, 1, 9, 9, 0, -971237970662400), (1, 1, 17, 1, 0, 29278777990593600), (1, 9, 1, 1, 8, -971237970662400), (1, 9, 1, 9, 0, -971237970662400), (1, 9, 9, 1, 0, -971237970662400), (1, 17, 1, 1, 0, 29278777990593600), (9, 1, 1, 1, 8, 18345606112512000), (9, 1, 1, 9, 0, -278219210346000), (9, 1, 9, 1, 0, -278219210346000), (9, 9, 1, 1, 0, -278219210346000), (17, 1, 1, 1, 0, -57383976766636800), (2, 0, 0, 1, 17, -48797963317656000), (2, 0, 0, 9, 9, 1618729951104000), (2, 0, 0, 17, 1, -48797963317656000), (2, 0, 8, 1, 9, 1618729951104000), (2, 0, 8, 9, 1, 1618729951104000), (2, 0, 16, 1, 1, -48797963317656000), (2, 8, 0, 1, 9, 1618729951104000), (2, 8, 0, 9, 1, 1618729951104000), (2, 8, 8, 1, 1, 2050391271398400), (2, 16, 0, 1, 1, -48797963317656000), (10, 0, 0, 1, 9, -14366228316048000), (10, 0, 0, 9, 1, -14366228316048000), (10, 0, 8, 1, 1, 4896658102089600), (10, 8, 0, 1, 1, 4896658102089600), (18, 0, 0, 1, 1, 58557555981187200), (2, 0, 1, 0, 17, -48797963317656000), (2, 0, 1, 8, 9, 1618729951104000), (2, 0, 1, 16, 1, -48797963317656000), (2, 0, 9, 0, 9, 1618729951104000), (2, 0, 9, 8, 1, 1618729951104000), (2, 0, 17, 0, 1, -48797963317656000), (2, 8, 1, 0, 9, 1618729951104000), (2, 8, 1, 8, 1, 2050391271398400), (2, 8, 9, 0, 1, 1618729951104000), (2, 16, 1, 0, 1, -48797963317656000), (10, 0, 1, 0, 9, -14366228316048000), (10, 0, 1, 8, 1, 4896658102089600), (10, 0, 9, 0, 1, -14366228316048000), (10, 8, 1, 0, 1, 4896658102089600), (18, 0, 1, 0, 1, 58557555981187200), (2, 0, 1, 1, 16, -48797963317656000), (2, 0, 1, 9, 8, 1618729951104000), (2, 0, 1, 17, 0, -48797963317656000), (2, 0, 9, 1, 8, 1618729951104000), (2, 0, 9, 9, 0, 1618729951104000), (2, 0, 17, 1, 0, -48797963317656000), (2, 8, 1, 1, 8, 2050391271398400), (2, 8, 1, 9, 0, 1618729951104000), (2, 8, 9, 1, 0, 1618729951104000), (2, 16, 1, 1, 0, -48797963317656000), (10, 0, 1, 1, 8, 4896658102089600), (10, 0, 1, 9, 0, -14366228316048000), (10, 0, 9, 1, 0, -14366228316048000), (10, 8, 1, 1, 0, 4896658102089600), (18, 0, 1, 1, 0, 58557555981187200), (2, 1, 0, 0, 17, -48797963317656000), (2, 1, 0, 8, 9, 1618729951104000), (2, 1, 0, 16, 1, -48797963317656000), (2, 1, 8, 0, 9, 1618729951104000), (2, 1, 8, 8, 1, 2050391271398400), (2, 1, 16, 0, 1, -48797963317656000), (2, 9, 0, 0, 9, 1618729951104000), (2, 9, 0, 8, 1, 1618729951104000), (2, 9, 8, 0, 1, 1618729951104000), (2, 17, 0, 0, 1, -48797963317656000), (10, 1, 0, 0, 9, -14366228316048000), (10, 1, 0, 8, 1, 4896658102089600), (10, 1, 8, 0, 1, 4896658102089600), (10, 9, 0, 0, 1, -14366228316048000), (18, 1, 0, 0, 1, 58557555981187200), (2, 1, 0, 1, 16, -48797963317656000), (2, 1, 0, 9, 8, 1618729951104000), (2, 1, 0, 17, 0, -48797963317656000), (2, 1, 8, 1, 8, 2050391271398400), (2, 1, 8, 9, 0, 1618729951104000), (2, 1, 16, 1, 0, -48797963317656000), (2, 9, 0, 1, 8, 1618729951104000), (2, 9, 0, 9, 0, 1618729951104000), (2, 9, 8, 1, 0, 1618729951104000), (2, 17, 0, 1, 0, -48797963317656000), (10, 1, 0, 1, 8, 4896658102089600), (10, 1, 0, 9, 0, -14366228316048000), (10, 1, 8, 1, 0, 4896658102089600), (10, 9, 0, 1, 0, -14366228316048000), (18, 1, 0, 1, 0, 58557555981187200), (2, 1, 1, 0, 16, -48797963317656000), (2, 1, 1, 8, 8, 2050391271398400), (2, 1, 1, 16, 0, -48797963317656000), (2, 1, 9, 0, 8, 1618729951104000), (2, 1, 9, 8, 0, 1618729951104000), (2, 1, 17, 0, 0, -48797963317656000), (2, 9, 1, 0, 8, 1618729951104000), (2, 9, 1, 8, 0, 1618729951104000), (2, 9, 9, 0, 0, 1618729951104000), (2, 17, 1, 0, 0, -48797963317656000), (10, 1, 1, 0, 8, 4896658102089600), (10, 1, 1, 8, 0, 4896658102089600), (10, 1, 9, 0, 0, -14366228316048000), (10, 9, 1, 0, 0, -14366228316048000), (18, 1, 1, 0, 0, 58557555981187200), (3, 0, 0, 0, 17, 117276984957484800), (3, 0, 0, 8, 9, -33103027500076800), (3, 0, 0, 16, 1, 115941532747824000), (3, 0, 8, 0, 9, -33103027500076800), (3, 0, 8, 8, 1, 13853630498198400), (3, 0, 16, 0, 1, 115941532747824000), (3, 8, 0, 0, 9, -33103027500076800), (3, 8, 0, 8, 1, 13853630498198400), (3, 8, 8, 0, 1, 13853630498198400), (3, 16, 0, 0, 1, 115941532747824000), (11, 0, 0, 0, 9, 116251789321785600), (11, 0, 0, 8, 1, -51448633612588800), (11, 0, 8, 0, 1, -51448633612588800), (11, 8, 0, 0, 1, -51448633612588800), (19, 0, 0, 0, 1, 5045041680940800), (3, 0, 0, 1, 16, 115941532747824000), (3, 0, 0, 9, 8, -33103027500076800), (3, 0, 0, 17, 0, 117276984957484800), (3, 0, 8, 1, 8, 13853630498198400), (3, 0, 8, 9, 0, -33103027500076800), (3, 0, 16, 1, 0, 115941532747824000), (3, 8, 0, 1, 8, 13853630498198400), (3, 8, 0, 9, 0, -33103027500076800), (3, 8, 8, 1, 0, 13853630498198400), (3, 16, 0, 1, 0, 115941532747824000), (11, 0, 0, 1, 8, -51448633612588800), (11, 0, 0, 9, 0, 116251789321785600), (11, 0, 8, 1, 0, -51448633612588800), (11, 8, 0, 1, 0, -51448633612588800), (19, 0, 0, 1, 0, 5045041680940800), (3, 0, 1, 0, 16, 115941532747824000), (3, 0, 1, 8, 8, 13853630498198400), (3, 0, 1, 16, 0, 115941532747824000), (3, 0, 9, 0, 8, -33103027500076800), (3, 0, 9, 8, 0, -33103027500076800), (3, 0, 17, 0, 0, 117276984957484800), (3, 8, 1, 0, 8, 13853630498198400), (3, 8, 1, 8, 0, 13853630498198400), (3, 8, 9, 0, 0, -33103027500076800), (3, 16, 1, 0, 0, 115941532747824000), (11, 0, 1, 0, 8, -51448633612588800), (11, 0, 1, 8, 0, -51448633612588800), (11, 0, 9, 0, 0, 116251789321785600), (11, 8, 1, 0, 0, -51448633612588800), (19, 0, 1, 0, 0, 5045041680940800), (3, 1, 0, 0, 16, 115941532747824000), (3, 1, 0, 8, 8, 13853630498198400), (3, 1, 0, 16, 0, 115941532747824000), (3, 1, 8, 0, 8, 13853630498198400), (3, 1, 8, 8, 0, 13853630498198400), (3, 1, 16, 0, 0, 115941532747824000), (3, 9, 0, 0, 8, -33103027500076800), (3, 9, 0, 8, 0, -33103027500076800), (3, 9, 8, 0, 0, -33103027500076800), (3, 17, 0, 0, 0, 117276984957484800), (11, 1, 0, 0, 8, -51448633612588800), (11, 1, 0, 8, 0, -51448633612588800), (11, 1, 8, 0, 0, -51448633612588800), (11, 9, 0, 0, 0, 116251789321785600), (19, 1, 0, 0, 0, 5045041680940800), (4, 0, 0, 0, 16, -282171609309945600), (4, 0, 0, 8, 8, 22055195583792000), (4, 0, 0, 16, 0, -282171609309945600), (4, 0, 8, 0, 8, 22055195583792000), (4, 0, 8, 8, 0, 22055195583792000), (4, 0, 16, 0, 0, -282171609309945600), (4, 8, 0, 0, 8, 22055195583792000), (4, 8, 0, 8, 0, 22055195583792000), (4, 8, 8, 0, 0, 22055195583792000), (4, 16, 0, 0, 0, -282171609309945600), (12, 0, 0, 0, 8, 96880987573574400), (12, 0, 0, 8, 0, 96880987573574400), (12, 0, 8, 0, 0, 96880987573574400), (12, 8, 0, 0, 0, 96880987573574400), (20, 0, 0, 0, 0, -227119053320107200)]
private def n6L4V_triv_15 : List N6L4Tag := [(24, 0, 0, 1, 9, 1), (24, 0, 1, 0, 9, 1), (24, 1, 0, 0, 9, 1), (24, 0, 0, 9, 1, 1), (24, 0, 1, 9, 0, 1), (24, 1, 0, 9, 0, 1), (24, 0, 9, 0, 1, 1), (24, 0, 9, 1, 0, 1), (24, 1, 9, 0, 0, 1), (24, 9, 0, 0, 1, 1), (24, 9, 0, 1, 0, 1), (24, 9, 1, 0, 0, 1), (34, 0, 0, 0, 0, -12)]
private def n6L4Vc_triv_15 : List N6L4Tag := [(24, 0, 0, 1, 9, 12), (34, 0, 0, 0, 0, -12)]
private def n6L4U_triv_15 : List N6L4Tag := [(0, 1, 1, 1, 17, 4306496140749600), (0, 1, 1, 9, 9, -24818839739895600), (0, 1, 1, 17, 1, 4306496140749600), (0, 1, 9, 1, 9, -24818839739895600), (0, 1, 9, 9, 1, -24818839739895600), (0, 1, 17, 1, 1, 4306496140749600), (0, 9, 1, 1, 9, -24818839739895600), (0, 9, 1, 9, 1, -24818839739895600), (0, 9, 9, 1, 1, -24818839739895600), (0, 17, 1, 1, 1, 4306496140749600), (8, 1, 1, 1, 9, 3095821031486400), (8, 1, 1, 9, 1, 3095821031486400), (8, 1, 9, 1, 1, 3095821031486400), (8, 9, 1, 1, 1, 3095821031486400), (16, 1, 1, 1, 1, -3129544572134400), (1, 0, 1, 1, 17, -6459744211124400), (1, 0, 1, 9, 9, 37228259609843400), (1, 0, 1, 17, 1, -6459744211124400), (1, 0, 9, 1, 9, 37228259609843400), (1, 0, 9, 9, 1, 37228259609843400), (1, 0, 17, 1, 1, -6459744211124400), (1, 8, 1, 1, 9, 37228259609843400), (1, 8, 1, 9, 1, 37228259609843400), (1, 8, 9, 1, 1, 37228259609843400), (1, 16, 1, 1, 1, -6459744211124400), (9, 0, 1, 1, 9, -4643731547229600), (9, 0, 1, 9, 1, -4643731547229600), (9, 0, 9, 1, 1, -4643731547229600), (9, 8, 1, 1, 1, -23984182108857600), (17, 0, 1, 1, 1, 124831058062636800), (1, 1, 0, 1, 17, -6459744211124400), (1, 1, 0, 9, 9, 37228259609843400), (1, 1, 0, 17, 1, -6459744211124400), (1, 1, 8, 1, 9, 37228259609843400), (1, 1, 8, 9, 1, 37228259609843400), (1, 1, 16, 1, 1, -6459744211124400), (1, 9, 0, 1, 9, 37228259609843400), (1, 9, 0, 9, 1, 37228259609843400), (1, 9, 8, 1, 1, 37228259609843400), (1, 17, 0, 1, 1, -6459744211124400), (9, 1, 0, 1, 9, -4643731547229600), (9, 1, 0, 9, 1, -4643731547229600), (9, 1, 8, 1, 1, -23984182108857600), (9, 9, 0, 1, 1, -4643731547229600), (17, 1, 0, 1, 1, 124831058062636800), (1, 1, 1, 0, 17, -6459744211124400), (1, 1, 1, 8, 9, 37228259609843400), (1, 1, 1, 16, 1, -6459744211124400), (1, 1, 9, 0, 9, 37228259609843400), (1, 1, 9, 8, 1, 37228259609843400), (1, 1, 17, 0, 1, -6459744211124400), (1, 9, 1, 0, 9, 37228259609843400), (1, 9, 1, 8, 1, 37228259609843400), (1, 9, 9, 0, 1, 37228259609843400), (1, 17, 1, 0, 1, -6459744211124400), (9, 1, 1, 0, 9, -4643731547229600), (9, 1, 1, 8, 1, -23984182108857600), (9, 1, 9, 0, 1, -4643731547229600), (9, 9, 1, 0, 1, -4643731547229600), (17, 1, 1, 0, 1, 124831058062636800), (1, 1, 1, 1, 16, -6459744211124400), (1, 1, 1, 9, 8, 37228259609843400), (1, 1, 1, 17, 0, -6459744211124400), (1, 1, 9, 1, 8, 37228259609843400), (1, 1, 9, 9, 0, 37228259609843400), (1, 1, 17, 1, 0, -6459744211124400), (1, 9, 1, 1, 8, 37228259609843400), (1, 9, 1, 9, 0, 37228259609843400), (1, 9, 9, 1, 0, 37228259609843400), (1, 17, 1, 1, 0, -6459744211124400), (9, 1, 1, 1, 8, -23984182108857600), (9, 1, 1, 9, 0, -4643731547229600), (9, 1, 9, 1, 0, -4643731547229600), (9, 9, 1, 1, 0, -4643731547229600), (17, 1, 1, 1, 0, 124831058062636800), (2, 0, 0, 1, 17, 10766240351874000), (2, 0, 0, 9, 9, -62047099349739000), (2, 0, 0, 17, 1, 10766240351874000), (2, 0, 8, 1, 9, -62047099349739000), (2, 0, 8, 9, 1, -62047099349739000), (2, 0, 16, 1, 1, 10766240351874000), (2, 8, 0, 1, 9, -62047099349739000), (2, 8, 0, 9, 1, -62047099349739000), (2, 8, 8, 1, 1, -57127677857712000), (2, 16, 0, 1, 1, 10766240351874000), (10, 0, 0, 1, 9, -1753624113696000), (10, 0, 0, 9, 1, -1753624113696000), (10, 0, 8, 1, 1, 43516856852179200), (10, 8, 0, 1, 1, 43516856852179200), (18, 0, 0, 1, 1, -231937023160684800), (2, 0, 1, 0, 17, 10766240351874000), (2, 0, 1, 8, 9, -62047099349739000), (2, 0, 1, 16, 1, 10766240351874000), (2, 0, 9, 0, 9, -62047099349739000), (2, 0, 9, 8, 1, -62047099349739000), (2, 0, 17, 0, 1, 10766240351874000), (2, 8, 1, 0, 9, -62047099349739000), (2, 8, 1, 8, 1, -57127677857712000), (2, 8, 9, 0, 1, -62047099349739000), (2, 16, 1, 0, 1, 10766240351874000), (10, 0, 1, 0, 9, -1753624113696000), (10, 0, 1, 8, 1, 43516856852179200), (10, 0, 9, 0, 1, -1753624113696000), (10, 8, 1, 0, 1, 43516856852179200), (18, 0, 1, 0, 1, -231937023160684800), (2, 0, 1, 1, 16, 10766240351874000), (2, 0, 1, 9, 8, -62047099349739000), (2, 0, 1, 17, 0, 10766240351874000), (2, 0, 9, 1, 8, -62047099349739000), (2, 0, 9, 9, 0, -62047099349739000), (2, 0, 17, 1, 0, 10766240351874000), (2, 8, 1, 1, 8, -57127677857712000), (2, 8, 1, 9, 0, -62047099349739000), (2, 8, 9, 1, 0, -62047099349739000), (2, 16, 1, 1, 0, 10766240351874000), (10, 0, 1, 1, 8, 43516856852179200), (10, 0, 1, 9, 0, -1753624113696000), (10, 0, 9, 1, 0, -1753624113696000), (10, 8, 1, 1, 0, 43516856852179200), (18, 0, 1, 1, 0, -231937023160684800), (2, 1, 0, 0, 17, 10766240351874000), (2, 1, 0, 8, 9, -62047099349739000), (2, 1, 0, 16, 1, 10766240351874000), (2, 1, 8, 0, 9, -62047099349739000), (2, 1, 8, 8, 1, -57127677857712000), (2, 1, 16, 0, 1, 10766240351874000), (2, 9, 0, 0, 9, -62047099349739000), (2, 9, 0, 8, 1, -62047099349739000), (2, 9, 8, 0, 1, -62047099349739000), (2, 17, 0, 0, 1, 10766240351874000), (10, 1, 0, 0, 9, -1753624113696000), (10, 1, 0, 8, 1, 43516856852179200), (10, 1, 8, 0, 1, 43516856852179200), (10, 9, 0, 0, 1, -1753624113696000), (18, 1, 0, 0, 1, -231937023160684800), (2, 1, 0, 1, 16, 10766240351874000), (2, 1, 0, 9, 8, -62047099349739000), (2, 1, 0, 17, 0, 10766240351874000), (2, 1, 8, 1, 8, -57127677857712000), (2, 1, 8, 9, 0, -62047099349739000), (2, 1, 16, 1, 0, 10766240351874000), (2, 9, 0, 1, 8, -62047099349739000), (2, 9, 0, 9, 0, -62047099349739000), (2, 9, 8, 1, 0, -62047099349739000), (2, 17, 0, 1, 0, 10766240351874000), (10, 1, 0, 1, 8, 43516856852179200), (10, 1, 0, 9, 0, -1753624113696000), (10, 1, 8, 1, 0, 43516856852179200), (10, 9, 0, 1, 0, -1753624113696000), (18, 1, 0, 1, 0, -231937023160684800), (2, 1, 1, 0, 16, 10766240351874000), (2, 1, 1, 8, 8, -57127677857712000), (2, 1, 1, 16, 0, 10766240351874000), (2, 1, 9, 0, 8, -62047099349739000), (2, 1, 9, 8, 0, -62047099349739000), (2, 1, 17, 0, 0, 10766240351874000), (2, 9, 1, 0, 8, -62047099349739000), (2, 9, 1, 8, 0, -62047099349739000), (2, 9, 9, 0, 0, -62047099349739000), (2, 17, 1, 0, 0, 10766240351874000), (10, 1, 1, 0, 8, 43516856852179200), (10, 1, 1, 8, 0, 43516856852179200), (10, 1, 9, 0, 0, -1753624113696000), (10, 9, 1, 0, 0, -1753624113696000), (18, 1, 1, 0, 0, -231937023160684800), (3, 0, 0, 0, 17, -55711289150496000), (3, 0, 0, 8, 9, 162850977789192000), (3, 0, 0, 16, 1, -33103027500076800), (3, 0, 8, 0, 9, 162850977789192000), (3, 0, 8, 8, 1, 78494913212284800), (3, 0, 16, 0, 1, -33103027500076800), (3, 8, 0, 0, 9, 162850977789192000), (3, 8, 0, 8, 1, 78494913212284800), (3, 8, 8, 0, 1, 78494913212284800), (3, 16, 0, 0, 1, -33103027500076800), (11, 0, 0, 0, 9, -6555856301971200), (11, 0, 0, 8, 1, -21117681153777600), (11, 0, 8, 0, 1, -21117681153777600), (11, 8, 0, 0, 1, -21117681153777600), (19, 0, 0, 0, 1, 319186567525190400), (3, 0, 0, 1, 16, -33103027500076800), (3, 0, 0, 9, 8, 162850977789192000), (3, 0, 0, 17, 0, -55711289150496000), (3, 0, 8, 1, 8, 78494913212284800), (3, 0, 8, 9, 0, 162850977789192000), (3, 0, 16, 1, 0, -33103027500076800), (3, 8, 0, 1, 8, 78494913212284800), (3, 8, 0, 9, 0, 162850977789192000), (3, 8, 8, 1, 0, 78494913212284800), (3, 16, 0, 1, 0, -33103027500076800), (11, 0, 0, 1, 8, -21117681153777600), (11, 0, 0, 9, 0, -6555856301971200), (11, 0, 8, 1, 0, -21117681153777600), (11, 8, 0, 1, 0, -21117681153777600), (19, 0, 0, 1, 0, 319186567525190400), (3, 0, 1, 0, 16, -33103027500076800), (3, 0, 1, 8, 8, 78494913212284800), (3, 0, 1, 16, 0, -33103027500076800), (3, 0, 9, 0, 8, 162850977789192000), (3, 0, 9, 8, 0, 162850977789192000), (3, 0, 17, 0, 0, -55711289150496000), (3, 8, 1, 0, 8, 78494913212284800), (3, 8, 1, 8, 0, 78494913212284800), (3, 8, 9, 0, 0, 162850977789192000), (3, 16, 1, 0, 0, -33103027500076800), (11, 0, 1, 0, 8, -21117681153777600), (11, 0, 1, 8, 0, -21117681153777600), (11, 0, 9, 0, 0, -6555856301971200), (11, 8, 1, 0, 0, -21117681153777600), (19, 0, 1, 0, 0, 319186567525190400), (3, 1, 0, 0, 16, -33103027500076800), (3, 1, 0, 8, 8, 78494913212284800), (3, 1, 0, 16, 0, -33103027500076800), (3, 1, 8, 0, 8, 78494913212284800), (3, 1, 8, 8, 0, 78494913212284800), (3, 1, 16, 0, 0, -33103027500076800), (3, 9, 0, 0, 8, 162850977789192000), (3, 9, 0, 8, 0, 162850977789192000), (3, 9, 8, 0, 0, 162850977789192000), (3, 17, 0, 0, 0, -55711289150496000), (11, 1, 0, 0, 8, -21117681153777600), (11, 1, 0, 8, 0, -21117681153777600), (11, 1, 8, 0, 0, -21117681153777600), (11, 9, 0, 0, 0, -6555856301971200), (19, 1, 0, 0, 0, 319186567525190400), (4, 0, 0, 0, 16, 58274278239744000), (4, 0, 0, 8, 8, -180286048304208000), (4, 0, 0, 16, 0, 58274278239744000), (4, 0, 8, 0, 8, -180286048304208000), (4, 0, 8, 8, 0, -180286048304208000), (4, 0, 16, 0, 0, 58274278239744000), (4, 8, 0, 0, 8, -180286048304208000), (4, 8, 0, 8, 0, -180286048304208000), (4, 8, 8, 0, 0, -180286048304208000), (4, 16, 0, 0, 0, 58274278239744000), (12, 0, 0, 0, 8, -83526465476966400), (12, 0, 0, 8, 0, -83526465476966400), (12, 0, 8, 0, 0, -83526465476966400), (12, 8, 0, 0, 0, -83526465476966400), (20, 0, 0, 0, 0, -269553946576496400)]
private def n6L4V_triv_16 : List N6L4Tag := [(24, 0, 1, 1, 8, 1), (24, 1, 0, 1, 8, 1), (24, 1, 1, 0, 8, 1), (24, 0, 1, 8, 1, 1), (24, 1, 0, 8, 1, 1), (24, 1, 1, 8, 0, 1), (24, 0, 8, 1, 1, 1), (24, 1, 8, 0, 1, 1), (24, 1, 8, 1, 0, 1), (24, 8, 0, 1, 1, 1), (24, 8, 1, 0, 1, 1), (24, 8, 1, 1, 0, 1), (34, 0, 0, 0, 0, -12)]
private def n6L4Vc_triv_16 : List N6L4Tag := [(24, 0, 1, 1, 8, 12), (34, 0, 0, 0, 0, -12)]
private def n6L4U_triv_16 : List N6L4Tag := [(0, 1, 1, 1, 17, -2407860802267200), (0, 1, 1, 9, 9, -13296789542548848), (0, 1, 1, 17, 1, -2407860802267200), (0, 1, 9, 1, 9, -13296789542548848), (0, 1, 9, 9, 1, -13296789542548848), (0, 1, 17, 1, 1, -2407860802267200), (0, 9, 1, 1, 9, -13296789542548848), (0, 9, 1, 9, 1, -13296789542548848), (0, 9, 9, 1, 1, -13296789542548848), (0, 17, 1, 1, 1, -2407860802267200), (8, 1, 1, 1, 9, 5267617049217600), (8, 1, 1, 9, 1, 5267617049217600), (8, 1, 9, 1, 1, 5267617049217600), (8, 9, 1, 1, 1, 5267617049217600), (16, 1, 1, 1, 1, 15249017864640000), (1, 0, 1, 1, 17, 3611791203400800), (1, 0, 1, 9, 9, 19945184313823272), (1, 0, 1, 17, 1, 3611791203400800), (1, 0, 9, 1, 9, 19945184313823272), (1, 0, 9, 9, 1, 19945184313823272), (1, 0, 17, 1, 1, 3611791203400800), (1, 8, 1, 1, 9, 19945184313823272), (1, 8, 1, 9, 1, 19945184313823272), (1, 8, 9, 1, 1, 19945184313823272), (1, 16, 1, 1, 1, 3611791203400800), (9, 0, 1, 1, 9, -7901425573826400), (9, 0, 1, 9, 1, -7901425573826400), (9, 0, 9, 1, 1, -7901425573826400), (9, 8, 1, 1, 1, -18048838954809600), (17, 0, 1, 1, 1, 22230557995161600), (1, 1, 0, 1, 17, 3611791203400800), (1, 1, 0, 9, 9, 19945184313823272), (1, 1, 0, 17, 1, 3611791203400800), (1, 1, 8, 1, 9, 19945184313823272), (1, 1, 8, 9, 1, 19945184313823272), (1, 1, 16, 1, 1, 3611791203400800), (1, 9, 0, 1, 9, 19945184313823272), (1, 9, 0, 9, 1, 19945184313823272), (1, 9, 8, 1, 1, 19945184313823272), (1, 17, 0, 1, 1, 3611791203400800), (9, 1, 0, 1, 9, -7901425573826400), (9, 1, 0, 9, 1, -7901425573826400), (9, 1, 8, 1, 1, -18048838954809600), (9, 9, 0, 1, 1, -7901425573826400), (17, 1, 0, 1, 1, 22230557995161600), (1, 1, 1, 0, 17, 3611791203400800), (1, 1, 1, 8, 9, 19945184313823272), (1, 1, 1, 16, 1, 3611791203400800), (1, 1, 9, 0, 9, 19945184313823272), (1, 1, 9, 8, 1, 19945184313823272), (1, 1, 17, 0, 1, 3611791203400800), (1, 9, 1, 0, 9, 19945184313823272), (1, 9, 1, 8, 1, 19945184313823272), (1, 9, 9, 0, 1, 19945184313823272), (1, 17, 1, 0, 1, 3611791203400800), (9, 1, 1, 0, 9, -7901425573826400), (9, 1, 1, 8, 1, -18048838954809600), (9, 1, 9, 0, 1, -7901425573826400), (9, 9, 1, 0, 1, -7901425573826400), (17, 1, 1, 0, 1, 22230557995161600), (1, 1, 1, 1, 16, 3611791203400800), (1, 1, 1, 9, 8, 19945184313823272), (1, 1, 1, 17, 0, 3611791203400800), (1, 1, 9, 1, 8, 19945184313823272), (1, 1, 9, 9, 0, 19945184313823272), (1, 1, 17, 1, 0, 3611791203400800), (1, 9, 1, 1, 8, 19945184313823272), (1, 9, 1, 9, 0, 19945184313823272), (1, 9, 9, 1, 0, 19945184313823272), (1, 17, 1, 1, 0, 3611791203400800), (9, 1, 1, 1, 8, -18048838954809600), (9, 1, 1, 9, 0, -7901425573826400), (9, 1, 9, 1, 0, -7901425573826400), (9, 9, 1, 1, 0, -7901425573826400), (17, 1, 1, 1, 0, 22230557995161600), (2, 0, 0, 1, 17, -6019652005668000), (2, 0, 0, 9, 9, -33241973856372120), (2, 0, 0, 17, 1, -6019652005668000), (2, 0, 8, 1, 9, -33241973856372120), (2, 0, 8, 9, 1, -33241973856372120), (2, 0, 16, 1, 1, -6019652005668000), (2, 8, 0, 1, 9, -33241973856372120), (2, 8, 0, 9, 1, -33241973856372120), (2, 8, 8, 1, 1, -42478171800220800), (2, 16, 0, 1, 1, -6019652005668000), (10, 0, 0, 1, 9, -2536010256729600), (10, 0, 0, 9, 1, -2536010256729600), (10, 0, 8, 1, 1, 49721988331411200), (10, 8, 0, 1, 1, 49721988331411200), (18, 0, 0, 1, 1, -75028133233670400), (2, 0, 1, 0, 17, -6019652005668000), (2, 0, 1, 8, 9, -33241973856372120), (2, 0, 1, 16, 1, -6019652005668000), (2, 0, 9, 0, 9, -33241973856372120), (2, 0, 9, 8, 1, -33241973856372120), (2, 0, 17, 0, 1, -6019652005668000), (2, 8, 1, 0, 9, -33241973856372120), (2, 8, 1, 8, 1, -42478171800220800), (2, 8, 9, 0, 1, -33241973856372120), (2, 16, 1, 0, 1, -6019652005668000), (10, 0, 1, 0, 9, -2536010256729600), (10, 0, 1, 8, 1, 49721988331411200), (10, 0, 9, 0, 1, -2536010256729600), (10, 8, 1, 0, 1, 49721988331411200), (18, 0, 1, 0, 1, -75028133233670400), (2, 0, 1, 1, 16, -6019652005668000), (2, 0, 1, 9, 8, -33241973856372120), (2, 0, 1, 17, 0, -6019652005668000), (2, 0, 9, 1, 8, -33241973856372120), (2, 0, 9, 9, 0, -33241973856372120), (2, 0, 17, 1, 0, -6019652005668000), (2, 8, 1, 1, 8, -42478171800220800), (2, 8, 1, 9, 0, -33241973856372120), (2, 8, 9, 1, 0, -33241973856372120), (2, 16, 1, 1, 0, -6019652005668000), (10, 0, 1, 1, 8, 49721988331411200), (10, 0, 1, 9, 0, -2536010256729600), (10, 0, 9, 1, 0, -2536010256729600), (10, 8, 1, 1, 0, 49721988331411200), (18, 0, 1, 1, 0, -75028133233670400), (2, 1, 0, 0, 17, -6019652005668000), (2, 1, 0, 8, 9, -33241973856372120), (2, 1, 0, 16, 1, -6019652005668000), (2, 1, 8, 0, 9, -33241973856372120), (2, 1, 8, 8, 1, -42478171800220800), (2, 1, 16, 0, 1, -6019652005668000), (2, 9, 0, 0, 9, -33241973856372120), (2, 9, 0, 8, 1, -33241973856372120), (2, 9, 8, 0, 1, -33241973856372120), (2, 17, 0, 0, 1, -6019652005668000), (10, 1, 0, 0, 9, -2536010256729600), (10, 1, 0, 8, 1, 49721988331411200), (10, 1, 8, 0, 1, 49721988331411200), (10, 9, 0, 0, 1, -2536010256729600), (18, 1, 0, 0, 1, -75028133233670400), (2, 1, 0, 1, 16, -6019652005668000), (2, 1, 0, 9, 8, -33241973856372120), (2, 1, 0, 17, 0, -6019652005668000), (2, 1, 8, 1, 8, -42478171800220800), (2, 1, 8, 9, 0, -33241973856372120), (2, 1, 16, 1, 0, -6019652005668000), (2, 9, 0, 1, 8, -33241973856372120), (2, 9, 0, 9, 0, -33241973856372120), (2, 9, 8, 1, 0, -33241973856372120), (2, 17, 0, 1, 0, -6019652005668000), (10, 1, 0, 1, 8, 49721988331411200), (10, 1, 0, 9, 0, -2536010256729600), (10, 1, 8, 1, 0, 49721988331411200), (10, 9, 0, 1, 0, -2536010256729600), (18, 1, 0, 1, 0, -75028133233670400), (2, 1, 1, 0, 16, -6019652005668000), (2, 1, 1, 8, 8, -42478171800220800), (2, 1, 1, 16, 0, -6019652005668000), (2, 1, 9, 0, 8, -33241973856372120), (2, 1, 9, 8, 0, -33241973856372120), (2, 1, 17, 0, 0, -6019652005668000), (2, 9, 1, 0, 8, -33241973856372120), (2, 9, 1, 8, 0, -33241973856372120), (2, 9, 9, 0, 0, -33241973856372120), (2, 17, 1, 0, 0, -6019652005668000), (10, 1, 1, 0, 8, 49721988331411200), (10, 1, 1, 8, 0, 49721988331411200), (10, 1, 9, 0, 0, -2536010256729600), (10, 9, 1, 0, 0, -2536010256729600), (18, 1, 1, 0, 0, -75028133233670400), (3, 0, 0, 0, 17, 269788325184000), (3, 0, 0, 8, 9, 78494913212284800), (3, 0, 0, 16, 1, 13853630498198400), (3, 0, 8, 0, 9, 78494913212284800), (3, 0, 8, 8, 1, 66421885660300800), (3, 0, 16, 0, 1, 13853630498198400), (3, 8, 0, 0, 9, 78494913212284800), (3, 8, 0, 8, 1, 66421885660300800), (3, 8, 8, 0, 1, 66421885660300800), (3, 16, 0, 0, 1, 13853630498198400), (11, 0, 0, 0, 9, 53957665036800000), (11, 0, 0, 8, 1, -72188611111108800), (11, 0, 8, 0, 1, -72188611111108800), (11, 8, 0, 0, 1, -72188611111108800), (19, 0, 0, 0, 1, 145442886106694400), (3, 0, 0, 1, 16, 13853630498198400), (3, 0, 0, 9, 8, 78494913212284800), (3, 0, 0, 17, 0, 269788325184000), (3, 0, 8, 1, 8, 66421885660300800), (3, 0, 8, 9, 0, 78494913212284800), (3, 0, 16, 1, 0, 13853630498198400), (3, 8, 0, 1, 8, 66421885660300800), (3, 8, 0, 9, 0, 78494913212284800), (3, 8, 8, 1, 0, 66421885660300800), (3, 16, 0, 1, 0, 13853630498198400), (11, 0, 0, 1, 8, -72188611111108800), (11, 0, 0, 9, 0, 53957665036800000), (11, 0, 8, 1, 0, -72188611111108800), (11, 8, 0, 1, 0, -72188611111108800), (19, 0, 0, 1, 0, 145442886106694400), (3, 0, 1, 0, 16, 13853630498198400), (3, 0, 1, 8, 8, 66421885660300800), (3, 0, 1, 16, 0, 13853630498198400), (3, 0, 9, 0, 8, 78494913212284800), (3, 0, 9, 8, 0, 78494913212284800), (3, 0, 17, 0, 0, 269788325184000), (3, 8, 1, 0, 8, 66421885660300800), (3, 8, 1, 8, 0, 66421885660300800), (3, 8, 9, 0, 0, 78494913212284800), (3, 16, 1, 0, 0, 13853630498198400), (11, 0, 1, 0, 8, -72188611111108800), (11, 0, 1, 8, 0, -72188611111108800), (11, 0, 9, 0, 0, 53957665036800000), (11, 8, 1, 0, 0, -72188611111108800), (19, 0, 1, 0, 0, 145442886106694400), (3, 1, 0, 0, 16, 13853630498198400), (3, 1, 0, 8, 8, 66421885660300800), (3, 1, 0, 16, 0, 13853630498198400), (3, 1, 8, 0, 8, 66421885660300800), (3, 1, 8, 8, 0, 66421885660300800), (3, 1, 16, 0, 0, 13853630498198400), (3, 9, 0, 0, 8, 78494913212284800), (3, 9, 0, 8, 0, 78494913212284800), (3, 9, 8, 0, 0, 78494913212284800), (3, 17, 0, 0, 0, 269788325184000), (11, 1, 0, 0, 8, -72188611111108800), (11, 1, 0, 8, 0, -72188611111108800), (11, 1, 8, 0, 0, -72188611111108800), (11, 9, 0, 0, 0, 53957665036800000), (19, 1, 0, 0, 0, 145442886106694400), (4, 0, 0, 0, 16, -57977511082041600), (4, 0, 0, 8, 8, -106822687356604800), (4, 0, 0, 16, 0, -57977511082041600), (4, 0, 8, 0, 8, -106822687356604800), (4, 0, 8, 8, 0, -106822687356604800), (4, 0, 16, 0, 0, -57977511082041600), (4, 8, 0, 0, 8, -106822687356604800), (4, 8, 0, 8, 0, -106822687356604800), (4, 8, 8, 0, 0, -106822687356604800), (4, 16, 0, 0, 0, -57977511082041600), (12, 0, 0, 0, 8, 32455535519635200), (12, 0, 0, 8, 0, 32455535519635200), (12, 0, 8, 0, 0, 32455535519635200), (12, 8, 0, 0, 0, 32455535519635200), (20, 0, 0, 0, 0, -219392351126009040)]
private def n6L4V_triv_17 : List N6L4Tag := [(1, 8, 8, 8, 9, 2), (1, 8, 8, 9, 8, 2), (1, 8, 9, 8, 8, 2), (1, 9, 8, 8, 8, 2), (9, 0, 8, 8, 9, -3), (9, 0, 8, 9, 8, -3), (9, 0, 9, 8, 8, -3), (9, 8, 0, 8, 9, -3), (9, 8, 0, 9, 8, -3), (9, 9, 0, 8, 8, -3), (9, 8, 8, 0, 9, -3), (9, 8, 9, 0, 8, -3), (9, 9, 8, 0, 8, -3), (9, 8, 8, 9, 0, -3), (9, 8, 9, 8, 0, -3), (9, 9, 8, 8, 0, -3), (34, 0, 0, 0, 0, 28)]
private def n6L4Vc_triv_17 : List N6L4Tag := [(1, 8, 8, 8, 9, 8), (9, 0, 8, 8, 9, -36), (34, 0, 0, 0, 0, 28)]
private def n6L4U_triv_17 : List N6L4Tag := [(8, 1, 1, 1, 9, 646279191532800), (8, 1, 1, 9, 1, 646279191532800), (8, 1, 9, 1, 1, 646279191532800), (8, 9, 1, 1, 1, 646279191532800), (16, 1, 1, 1, 1, 8784911908755360), (9, 0, 1, 1, 9, -969418787299200), (9, 0, 1, 9, 1, -969418787299200), (9, 0, 9, 1, 1, -969418787299200), (9, 8, 1, 1, 1, -580044899145600), (17, 0, 1, 1, 1, -10454297600880000), (9, 1, 0, 1, 9, -969418787299200), (9, 1, 0, 9, 1, -969418787299200), (9, 1, 8, 1, 1, -580044899145600), (9, 9, 0, 1, 1, -969418787299200), (17, 1, 0, 1, 1, -10454297600880000), (9, 1, 1, 0, 9, -969418787299200), (9, 1, 1, 8, 1, -580044899145600), (9, 1, 9, 0, 1, -969418787299200), (9, 9, 1, 0, 1, -969418787299200), (17, 1, 1, 0, 1, -10454297600880000), (9, 1, 1, 1, 8, -580044899145600), (9, 1, 1, 9, 0, -969418787299200), (9, 1, 9, 1, 0, -969418787299200), (9, 9, 1, 1, 0, -969418787299200), (17, 1, 1, 1, 0, -10454297600880000), (2, 8, 8, 1, 1, -1746065063579760), (10, 0, 0, 1, 9, 650864334506400), (10, 0, 0, 9, 1, 650864334506400), (10, 0, 8, 1, 1, 3274555796920800), (10, 8, 0, 1, 1, 3274555796920800), (18, 0, 0, 1, 1, 9860763285475200), (2, 8, 1, 8, 1, -1746065063579760), (10, 0, 1, 0, 9, 650864334506400), (10, 0, 1, 8, 1, 3274555796920800), (10, 0, 9, 0, 1, 650864334506400), (10, 8, 1, 0, 1, 3274555796920800), (18, 0, 1, 0, 1, 9860763285475200), (2, 8, 1, 1, 8, -1746065063579760), (10, 0, 1, 1, 8, 3274555796920800), (10, 0, 1, 9, 0, 650864334506400), (10, 0, 9, 1, 0, 650864334506400), (10, 8, 1, 1, 0, 3274555796920800), (18, 0, 1, 1, 0, 9860763285475200), (2, 1, 8, 8, 1, -1746065063579760), (10, 1, 0, 0, 9, 650864334506400), (10, 1, 0, 8, 1, 3274555796920800), (10, 1, 8, 0, 1, 3274555796920800), (10, 9, 0, 0, 1, 650864334506400), (18, 1, 0, 0, 1, 9860763285475200), (2, 1, 8, 1, 8, -1746065063579760), (10, 1, 0, 1, 8, 3274555796920800), (10, 1, 0, 9, 0, 650864334506400), (10, 1, 8, 1, 0, 3274555796920800), (10, 9, 0, 1, 0, 650864334506400), (18, 1, 0, 1, 0, 9860763285475200), (2, 1, 1, 8, 8, -1746065063579760), (10, 1, 1, 0, 8, 3274555796920800), (10, 1, 1, 8, 0, 3274555796920800), (10, 1, 9, 0, 0, 650864334506400), (10, 9, 1, 0, 0, 650864334506400), (18, 1, 1, 0, 0, 9860763285475200), (3, 0, 0, 0, 17, 229320076406400), (3, 0, 0, 8, 9, 1547910515743200), (3, 0, 0, 16, 1, 92739736782000), (3, 0, 8, 0, 9, 1547910515743200), (3, 0, 8, 8, 1, 2633808524608800), (3, 0, 16, 0, 1, 92739736782000), (3, 8, 0, 0, 9, 1547910515743200), (3, 8, 0, 8, 1, 2633808524608800), (3, 8, 8, 0, 1, 2633808524608800), (3, 16, 0, 0, 1, 92739736782000), (11, 0, 0, 0, 9, 2441584342915200), (11, 0, 0, 8, 1, -7382083047847200), (11, 0, 8, 0, 1, -7382083047847200), (11, 8, 0, 0, 1, -7382083047847200), (19, 0, 0, 0, 1, -6771686962118400), (3, 0, 0, 1, 16, 92739736782000), (3, 0, 0, 9, 8, 1547910515743200), (3, 0, 0, 17, 0, 229320076406400), (3, 0, 8, 1, 8, 2633808524608800), (3, 0, 8, 9, 0, 1547910515743200), (3, 0, 16, 1, 0, 92739736782000), (3, 8, 0, 1, 8, 2633808524608800), (3, 8, 0, 9, 0, 1547910515743200), (3, 8, 8, 1, 0, 2633808524608800), (3, 16, 0, 1, 0, 92739736782000), (11, 0, 0, 1, 8, -7382083047847200), (11, 0, 0, 9, 0, 2441584342915200), (11, 0, 8, 1, 0, -7382083047847200), (11, 8, 0, 1, 0, -7382083047847200), (19, 0, 0, 1, 0, -6771686962118400), (3, 0, 1, 0, 16, 92739736782000), (3, 0, 1, 8, 8, 2633808524608800), (3, 0, 1, 16, 0, 92739736782000), (3, 0, 9, 0, 8, 1547910515743200), (3, 0, 9, 8, 0, 1547910515743200), (3, 0, 17, 0, 0, 229320076406400), (3, 8, 1, 0, 8, 2633808524608800), (3, 8, 1, 8, 0, 2633808524608800), (3, 8, 9, 0, 0, 1547910515743200), (3, 16, 1, 0, 0, 92739736782000), (11, 0, 1, 0, 8, -7382083047847200), (11, 0, 1, 8, 0, -7382083047847200), (11, 0, 9, 0, 0, 2441584342915200), (11, 8, 1, 0, 0, -7382083047847200), (19, 0, 1, 0, 0, -6771686962118400), (3, 1, 0, 0, 16, 92739736782000), (3, 1, 0, 8, 8, 2633808524608800), (3, 1, 0, 16, 0, 92739736782000), (3, 1, 8, 0, 8, 2633808524608800), (3, 1, 8, 8, 0, 2633808524608800), (3, 1, 16, 0, 0, 92739736782000), (3, 9, 0, 0, 8, 1547910515743200), (3, 9, 0, 8, 0, 1547910515743200), (3, 9, 8, 0, 0, 1547910515743200), (3, 17, 0, 0, 0, 229320076406400), (11, 1, 0, 0, 8, -7382083047847200), (11, 1, 0, 8, 0, -7382083047847200), (11, 1, 8, 0, 0, -7382083047847200), (11, 9, 0, 0, 0, 2441584342915200), (19, 1, 0, 0, 0, -6771686962118400), (4, 0, 0, 0, 16, -1281494544624000), (4, 0, 0, 8, 8, -3029868323126400), (4, 0, 0, 16, 0, -1281494544624000), (4, 0, 8, 0, 8, -3029868323126400), (4, 0, 8, 8, 0, -3029868323126400), (4, 0, 16, 0, 0, -1281494544624000), (4, 8, 0, 0, 8, -3029868323126400), (4, 8, 0, 8, 0, -3029868323126400), (4, 8, 8, 0, 0, -3029868323126400), (4, 16, 0, 0, 0, -1281494544624000), (12, 0, 0, 0, 8, 6075325892613600), (12, 0, 0, 8, 0, 6075325892613600), (12, 0, 8, 0, 0, 6075325892613600), (12, 8, 0, 0, 0, 6075325892613600), (20, 0, 0, 0, 0, 1305641830852800)]
private def n6L4V_triv_18 : List N6L4Tag := [(0, 8, 8, 8, 10, 2), (0, 8, 8, 10, 8, 2), (0, 8, 10, 8, 8, 2), (0, 10, 8, 8, 8, 2), (8, 0, 8, 8, 10, -3), (8, 0, 8, 10, 8, -3), (8, 0, 10, 8, 8, -3), (8, 2, 8, 8, 8, -3), (8, 8, 0, 8, 10, -3), (8, 8, 0, 10, 8, -3), (8, 8, 2, 8, 8, -3), (8, 10, 0, 8, 8, -3), (8, 8, 8, 0, 10, -3), (8, 8, 8, 2, 8, -3), (8, 8, 10, 0, 8, -3), (8, 10, 8, 0, 8, -3), (8, 8, 8, 8, 2, -3), (8, 8, 8, 10, 0, -3), (8, 8, 10, 8, 0, -3), (8, 10, 8, 8, 0, -3), (16, 0, 0, 8, 10, 5), (16, 0, 0, 10, 8, 5), (16, 0, 2, 8, 8, 5), (16, 2, 0, 8, 8, 5), (16, 0, 8, 0, 10, 5), (16, 0, 8, 2, 8, 5), (16, 0, 10, 0, 8, 5), (16, 2, 8, 0, 8, 5), (16, 0, 8, 8, 2, 5), (16, 0, 8, 10, 0, 5), (16, 0, 10, 8, 0, 5), (16, 2, 8, 8, 0, 5), (16, 8, 0, 0, 10, 5), (16, 8, 0, 2, 8, 5), (16, 8, 2, 0, 8, 5), (16, 10, 0, 0, 8, 5), (16, 8, 0, 8, 2, 5), (16, 8, 0, 10, 0, 5), (16, 8, 2, 8, 0, 5), (16, 10, 0, 8, 0, 5), (16, 8, 8, 0, 2, 5), (16, 8, 8, 2, 0, 5), (16, 8, 10, 0, 0, 5), (16, 10, 8, 0, 0, 5), (34, 0, 0, 0, 0, -80)]
private def n6L4Vc_triv_18 : List N6L4Tag := [(0, 8, 8, 8, 10, 8), (8, 0, 8, 8, 10, -36), (8, 2, 8, 8, 8, -12), (16, 0, 0, 8, 10, 60), (16, 0, 2, 8, 8, 60), (34, 0, 0, 0, 0, -80)]
private def n6L4U_triv_18 : List N6L4Tag := [(0, 1, 1, 1, 17, 1726645281177600), (0, 1, 1, 17, 1, 1726645281177600), (0, 1, 17, 1, 1, 1726645281177600), (0, 17, 1, 1, 1, 1726645281177600), (1, 0, 1, 1, 17, -2589967921766400), (1, 0, 1, 17, 1, -2589967921766400), (1, 0, 17, 1, 1, -2589967921766400), (1, 16, 1, 1, 1, -2589967921766400), (9, 8, 1, 1, 1, -1645708783622400), (17, 0, 1, 1, 1, 4073803710278400), (1, 1, 0, 1, 17, -2589967921766400), (1, 1, 0, 17, 1, -2589967921766400), (1, 1, 16, 1, 1, -2589967921766400), (1, 17, 0, 1, 1, -2589967921766400), (9, 1, 8, 1, 1, -1645708783622400), (17, 1, 0, 1, 1, 4073803710278400), (1, 1, 1, 0, 17, -2589967921766400), (1, 1, 1, 16, 1, -2589967921766400), (1, 1, 17, 0, 1, -2589967921766400), (1, 17, 1, 0, 1, -2589967921766400), (9, 1, 1, 8, 1, -1645708783622400), (17, 1, 1, 0, 1, 4073803710278400), (1, 1, 1, 1, 16, -2589967921766400), (1, 1, 1, 17, 0, -2589967921766400), (1, 1, 17, 1, 0, -2589967921766400), (1, 17, 1, 1, 0, -2589967921766400), (9, 1, 1, 1, 8, -1645708783622400), (17, 1, 1, 1, 0, 4073803710278400), (2, 0, 0, 1, 17, 4316613202944000), (2, 0, 0, 17, 1, 4316613202944000), (2, 0, 16, 1, 1, 4316613202944000), (2, 16, 0, 1, 1, 4316613202944000), (10, 0, 0, 1, 9, 1173579214550400), (10, 0, 0, 9, 1, 1173579214550400), (10, 0, 8, 1, 1, -283277741443200), (10, 8, 0, 1, 1, -283277741443200), (18, 0, 0, 1, 1, -3267811088791200), (2, 0, 1, 0, 17, 4316613202944000), (2, 0, 1, 16, 1, 4316613202944000), (2, 0, 17, 0, 1, 4316613202944000), (2, 16, 1, 0, 1, 4316613202944000), (10, 0, 1, 0, 9, 1173579214550400), (10, 0, 1, 8, 1, -283277741443200), (10, 0, 9, 0, 1, 1173579214550400), (10, 8, 1, 0, 1, -283277741443200), (18, 0, 1, 0, 1, -3267811088791200), (2, 0, 1, 1, 16, 4316613202944000), (2, 0, 1, 17, 0, 4316613202944000), (2, 0, 17, 1, 0, 4316613202944000), (2, 16, 1, 1, 0, 4316613202944000), (10, 0, 1, 1, 8, -283277741443200), (10, 0, 1, 9, 0, 1173579214550400), (10, 0, 9, 1, 0, 1173579214550400), (10, 8, 1, 1, 0, -283277741443200), (18, 0, 1, 1, 0, -3267811088791200), (2, 1, 0, 0, 17, 4316613202944000), (2, 1, 0, 16, 1, 4316613202944000), (2, 1, 16, 0, 1, 4316613202944000), (2, 17, 0, 0, 1, 4316613202944000), (10, 1, 0, 0, 9, 1173579214550400), (10, 1, 0, 8, 1, -283277741443200), (10, 1, 8, 0, 1, -283277741443200), (10, 9, 0, 0, 1, 1173579214550400), (18, 1, 0, 0, 1, -3267811088791200), (2, 1, 0, 1, 16, 4316613202944000), (2, 1, 0, 17, 0, 4316613202944000), (2, 1, 16, 1, 0, 4316613202944000), (2, 17, 0, 1, 0, 4316613202944000), (10, 1, 0, 1, 8, -283277741443200), (10, 1, 0, 9, 0, 1173579214550400), (10, 1, 8, 1, 0, -283277741443200), (10, 9, 0, 1, 0, 1173579214550400), (18, 1, 0, 1, 0, -3267811088791200), (2, 1, 1, 0, 16, 4316613202944000), (2, 1, 1, 16, 0, 4316613202944000), (2, 1, 17, 0, 0, 4316613202944000), (2, 17, 1, 0, 0, 4316613202944000), (10, 1, 1, 0, 8, -283277741443200), (10, 1, 1, 8, 0, -283277741443200), (10, 1, 9, 0, 0, 1173579214550400), (10, 9, 1, 0, 0, 1173579214550400), (18, 1, 1, 0, 0, -3267811088791200), (3, 0, 0, 0, 17, -10063104529363200), (3, 0, 0, 8, 9, 2153248070374800), (3, 0, 0, 16, 1, -9759592663531200), (3, 0, 8, 0, 9, 2153248070374800), (3, 0, 8, 8, 1, -1203930401133600), (3, 0, 16, 0, 1, -9759592663531200), (3, 8, 0, 0, 9, 2153248070374800), (3, 8, 0, 8, 1, -1203930401133600), (3, 8, 8, 0, 1, -1203930401133600), (3, 16, 0, 0, 1, -9759592663531200), (11, 0, 0, 0, 9, -9624698500939200), (11, 0, 0, 8, 1, 3723078887539200), (11, 0, 8, 0, 1, 3723078887539200), (11, 8, 0, 0, 1, 3723078887539200), (19, 0, 0, 0, 1, -2455073759174400), (3, 0, 0, 1, 16, -9759592663531200), (3, 0, 0, 9, 8, 2153248070374800), (3, 0, 0, 17, 0, -10063104529363200), (3, 0, 8, 1, 8, -1203930401133600), (3, 0, 8, 9, 0, 2153248070374800), (3, 0, 16, 1, 0, -9759592663531200), (3, 8, 0, 1, 8, -1203930401133600), (3, 8, 0, 9, 0, 2153248070374800), (3, 8, 8, 1, 0, -1203930401133600), (3, 16, 0, 1, 0, -9759592663531200), (11, 0, 0, 1, 8, 3723078887539200), (11, 0, 0, 9, 0, -9624698500939200), (11, 0, 8, 1, 0, 3723078887539200), (11, 8, 0, 1, 0, 3723078887539200), (19, 0, 0, 1, 0, -2455073759174400), (3, 0, 1, 0, 16, -9759592663531200), (3, 0, 1, 8, 8, -1203930401133600), (3, 0, 1, 16, 0, -9759592663531200), (3, 0, 9, 0, 8, 2153248070374800), (3, 0, 9, 8, 0, 2153248070374800), (3, 0, 17, 0, 0, -10063104529363200), (3, 8, 1, 0, 8, -1203930401133600), (3, 8, 1, 8, 0, -1203930401133600), (3, 8, 9, 0, 0, 2153248070374800), (3, 16, 1, 0, 0, -9759592663531200), (11, 0, 1, 0, 8, 3723078887539200), (11, 0, 1, 8, 0, 3723078887539200), (11, 0, 9, 0, 0, -9624698500939200), (11, 8, 1, 0, 0, 3723078887539200), (19, 0, 1, 0, 0, -2455073759174400), (3, 1, 0, 0, 16, -9759592663531200), (3, 1, 0, 8, 8, -1203930401133600), (3, 1, 0, 16, 0, -9759592663531200), (3, 1, 8, 0, 8, -1203930401133600), (3, 1, 8, 8, 0, -1203930401133600), (3, 1, 16, 0, 0, -9759592663531200), (3, 9, 0, 0, 8, 2153248070374800), (3, 9, 0, 8, 0, 2153248070374800), (3, 9, 8, 0, 0, 2153248070374800), (3, 17, 0, 0, 0, -10063104529363200), (11, 1, 0, 0, 8, 3723078887539200), (11, 1, 0, 8, 0, 3723078887539200), (11, 1, 8, 0, 0, 3723078887539200), (11, 9, 0, 0, 0, -9624698500939200), (19, 1, 0, 0, 0, -2455073759174400), (4, 0, 0, 0, 16, 22938752348769600), (4, 0, 0, 8, 8, -1284866898688800), (4, 0, 0, 16, 0, 22938752348769600), (4, 0, 8, 0, 8, -1284866898688800), (4, 0, 8, 8, 0, -1284866898688800), (4, 0, 16, 0, 0, 22938752348769600), (4, 8, 0, 0, 8, -1284866898688800), (4, 8, 0, 8, 0, -1284866898688800), (4, 8, 8, 0, 0, -1284866898688800), (4, 16, 0, 0, 0, 22938752348769600), (12, 0, 0, 0, 8, -6050003192251200), (12, 0, 0, 8, 0, -6050003192251200), (12, 0, 8, 0, 0, -6050003192251200), (12, 8, 0, 0, 0, -6050003192251200), (20, 0, 0, 0, 0, 19917123106708800)]
private def n6L4V_triv_19 : List N6L4Tag := [(0, 8, 8, 9, 9, 2), (0, 8, 9, 8, 9, 2), (0, 8, 9, 9, 8, 2), (0, 9, 8, 8, 9, 2), (0, 9, 8, 9, 8, 2), (0, 9, 9, 8, 8, 2), (8, 0, 8, 9, 9, -3), (8, 0, 9, 8, 9, -3), (8, 0, 9, 9, 8, -3), (8, 1, 8, 8, 9, -3), (8, 1, 8, 9, 8, -3), (8, 1, 9, 8, 8, -3), (8, 8, 0, 9, 9, -3), (8, 8, 1, 8, 9, -3), (8, 8, 1, 9, 8, -3), (8, 9, 0, 8, 9, -3), (8, 9, 0, 9, 8, -3), (8, 9, 1, 8, 8, -3), (8, 8, 8, 1, 9, -3), (8, 8, 9, 0, 9, -3), (8, 8, 9, 1, 8, -3), (8, 9, 8, 0, 9, -3), (8, 9, 8, 1, 8, -3), (8, 9, 9, 0, 8, -3), (8, 8, 8, 9, 1, -3), (8, 8, 9, 8, 1, -3), (8, 8, 9, 9, 0, -3), (8, 9, 8, 8, 1, -3), (8, 9, 8, 9, 0, -3), (8, 9, 9, 8, 0, -3), (16, 0, 0, 9, 9, 5), (16, 0, 1, 8, 9, 5), (16, 0, 1, 9, 8, 5), (16, 1, 0, 8, 9, 5), (16, 1, 0, 9, 8, 5), (16, 0, 8, 1, 9, 5), (16, 0, 9, 0, 9, 5), (16, 0, 9, 1, 8, 5), (16, 1, 8, 0, 9, 5), (16, 1, 9, 0, 8, 5), (16, 0, 8, 9, 1, 5), (16, 0, 9, 8, 1, 5), (16, 0, 9, 9, 0, 5), (16, 1, 8, 9, 0, 5), (16, 1, 9, 8, 0, 5), (16, 8, 0, 1, 9, 5), (16, 8, 1, 0, 9, 5), (16, 9, 0, 0, 9, 5), (16, 9, 0, 1, 8, 5), (16, 9, 1, 0, 8, 5), (16, 8, 0, 9, 1, 5), (16, 8, 1, 9, 0, 5), (16, 9, 0, 8, 1, 5), (16, 9, 0, 9, 0, 5), (16, 9, 1, 8, 0, 5), (16, 8, 9, 0, 1, 5), (16, 8, 9, 1, 0, 5), (16, 9, 8, 0, 1, 5), (16, 9, 8, 1, 0, 5), (16, 9, 9, 0, 0, 5), (34, 0, 0, 0, 0, -90)]
private def n6L4Vc_triv_19 : List N6L4Tag := [(0, 8, 8, 9, 9, 12), (8, 0, 8, 9, 9, -36), (8, 1, 8, 8, 9, -36), (16, 0, 0, 9, 9, 30), (16, 0, 1, 8, 9, 120), (34, 0, 0, 0, 0, -90)]
private def n6L4U_triv_19 : List N6L4Tag := [(0, 1, 1, 9, 9, 2302193708236800), (0, 1, 9, 1, 9, 2302193708236800), (0, 1, 9, 9, 1, 2302193708236800), (0, 9, 1, 1, 9, 2302193708236800), (0, 9, 1, 9, 1, 2302193708236800), (0, 9, 9, 1, 1, 2302193708236800), (16, 1, 1, 1, 1, 8029958398893312), (1, 0, 1, 9, 9, -3453290562355200), (1, 0, 9, 1, 9, -3453290562355200), (1, 0, 9, 9, 1, -3453290562355200), (1, 8, 1, 1, 9, -3453290562355200), (1, 8, 1, 9, 1, -3453290562355200), (1, 8, 9, 1, 1, -3453290562355200), (9, 8, 1, 1, 1, 2032809646022400), (17, 0, 1, 1, 1, -18157968332346528), (1, 1, 0, 9, 9, -3453290562355200), (1, 1, 8, 1, 9, -3453290562355200), (1, 1, 8, 9, 1, -3453290562355200), (1, 9, 0, 1, 9, -3453290562355200), (1, 9, 0, 9, 1, -3453290562355200), (1, 9, 8, 1, 1, -3453290562355200), (9, 1, 8, 1, 1, 2032809646022400), (17, 1, 0, 1, 1, -18157968332346528), (1, 1, 1, 8, 9, -3453290562355200), (1, 1, 9, 0, 9, -3453290562355200), (1, 1, 9, 8, 1, -3453290562355200), (1, 9, 1, 0, 9, -3453290562355200), (1, 9, 1, 8, 1, -3453290562355200), (1, 9, 9, 0, 1, -3453290562355200), (9, 1, 1, 8, 1, 2032809646022400), (17, 1, 1, 0, 1, -18157968332346528), (1, 1, 1, 9, 8, -3453290562355200), (1, 1, 9, 1, 8, -3453290562355200), (1, 1, 9, 9, 0, -3453290562355200), (1, 9, 1, 1, 8, -3453290562355200), (1, 9, 1, 9, 0, -3453290562355200), (1, 9, 9, 1, 0, -3453290562355200), (9, 1, 1, 1, 8, 2032809646022400), (17, 1, 1, 1, 0, -18157968332346528), (2, 0, 0, 9, 9, 5755484270592000), (2, 0, 8, 1, 9, 5755484270592000), (2, 0, 8, 9, 1, 5755484270592000), (2, 8, 0, 1, 9, 5755484270592000), (2, 8, 0, 9, 1, 5755484270592000), (2, 8, 8, 1, 1, 4417157870776448), (10, 0, 0, 1, 9, 778170700452600), (10, 0, 0, 9, 1, 778170700452600), (10, 0, 8, 1, 1, -2685236924097000), (10, 8, 0, 1, 1, -2685236924097000), (18, 0, 0, 1, 1, 26739937352038400), (2, 0, 1, 8, 9, 5755484270592000), (2, 0, 9, 0, 9, 5755484270592000), (2, 0, 9, 8, 1, 5755484270592000), (2, 8, 1, 0, 9, 5755484270592000), (2, 8, 1, 8, 1, 4417157870776448), (2, 8, 9, 0, 1, 5755484270592000), (10, 0, 1, 0, 9, 778170700452600), (10, 0, 1, 8, 1, -2685236924097000), (10, 0, 9, 0, 1, 778170700452600), (10, 8, 1, 0, 1, -2685236924097000), (18, 0, 1, 0, 1, 26739937352038400), (2, 0, 1, 9, 8, 5755484270592000), (2, 0, 9, 1, 8, 5755484270592000), (2, 0, 9, 9, 0, 5755484270592000), (2, 8, 1, 1, 8, 4417157870776448), (2, 8, 1, 9, 0, 5755484270592000), (2, 8, 9, 1, 0, 5755484270592000), (10, 0, 1, 1, 8, -2685236924097000), (10, 0, 1, 9, 0, 778170700452600), (10, 0, 9, 1, 0, 778170700452600), (10, 8, 1, 1, 0, -2685236924097000), (18, 0, 1, 1, 0, 26739937352038400), (2, 1, 0, 8, 9, 5755484270592000), (2, 1, 8, 0, 9, 5755484270592000), (2, 1, 8, 8, 1, 4417157870776448), (2, 9, 0, 0, 9, 5755484270592000), (2, 9, 0, 8, 1, 5755484270592000), (2, 9, 8, 0, 1, 5755484270592000), (10, 1, 0, 0, 9, 778170700452600), (10, 1, 0, 8, 1, -2685236924097000), (10, 1, 8, 0, 1, -2685236924097000), (10, 9, 0, 0, 1, 778170700452600), (18, 1, 0, 0, 1, 26739937352038400), (2, 1, 0, 9, 8, 5755484270592000), (2, 1, 8, 1, 8, 4417157870776448), (2, 1, 8, 9, 0, 5755484270592000), (2, 9, 0, 1, 8, 5755484270592000), (2, 9, 0, 9, 0, 5755484270592000), (2, 9, 8, 1, 0, 5755484270592000), (10, 1, 0, 1, 8, -2685236924097000), (10, 1, 0, 9, 0, 778170700452600), (10, 1, 8, 1, 0, -2685236924097000), (10, 9, 0, 1, 0, 778170700452600), (18, 1, 0, 1, 0, 26739937352038400), (2, 1, 1, 8, 8, 4417157870776448), (2, 1, 9, 0, 8, 5755484270592000), (2, 1, 9, 8, 0, 5755484270592000), (2, 9, 1, 0, 8, 5755484270592000), (2, 9, 1, 8, 0, 5755484270592000), (2, 9, 9, 0, 0, 5755484270592000), (10, 1, 1, 0, 8, -2685236924097000), (10, 1, 1, 8, 0, -2685236924097000), (10, 1, 9, 0, 0, 778170700452600), (10, 9, 1, 0, 0, 778170700452600), (18, 1, 1, 0, 0, 26739937352038400), (3, 0, 0, 0, 17, 2234746626940800), (3, 0, 0, 8, 9, -12409419869947800), (3, 0, 0, 16, 1, 323745990220800), (3, 0, 8, 0, 9, -12409419869947800), (3, 0, 8, 8, 1, -6648394771274424), (3, 0, 16, 0, 1, 323745990220800), (3, 8, 0, 0, 9, -12409419869947800), (3, 8, 0, 8, 1, -6648394771274424), (3, 8, 8, 0, 1, -6648394771274424), (3, 16, 0, 0, 1, 323745990220800), (11, 0, 0, 0, 9, -1045429760088000), (11, 0, 0, 8, 1, -515970171914400), (11, 0, 8, 0, 1, -515970171914400), (11, 8, 0, 0, 1, -515970171914400), (19, 0, 0, 0, 1, -33750519480518400), (3, 0, 0, 1, 16, 323745990220800), (3, 0, 0, 9, 8, -12409419869947800), (3, 0, 0, 17, 0, 2234746626940800), (3, 0, 8, 1, 8, -6648394771274424), (3, 0, 8, 9, 0, -12409419869947800), (3, 0, 16, 1, 0, 323745990220800), (3, 8, 0, 1, 8, -6648394771274424), (3, 8, 0, 9, 0, -12409419869947800), (3, 8, 8, 1, 0, -6648394771274424), (3, 16, 0, 1, 0, 323745990220800), (11, 0, 0, 1, 8, -515970171914400), (11, 0, 0, 9, 0, -1045429760088000), (11, 0, 8, 1, 0, -515970171914400), (11, 8, 0, 1, 0, -515970171914400), (19, 0, 0, 1, 0, -33750519480518400), (3, 0, 1, 0, 16, 323745990220800), (3, 0, 1, 8, 8, -6648394771274424), (3, 0, 1, 16, 0, 323745990220800), (3, 0, 9, 0, 8, -12409419869947800), (3, 0, 9, 8, 0, -12409419869947800), (3, 0, 17, 0, 0, 2234746626940800), (3, 8, 1, 0, 8, -6648394771274424), (3, 8, 1, 8, 0, -6648394771274424), (3, 8, 9, 0, 0, -12409419869947800), (3, 16, 1, 0, 0, 323745990220800), (11, 0, 1, 0, 8, -515970171914400), (11, 0, 1, 8, 0, -515970171914400), (11, 0, 9, 0, 0, -1045429760088000), (11, 8, 1, 0, 0, -515970171914400), (19, 0, 1, 0, 0, -33750519480518400), (3, 1, 0, 0, 16, 323745990220800), (3, 1, 0, 8, 8, -6648394771274424), (3, 1, 0, 16, 0, 323745990220800), (3, 1, 8, 0, 8, -6648394771274424), (3, 1, 8, 8, 0, -6648394771274424), (3, 1, 16, 0, 0, 323745990220800), (3, 9, 0, 0, 8, -12409419869947800), (3, 9, 0, 8, 0, -12409419869947800), (3, 9, 8, 0, 0, -12409419869947800), (3, 17, 0, 0, 0, 2234746626940800), (11, 1, 0, 0, 8, -515970171914400), (11, 1, 0, 8, 0, -515970171914400), (11, 1, 8, 0, 0, -515970171914400), (11, 9, 0, 0, 0, -1045429760088000), (19, 1, 0, 0, 0, -33750519480518400), (4, 0, 0, 0, 16, 1635591721428000), (4, 0, 0, 8, 8, 14251568277844800), (4, 0, 0, 16, 0, 1635591721428000), (4, 0, 8, 0, 8, 14251568277844800), (4, 0, 8, 8, 0, 14251568277844800), (4, 0, 16, 0, 0, 1635591721428000), (4, 8, 0, 0, 8, 14251568277844800), (4, 8, 0, 8, 0, 14251568277844800), (4, 8, 8, 0, 0, 14251568277844800), (4, 16, 0, 0, 0, 1635591721428000), (12, 0, 0, 0, 8, 6596324550748800), (12, 0, 0, 8, 0, 6596324550748800), (12, 0, 8, 0, 0, 6596324550748800), (12, 8, 0, 0, 0, 6596324550748800), (20, 0, 0, 0, 0, 31622384396467200)]
private def n6L4Vs_triv : List (List N6L4Tag) := [n6L4V_triv_0, n6L4V_triv_1, n6L4V_triv_2, n6L4V_triv_3, n6L4V_triv_4, n6L4V_triv_5, n6L4V_triv_6, n6L4V_triv_7, n6L4V_triv_8, n6L4V_triv_9, n6L4V_triv_10, n6L4V_triv_11, n6L4V_triv_12, n6L4V_triv_13, n6L4V_triv_14, n6L4V_triv_15, n6L4V_triv_16, n6L4V_triv_17, n6L4V_triv_18, n6L4V_triv_19]
private def n6L4Vcs_triv : List (List N6L4Tag) := [n6L4Vc_triv_0, n6L4Vc_triv_1, n6L4Vc_triv_2, n6L4Vc_triv_3, n6L4Vc_triv_4, n6L4Vc_triv_5, n6L4Vc_triv_6, n6L4Vc_triv_7, n6L4Vc_triv_8, n6L4Vc_triv_9, n6L4Vc_triv_10, n6L4Vc_triv_11, n6L4Vc_triv_12, n6L4Vc_triv_13, n6L4Vc_triv_14, n6L4Vc_triv_15, n6L4Vc_triv_16, n6L4Vc_triv_17, n6L4Vc_triv_18, n6L4Vc_triv_19]
private def n6L4Us_triv : List (List N6L4Tag) := [n6L4U_triv_0, n6L4U_triv_1, n6L4U_triv_2, n6L4U_triv_3, n6L4U_triv_4, n6L4U_triv_5, n6L4U_triv_6, n6L4U_triv_7, n6L4U_triv_8, n6L4U_triv_9, n6L4U_triv_10, n6L4U_triv_11, n6L4U_triv_12, n6L4U_triv_13, n6L4U_triv_14, n6L4U_triv_15, n6L4U_triv_16, n6L4U_triv_17, n6L4U_triv_18, n6L4U_triv_19]
private def n6L4G_triv : List (List ℤ) := [
  [450654418387353600, -551231506015948800, -488208953252966400, 18129775452364800, 34101244303257600, -185182706406297600, 12949839608832000, 0, 568713789487872000, -14001481279968000, 0, 26007594547737600, 64209621393792000, -218852289389260800, -899294417280000, -3129544572134400, 15249017864640000, 8784911908755360, 0, 8029958398893312],
  [-551231506015948800, 793933083351475200, 830948041566720000, -40144502787379200, -89030147310720000, 345868632885888000, -88598485990425600, -139642437115238400, -893646848339481600, -18831225097843200, 123958742477875200, -29325990947500800, -59515304535590400, 289482872922432000, -57383976766636800, 124831058062636800, 22230557995161600, -10454297600880000, 4073803710278400, -18157968332346528],
  [-488208953252966400, 830948041566720000, 1213723717337779200, -52123104425548800, 6798665794636800, 360113456455603200, -46727337921868800, 35719974254361600, -1081365565002508800, -98688569352307200, 354339986296665600, -38471815171238400, 11573919150393600, 186180923209478400, 5045041680940800, 319186567525190400, 145442886106694400, -6771686962118400, -2455073759174400, -33750519480518400],
  [18129775452364800, -40144502787379200, -52123104425548800, 12949839608832000, 215830660147200, -4748274523238400, 24604695256780800, 35504143594214400, 51691443105254400, 13213356265334400, -33130006332595200, -620513147923200, -15431892200524800, 9712379706624000, 18345606112512000, -23984182108857600, -18048838954809600, -580044899145600, -1645708783622400, 2032809646022400],
  [34101244303257600, -89030147310720000, 6798665794636800, 215830660147200, 197808800024908800, -157880127897676800, 91296369242265600, 295148427751296000, 77159461002624000, -25575933227443200, 25629890892480000, -20638806876576000, 59164579712851200, -138698177977094400, 116251789321785600, -6555856301971200, 53957665036800000, 2441584342915200, -9624698500939200, -1045429760088000],
  [-185182706406297600, 345868632885888000, 360113456455603200, -4748274523238400, -157880127897676800, 326120127482419200, -94749659804620800, -284464810074009600, -416876920074316800, 5611597163827200, 49533136503782400, 323745990220800, -65639499517267200, 217044707610528000, -96880987573574400, 83526465476966400, -32455535519635200, -6075325892613600, 6050003192251200, -6596324550748800],
  [12949839608832000, -88598485990425600, -46727337921868800, 24604695256780800, 91296369242265600, -94749659804620800, 136081231222809600, 277989890269593600, 101872071589478400, 11173733134704000, -47212956907200000, -7877819095372800, -8822078233516800, -39146285984198400, 117276984957484800, -55711289150496000, 269788325184000, 229320076406400, -10063104529363200, 2234746626940800],
  [0, -139642437115238400, 35719974254361600, 35504143594214400, 295148427751296000, -284464810074009600, 277989890269593600, 716773622348851200, 138833072139686400, -7554073105152000, -20719743374131200, -35666016589324800, 30674932573420800, -158446683380563200, 282171609309945600, -58274278239744000, 57977511082041600, 1281494544624000, -22938752348769600, -1635591721428000],
  [568713789487872000, -893646848339481600, -1081365565002508800, 51691443105254400, 77159461002624000, -416876920074316800, 101872071589478400, 138833072139686400, 1075619073676089600, 56898357781305600, -243429165902647200, 33278389911446400, 34924098695068800, -283210294361904000, 58557555981187200, -231937023160684800, -75028133233670400, 9860763285475200, -3267811088791200, 26739937352038400],
  [-14001481279968000, -18831225097843200, -98688569352307200, 13213356265334400, -25575933227443200, 5611597163827200, 11173733134704000, -7554073105152000, 56898357781305600, 29325990947500800, -74353662420710400, 310256573961600, -32725323844819200, 42491661216480000, 2050391271398400, -57127677857712000, -42478171800220800, -1746065063579760, 0, 4417157870776448],
  [0, 123958742477875200, 354339986296665600, -33130006332595200, 25629890892480000, 49533136503782400, -47212956907200000, -20719743374131200, -243429165902647200, -74353662420710400, 215183168166758400, -1834560611251200, 67811295534998400, -61606164055766400, -22055195583792000, 180286048304208000, 106822687356604800, 3029868323126400, 1284866898688800, -14251568277844800],
  [26007594547737600, -29325990947500800, -38471815171238400, -620513147923200, -20638806876576000, 323745990220800, -7877819095372800, -35666016589324800, 33278389911446400, 310256573961600, -1834560611251200, 5867896072752000, 168617703240000, -3574695308688000, -14366228316048000, -1753624113696000, -2536010256729600, 650864334506400, 1173579214550400, 778170700452600],
  [64209621393792000, -59515304535590400, 11573919150393600, -15431892200524800, 59164579712851200, -65639499517267200, -8822078233516800, 30674932573420800, 34924098695068800, -32725323844819200, 67811295534998400, 168617703240000, 52932469401100800, -93771677125828800, 4896658102089600, 43516856852179200, 49721988331411200, 3274555796920800, -283277741443200, -2685236924097000],
  [-218852289389260800, 289482872922432000, 186180923209478400, 9712379706624000, -138698177977094400, 217044707610528000, -39146285984198400, -158446683380563200, -283210294361904000, 42491661216480000, -61606164055766400, -3574695308688000, -93771677125828800, 222797943645076800, -51448633612588800, -21117681153777600, -72188611111108800, -7382083047847200, 3723078887539200, -515970171914400],
  [-899294417280000, -57383976766636800, 5045041680940800, 18345606112512000, 116251789321785600, -96880987573574400, 117276984957484800, 282171609309945600, 58557555981187200, 2050391271398400, -22055195583792000, -14366228316048000, 4896658102089600, -51448633612588800, 115941532747824000, -33103027500076800, 13853630498198400, 92739736782000, -9759592663531200, 323745990220800],
  [-3129544572134400, 124831058062636800, 319186567525190400, -23984182108857600, -6555856301971200, 83526465476966400, -55711289150496000, -58274278239744000, -231937023160684800, -57127677857712000, 180286048304208000, -1753624113696000, 43516856852179200, -21117681153777600, -33103027500076800, 162850977789192000, 78494913212284800, 1547910515743200, 2153248070374800, -12409419869947800],
  [15249017864640000, 22230557995161600, 145442886106694400, -18048838954809600, 53957665036800000, -32455535519635200, 269788325184000, 57977511082041600, -75028133233670400, -42478171800220800, 106822687356604800, -2536010256729600, 49721988331411200, -72188611111108800, 13853630498198400, 78494913212284800, 66421885660300800, 2633808524608800, -1203930401133600, -6648394771274424],
  [8784911908755360, -10454297600880000, -6771686962118400, -580044899145600, 2441584342915200, -6075325892613600, 229320076406400, 1281494544624000, 9860763285475200, -1746065063579760, 3029868323126400, 650864334506400, 3274555796920800, -7382083047847200, 92739736782000, 1547910515743200, 2633808524608800, 323139595766400, 0, 0],
  [0, 4073803710278400, -2455073759174400, -1645708783622400, -9624698500939200, 6050003192251200, -10063104529363200, -22938752348769600, -3267811088791200, 0, 1284866898688800, 1173579214550400, -283277741443200, 3723078887539200, -9759592663531200, 2153248070374800, -1203930401133600, 0, 863322640588800, 0],
  [8029958398893312, -18157968332346528, -33750519480518400, 2032809646022400, -1045429760088000, -6596324550748800, 2234746626940800, -1635591721428000, 26739937352038400, 4417157870776448, -14251568277844800, 778170700452600, -2685236924097000, -515970171914400, 323745990220800, -12409419869947800, -6648394771274424, 0, 0, 1151096854118400]
]
private def n6L4Sqs_triv_c0 : List (ℤ × List ℤ) := [
  (105386064525, [1053184, -1301920, -1153056, 42816, 80544, -437376, 30592, 0, 1343200, -33072, 0, 61424, 151648, -516888, -2120, -7392, 36016, 20748, 0, 18965]),
  (421544258100, [0, 264176, 535392, -41744, -110336, 275296, -170880, -328704, -448728, -85072, 291792, 6648, 46744, 44600, -137696, 284736, 96700, 954, 9589, -19377]),
  (105386064525, [0, 0, 736352, 12384, 469984, -269056, 387008, 1076672, -244560, -137744, 348368, -53104, 140624, -310184, 414176, 238552, 266472, 6840, -36182, -27959]),
  (421544258100, [0, 0, 0, 75040, -90464, 187296, 88528, 66976, -2776, 72584, -126616, -8020, -129328, 191844, 58664, -49156, -111916, -7518, -6812, 4515]),
  (105386064525, [0, 0, 0, 0, 427168, -97728, -1504, 251168, -864, -17536, -39824, -73264, 99944, -160304, 129072, -46688, 19320, -2604, -12098, 4903]),
  (105386064525, [0, 0, 0, 0, 0, 306176, 11456, -266400, -62560, 64, -43808, 16040, -12832, 71368, -33264, -41056, -45840, 428, -4326, 9139]),
  (105386064525, [0, 0, 0, 0, 0, 0, 196928, 151616, 9952, -8944, -38288, 31312, -15032, -176, 87264, -92672, 13840, 3020, -10310, 4361]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 62896, 5672, 15888, -19440, -10844, -20800, 25364, 18628, 2388, -18748, -2376, -872, -441]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 21120, 1120, 608, 4, -772, -1276, 508, 1448, -872, 106, 8, 187]),
  (1686177032400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 8916, -5052, -1678, -4334, 6518, 398, -910, -4948, -529, 56, 74]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23120, 1332, 5516, -9132, -2388, 11116, 8404, 380, 313, -799]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19896, 6600, -10344, 1000, -11400, 9872, 1496, -386, 457]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25080, -23216, -1488, -5128, 12104, 1108, -316, 451]),
  (1686177032400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5936, -156, 256, -1996, -130, 50, -25]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20064, -5808, -1056, 100, -1262, 451])
]
private def n6L4Sqs_triv_c1 : List (ℤ × List ℤ) := [
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30512, 912, 136, 324, -1405]),
  (1686177032400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4370, 141, 36, 17]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3058, 20, -31]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2252, -351]),
  (517514710076078400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (184319383765708800, [4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (576267862593024000, [4, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (106188684792422400, [4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (53957665036800000, [4, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (56979294278860800, [4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (177844463961292800, [4, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (238492879462656000, [8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (35912216212454400, [8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14298781234752000, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (38525772836275200, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c2 : List (ℤ × List ℤ) := [
  (58840833722630400, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (27743232773088000, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (3345375232281600, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (645429288537600, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (2262559164102720, [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (489640473112476, [128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (1630924383402316800, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (414286952152550400, [0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (517885669023206400, [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (72734932469606400, [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1307502139171737600, [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1332970157069107200, [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (126179999688556800, [0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (166648248466156800, [0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (268043694014476800, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c3 : List (ℤ × List ℤ) := [
  (83499486644448000, [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83297145400560000, [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (60263967137976000, [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (86676244173489600, [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (191037113062790400, [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (115341253724289600, [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (7169624741764800, [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (4635722206325700, [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (2039098100723901, [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (679542833473459200, [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (164894624352460800, [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (517993584353280000, [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1977224677608499200, [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1631032298732390400, [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (468811172672236800, [0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c4 : List (ℤ × List ℤ) := [
  (134354585941632000, [0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (319510313515411200, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (153752366522361600, [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (154898966904393600, [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (214373803191206400, [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (287182927450238400, [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (48258386667288000, [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (145827334470081600, [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (5566070383952400, [0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (1883038200932700, [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (2150929576955250, [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (186801436357401600, [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (360653033105971200, [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (492525566455910400, [0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (783681126994483200, [0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c5 : List (ℤ × List ℤ) := [
  (274050980721907200, [0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (117002327231328000, [0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (181540564016313600, [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (40724547686524800, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (92213649547891200, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (136452190169937600, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (128351795706288000, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (32435301395246400, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (37028447631504000, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (59016196134000, [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (1712312776402200, [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (205749024594225, [0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (2144709269882726400, [0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (507094136015846400, [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2693242892646835200, [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c6 : List (ℤ × List ℤ) := [
  (268088658735340800, [0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (433064219585356800, [0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (77051545672550400, [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (11088300165062400, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (93920060704680000, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (325162378928016000, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (209295037969617600, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (130274037523224000, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (181311243939907200, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (6441196263768000, [0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (7661145346709400, [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (824435182779075, [0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (1341171722154700800, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1383690362203699200, [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (68310403936588800, [0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c7 : List (ℤ × List ℤ) := [
  (36637254559987200, [0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (285220217384524800, [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12720519532425600, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1011706219440000, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (76903162093699200, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (40603142940192000, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (200358299697897600, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (22594772234160000, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (10841901441285600, [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (3758488605219600, [0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (910324825366950, [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (1212644564037043200, [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (917631030448339200, [0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (160137356885049600, [0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (113095265917132800, [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c8 : List (ℤ × List ℤ) := [
  (17596943510126400, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (48231407834769600, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (212492029623048000, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (91242411577228800, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (108286289020728000, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (42397235302665600, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (8987323582692000, [0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (4661014861811700, [0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (1573238299917375, [0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (907594904751494400, [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (238492879462656000, [0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (844464436658438400, [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (67541507209814400, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (132729111282398400, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (59704156363219200, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c9 : List (ℤ × List ℤ) := [
  (33487475863464000, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (365664351246264000, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (172610570452723200, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (5068648159394400, [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (11239213009462200, [0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (1071776276219250, [0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (24226991601523200, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (674716966948147200, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (248164790920502400, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (287378523985996800, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (329715056915496000, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (317142920961921600, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (79391959393521600, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (134206202362780800, [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (17266452811776000, [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])
]
private def n6L4Sqs_triv_c10 : List (ℤ × List ℤ) := [
  (10991344985699400, [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (551117873706575, [0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (368746682861491200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (101467389101702400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1915497108806400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (15823085272041600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (264648857589244800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (117796327483464000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (53593450797801600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (6224152242641760, [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (3207951804141000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (337011928768543, [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (158743450538265600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (123556308226142400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (214879656300926400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c11 : List (ℤ × List ℤ) := [
  (147392106756148800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (258018809497848000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (56743229494324800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (14101875036832800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (5330427143674500, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (2511455303695275, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (2549499672988800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]),
  (35281568225937600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0]),
  (178336827654753600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]),
  (225428379815620800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0]),
  (139069136924222400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0]),
  (10117062194400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0]),
  (3515257568295900, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -1, 0]),
  (3115844383746150, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1]),
  (31376382218899200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c12 : List (ℤ × List ℤ) := [
  (56156439887049600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
  (147290936134204800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0]),
  (60129072975384000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]),
  (32052539208891600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0]),
  (3374040241832400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0]),
  (1198028781520200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 1]),
  (66840057564336000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]),
  (339501628411545600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0]),
  (23592989037340800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0]),
  (48701851226809200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0]),
  (5923539914821200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0]),
  (1121307726546000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, -1]),
  (149368306238121600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]),
  (173541340174608000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]),
  (13228058819178000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0])
]
private def n6L4Sqs_triv_c13 : List (ℤ × List ℤ) := [
  (18798344645711400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -1, 0]),
  (6240541196912400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, -1]),
  (64229855518180800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]),
  (16944392998587600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0]),
  (13960281195497700, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0]),
  (941202942272775, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 1]),
  (25685534734549200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0]),
  (56486930585400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1, 0]),
  (2873488994845707, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, -1]),
  (1187490175067700, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0]),
  (557070737079150, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1]),
  (716414466640950, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1]),
  (1159393717623411572736, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (55374898361332709376, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (50409516899310105600, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_triv_c14 : List (ℤ × List ℤ) := [
  (63640243313046758400, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (52943692595428454400, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (64170785755096473600, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (52730667733863168000, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (42528136598044876800, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8604557680827808000, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14987395115738565632, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10011070978590124800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3045458295882676800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3155383548978897600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (2455667293489804800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (1819996538163350400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (2075886268128288000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (3419560255882522752, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (983681600819255520, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])
]
private def n6L4Sqs_triv_c15 : List (ℤ × List ℤ) := [
  (211536388789935300, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (48676800479774523, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
]
private def n6L4Sqs_triv : List (ℤ × List ℤ) := n6L4Sqs_triv_c0 ++ n6L4Sqs_triv_c1 ++ n6L4Sqs_triv_c2 ++ n6L4Sqs_triv_c3 ++ n6L4Sqs_triv_c4 ++ n6L4Sqs_triv_c5 ++ n6L4Sqs_triv_c6 ++ n6L4Sqs_triv_c7 ++ n6L4Sqs_triv_c8 ++ n6L4Sqs_triv_c9 ++ n6L4Sqs_triv_c10 ++ n6L4Sqs_triv_c11 ++ n6L4Sqs_triv_c12 ++ n6L4Sqs_triv_c13 ++ n6L4Sqs_triv_c14 ++ n6L4Sqs_triv_c15

private def n6L4V_V2_0 : List N6L4Tag := [(18, 0, 8, 0, 8, 1), (18, 0, 8, 8, 0, -1), (18, 8, 0, 0, 8, -1), (18, 8, 0, 8, 0, 1)]
private def n6L4Vc_V2_0 : List N6L4Tag := [(18, 0, 8, 0, 8, 4)]
private def n6L4U_V2_0 : List N6L4Tag := [(0, 1, 9, 1, 9, 710185212769984), (0, 1, 9, 9, 1, -710185212769984), (0, 9, 1, 1, 9, -710185212769984), (0, 9, 1, 9, 1, 710185212769984), (1, 0, 9, 1, 9, -1065277819154976), (1, 0, 9, 9, 1, 1065277819154976), (1, 8, 1, 1, 9, 1065277819154976), (1, 8, 1, 9, 1, -1065277819154976), (1, 1, 8, 1, 9, -1065277819154976), (1, 1, 8, 9, 1, 1065277819154976), (1, 9, 0, 1, 9, 1065277819154976), (1, 9, 0, 9, 1, -1065277819154976), (1, 1, 9, 0, 9, -1065277819154976), (1, 1, 9, 8, 1, 1065277819154976), (1, 9, 1, 0, 9, 1065277819154976), (1, 9, 1, 8, 1, -1065277819154976), (1, 1, 9, 1, 8, -1065277819154976), (1, 1, 9, 9, 0, 1065277819154976), (1, 9, 1, 1, 8, 1065277819154976), (1, 9, 1, 9, 0, -1065277819154976), (2, 0, 8, 1, 9, 1775463031924960), (2, 0, 8, 9, 1, -1775463031924960), (2, 8, 0, 1, 9, -1775463031924960), (2, 8, 0, 9, 1, 1775463031924960), (2, 0, 9, 0, 9, 1775463031924960), (2, 0, 9, 8, 1, -1775463031924960), (2, 8, 1, 0, 9, -1775463031924960), (2, 8, 1, 8, 1, 863322640588800), (10, 0, 1, 0, 9, -3453290562355200), (10, 0, 1, 8, 1, -1726645281177600), (10, 0, 9, 0, 1, -3453290562355200), (10, 8, 1, 0, 1, -1726645281177600), (18, 0, 1, 0, 1, 18993098092953600), (2, 0, 9, 1, 8, 1775463031924960), (2, 0, 9, 9, 0, -1775463031924960), (2, 8, 1, 1, 8, -863322640588800), (2, 8, 1, 9, 0, 1775463031924960), (10, 0, 1, 1, 8, 1726645281177600), (10, 0, 1, 9, 0, 3453290562355200), (10, 0, 9, 1, 0, 3453290562355200), (10, 8, 1, 1, 0, 1726645281177600), (18, 0, 1, 1, 0, -18993098092953600), (2, 1, 8, 0, 9, 1775463031924960), (2, 1, 8, 8, 1, -863322640588800), (2, 9, 0, 0, 9, -1775463031924960), (2, 9, 0, 8, 1, 1775463031924960), (10, 1, 0, 0, 9, 3453290562355200), (10, 1, 0, 8, 1, 1726645281177600), (10, 1, 8, 0, 1, 1726645281177600), (10, 9, 0, 0, 1, 3453290562355200), (18, 1, 0, 0, 1, -18993098092953600), (2, 1, 8, 1, 8, 863322640588800), (2, 1, 8, 9, 0, -1775463031924960), (2, 9, 0, 1, 8, -1775463031924960), (2, 9, 0, 9, 0, 1775463031924960), (10, 1, 0, 1, 8, -1726645281177600), (10, 1, 0, 9, 0, -3453290562355200), (10, 1, 8, 1, 0, -1726645281177600), (10, 9, 0, 1, 0, -3453290562355200), (18, 1, 0, 1, 0, 18993098092953600), (2, 1, 9, 0, 8, 1775463031924960), (2, 1, 9, 8, 0, -1775463031924960), (2, 9, 1, 0, 8, -1775463031924960), (2, 9, 1, 8, 0, 1775463031924960), (3, 0, 8, 0, 9, 8385712325411400), (3, 0, 8, 8, 1, 1962710065713600), (3, 0, 16, 0, 1, -1878401214093600), (3, 8, 0, 0, 9, -8385712325411400), (3, 8, 0, 8, 1, -1962710065713600), (3, 16, 0, 0, 1, 1878401214093600), (11, 0, 8, 0, 1, -5179935843532800), (11, 8, 0, 0, 1, 5179935843532800), (3, 0, 8, 1, 8, -1962710065713600), (3, 0, 8, 9, 0, -8385712325411400), (3, 0, 16, 1, 0, 1878401214093600), (3, 8, 0, 1, 8, 1962710065713600), (3, 8, 0, 9, 0, 8385712325411400), (3, 16, 0, 1, 0, -1878401214093600), (11, 0, 8, 1, 0, 5179935843532800), (11, 8, 0, 1, 0, -5179935843532800), (3, 0, 1, 0, 16, -1878401214093600), (3, 0, 1, 16, 0, 1878401214093600), (3, 0, 9, 0, 8, 8385712325411400), (3, 0, 9, 8, 0, -8385712325411400), (3, 8, 1, 0, 8, 1962710065713600), (3, 8, 1, 8, 0, -1962710065713600), (11, 0, 1, 0, 8, -5179935843532800), (11, 0, 1, 8, 0, 5179935843532800), (3, 1, 0, 0, 16, 1878401214093600), (3, 1, 0, 16, 0, -1878401214093600), (3, 1, 8, 0, 8, -1962710065713600), (3, 1, 8, 8, 0, 1962710065713600), (3, 9, 0, 0, 8, -8385712325411400), (3, 9, 0, 8, 0, 8385712325411400), (11, 1, 0, 0, 8, 5179935843532800), (11, 1, 0, 8, 0, -5179935843532800), (4, 0, 8, 0, 8, -5099839256853600), (4, 0, 8, 8, 0, 5099839256853600), (4, 8, 0, 0, 8, 5099839256853600), (4, 8, 0, 8, 0, -5099839256853600)]
private def n6L4V_V2_1 : List N6L4Tag := [(16, 1, 8, 1, 8, 1), (16, 1, 8, 8, 1, -1), (16, 8, 1, 1, 8, -1), (16, 8, 1, 8, 1, 1)]
private def n6L4Vc_V2_1 : List N6L4Tag := [(16, 1, 8, 1, 8, 4)]
private def n6L4U_V2_1 : List N6L4Tag := [(0, 1, 9, 1, 9, 8834315741552896), (0, 1, 9, 9, 1, -8834315741552896), (0, 9, 1, 1, 9, -8834315741552896), (0, 9, 1, 9, 1, 8834315741552896), (1, 0, 9, 1, 9, -13251473612329344), (1, 0, 9, 9, 1, 13251473612329344), (1, 8, 1, 1, 9, 13251473612329344), (1, 8, 1, 9, 1, -13251473612329344), (1, 1, 8, 1, 9, -13251473612329344), (1, 1, 8, 9, 1, 13251473612329344), (1, 9, 0, 1, 9, 13251473612329344), (1, 9, 0, 9, 1, -13251473612329344), (1, 1, 9, 0, 9, -13251473612329344), (1, 1, 9, 8, 1, 13251473612329344), (1, 9, 1, 0, 9, 13251473612329344), (1, 9, 1, 8, 1, -13251473612329344), (1, 1, 9, 1, 8, -13251473612329344), (1, 1, 9, 9, 0, 13251473612329344), (1, 9, 1, 1, 8, 13251473612329344), (1, 9, 1, 9, 0, -13251473612329344), (2, 0, 8, 1, 9, 22085789353882240), (2, 0, 8, 9, 1, -22085789353882240), (2, 8, 0, 1, 9, -22085789353882240), (2, 8, 0, 9, 1, 22085789353882240), (2, 0, 9, 0, 9, 22085789353882240), (2, 0, 9, 8, 1, -22085789353882240), (2, 8, 1, 0, 9, -22085789353882240), (2, 8, 1, 8, 1, 22302145351275888), (10, 0, 1, 0, 9, -8720593866800550), (10, 0, 1, 8, 1, 4792532691376388), (10, 0, 9, 0, 1, -8720593866800550), (10, 8, 1, 0, 1, 4792532691376388), (18, 0, 1, 0, 1, 863322640588800), (2, 0, 9, 1, 8, 22085789353882240), (2, 0, 9, 9, 0, -22085789353882240), (2, 8, 1, 1, 8, -22302145351275888), (2, 8, 1, 9, 0, 22085789353882240), (10, 0, 1, 1, 8, -4792532691376388), (10, 0, 1, 9, 0, 8720593866800550), (10, 0, 9, 1, 0, 8720593866800550), (10, 8, 1, 1, 0, -4792532691376388), (18, 0, 1, 1, 0, -863322640588800), (2, 1, 8, 0, 9, 22085789353882240), (2, 1, 8, 8, 1, -22302145351275888), (2, 9, 0, 0, 9, -22085789353882240), (2, 9, 0, 8, 1, 22085789353882240), (10, 1, 0, 0, 9, 8720593866800550), (10, 1, 0, 8, 1, -4792532691376388), (10, 1, 8, 0, 1, -4792532691376388), (10, 9, 0, 0, 1, 8720593866800550), (18, 1, 0, 0, 1, -863322640588800), (2, 1, 8, 1, 8, 22302145351275888), (2, 1, 8, 9, 0, -22085789353882240), (2, 9, 0, 1, 8, -22085789353882240), (2, 9, 0, 9, 0, 22085789353882240), (10, 1, 0, 1, 8, 4792532691376388), (10, 1, 0, 9, 0, -8720593866800550), (10, 1, 8, 1, 0, 4792532691376388), (10, 9, 0, 1, 0, -8720593866800550), (18, 1, 0, 1, 0, 863322640588800), (2, 1, 9, 0, 8, 22085789353882240), (2, 1, 9, 8, 0, -22085789353882240), (2, 9, 1, 0, 8, -22085789353882240), (2, 9, 1, 8, 0, 22085789353882240), (3, 0, 8, 0, 9, -49209390513561600), (3, 0, 8, 8, 1, 38417857506201600), (3, 0, 16, 0, 1, 1097459156062220), (3, 8, 0, 0, 9, 49209390513561600), (3, 8, 0, 8, 1, -38417857506201600), (3, 16, 0, 0, 1, -1097459156062220), (11, 0, 8, 0, 1, 8210500817161560), (11, 8, 0, 0, 1, -8210500817161560), (3, 0, 8, 1, 8, -38417857506201600), (3, 0, 8, 9, 0, 49209390513561600), (3, 0, 16, 1, 0, -1097459156062220), (3, 8, 0, 1, 8, 38417857506201600), (3, 8, 0, 9, 0, -49209390513561600), (3, 16, 0, 1, 0, 1097459156062220), (11, 0, 8, 1, 0, -8210500817161560), (11, 8, 0, 1, 0, 8210500817161560), (3, 0, 1, 0, 16, 1097459156062220), (3, 0, 1, 16, 0, -1097459156062220), (3, 0, 9, 0, 8, -49209390513561600), (3, 0, 9, 8, 0, 49209390513561600), (3, 8, 1, 0, 8, 38417857506201600), (3, 8, 1, 8, 0, -38417857506201600), (11, 0, 1, 0, 8, 8210500817161560), (11, 0, 1, 8, 0, -8210500817161560), (3, 1, 0, 0, 16, -1097459156062220), (3, 1, 0, 16, 0, 1097459156062220), (3, 1, 8, 0, 8, -38417857506201600), (3, 1, 8, 8, 0, 38417857506201600), (3, 9, 0, 0, 8, 49209390513561600), (3, 9, 0, 8, 0, -49209390513561600), (11, 1, 0, 0, 8, -8210500817161560), (11, 1, 0, 8, 0, 8210500817161560), (4, 0, 8, 0, 8, 77699037652992000), (4, 0, 8, 8, 0, -77699037652992000), (4, 8, 0, 0, 8, -77699037652992000), (4, 8, 0, 8, 0, 77699037652992000)]
private def n6L4V_V2_2 : List N6L4Tag := [(32, 0, 1, 0, 1, 1), (32, 0, 1, 1, 0, -1), (32, 1, 0, 0, 1, -1), (32, 1, 0, 1, 0, 1)]
private def n6L4Vc_V2_2 : List N6L4Tag := [(32, 0, 1, 0, 1, 4)]
private def n6L4U_V2_2 : List N6L4Tag := [(0, 1, 9, 1, 9, 38957434156569600), (0, 1, 9, 9, 1, -38957434156569600), (0, 9, 1, 1, 9, -38957434156569600), (0, 9, 1, 9, 1, 38957434156569600), (1, 0, 9, 1, 9, -58436151234854400), (1, 0, 9, 9, 1, 58436151234854400), (1, 8, 1, 1, 9, 58436151234854400), (1, 8, 1, 9, 1, -58436151234854400), (1, 1, 8, 1, 9, -58436151234854400), (1, 1, 8, 9, 1, 58436151234854400), (1, 9, 0, 1, 9, 58436151234854400), (1, 9, 0, 9, 1, -58436151234854400), (1, 1, 9, 0, 9, -58436151234854400), (1, 1, 9, 8, 1, 58436151234854400), (1, 9, 1, 0, 9, 58436151234854400), (1, 9, 1, 8, 1, -58436151234854400), (1, 1, 9, 1, 8, -58436151234854400), (1, 1, 9, 9, 0, 58436151234854400), (1, 9, 1, 1, 8, 58436151234854400), (1, 9, 1, 9, 0, -58436151234854400), (2, 0, 8, 1, 9, 97393585391424000), (2, 0, 8, 9, 1, -97393585391424000), (2, 8, 0, 1, 9, -97393585391424000), (2, 8, 0, 9, 1, 97393585391424000), (2, 0, 9, 0, 9, 97393585391424000), (2, 0, 9, 8, 1, -97393585391424000), (2, 8, 1, 0, 9, -97393585391424000), (2, 8, 1, 8, 1, 77699037652992000), (10, 0, 1, 0, 9, -16403130171187200), (10, 0, 1, 8, 1, 18993098092953600), (10, 0, 9, 0, 1, -16403130171187200), (10, 8, 1, 0, 1, 18993098092953600), (18, 0, 1, 0, 1, -5099839256853600), (2, 0, 9, 1, 8, 97393585391424000), (2, 0, 9, 9, 0, -97393585391424000), (2, 8, 1, 1, 8, -77699037652992000), (2, 8, 1, 9, 0, 97393585391424000), (10, 0, 1, 1, 8, -18993098092953600), (10, 0, 1, 9, 0, 16403130171187200), (10, 0, 9, 1, 0, 16403130171187200), (10, 8, 1, 1, 0, -18993098092953600), (18, 0, 1, 1, 0, 5099839256853600), (2, 1, 8, 0, 9, 97393585391424000), (2, 1, 8, 8, 1, -77699037652992000), (2, 9, 0, 0, 9, -97393585391424000), (2, 9, 0, 8, 1, 97393585391424000), (10, 1, 0, 0, 9, 16403130171187200), (10, 1, 0, 8, 1, -18993098092953600), (10, 1, 8, 0, 1, -18993098092953600), (10, 9, 0, 0, 1, 16403130171187200), (18, 1, 0, 0, 1, 5099839256853600), (2, 1, 8, 1, 8, 77699037652992000), (2, 1, 8, 9, 0, -97393585391424000), (2, 9, 0, 1, 8, -97393585391424000), (2, 9, 0, 9, 0, 97393585391424000), (10, 1, 0, 1, 8, 18993098092953600), (10, 1, 0, 9, 0, -16403130171187200), (10, 1, 8, 1, 0, 18993098092953600), (10, 9, 0, 1, 0, -16403130171187200), (18, 1, 0, 1, 0, -5099839256853600), (2, 1, 9, 0, 8, 97393585391424000), (2, 1, 9, 8, 0, -97393585391424000), (2, 9, 1, 0, 8, -97393585391424000), (2, 9, 1, 8, 0, 97393585391424000), (3, 0, 8, 0, 9, -209355740342784000), (3, 0, 8, 8, 1, 173096189438054400), (3, 0, 16, 0, 1, 6474919804416000), (3, 8, 0, 0, 9, 209355740342784000), (3, 8, 0, 8, 1, -173096189438054400), (3, 16, 0, 0, 1, -6474919804416000), (11, 0, 8, 0, 1, 6474919804416000), (11, 8, 0, 0, 1, -6474919804416000), (3, 0, 8, 1, 8, -173096189438054400), (3, 0, 8, 9, 0, 209355740342784000), (3, 0, 16, 1, 0, -6474919804416000), (3, 8, 0, 1, 8, 173096189438054400), (3, 8, 0, 9, 0, -209355740342784000), (3, 16, 0, 1, 0, 6474919804416000), (11, 0, 8, 1, 0, -6474919804416000), (11, 8, 0, 1, 0, 6474919804416000), (3, 0, 1, 0, 16, 6474919804416000), (3, 0, 1, 16, 0, -6474919804416000), (3, 0, 9, 0, 8, -209355740342784000), (3, 0, 9, 8, 0, 209355740342784000), (3, 8, 1, 0, 8, 173096189438054400), (3, 8, 1, 8, 0, -173096189438054400), (11, 0, 1, 0, 8, 6474919804416000), (11, 0, 1, 8, 0, -6474919804416000), (3, 1, 0, 0, 16, -6474919804416000), (3, 1, 0, 16, 0, 6474919804416000), (3, 1, 8, 0, 8, -173096189438054400), (3, 1, 8, 8, 0, 173096189438054400), (3, 9, 0, 0, 8, 209355740342784000), (3, 9, 0, 8, 0, -209355740342784000), (11, 1, 0, 0, 8, -6474919804416000), (11, 1, 0, 8, 0, 6474919804416000), (4, 0, 8, 0, 8, 362595509047296000), (4, 0, 8, 8, 0, -362595509047296000), (4, 8, 0, 0, 8, -362595509047296000), (4, 8, 0, 8, 0, 362595509047296000)]
private def n6L4V_V2_3 : List N6L4Tag := [(17, 0, 8, 0, 9, 1), (17, 0, 9, 0, 8, 1), (17, 0, 8, 9, 0, -1), (17, 0, 9, 8, 0, -1), (17, 8, 0, 0, 9, -1), (17, 9, 0, 0, 8, -1), (17, 8, 0, 9, 0, 1), (17, 9, 0, 8, 0, 1)]
private def n6L4Vc_V2_3 : List N6L4Tag := [(17, 0, 8, 0, 9, 8)]
private def n6L4U_V2_3 : List N6L4Tag := [(0, 1, 9, 1, 9, -3422096287255800), (0, 1, 9, 9, 1, 3422096287255800), (0, 9, 1, 1, 9, 3422096287255800), (0, 9, 1, 9, 1, -3422096287255800), (1, 0, 9, 1, 9, 5133144430883700), (1, 0, 9, 9, 1, -5133144430883700), (1, 8, 1, 1, 9, -5133144430883700), (1, 8, 1, 9, 1, 5133144430883700), (1, 1, 8, 1, 9, 5133144430883700), (1, 1, 8, 9, 1, -5133144430883700), (1, 9, 0, 1, 9, -5133144430883700), (1, 9, 0, 9, 1, 5133144430883700), (1, 1, 9, 0, 9, 5133144430883700), (1, 1, 9, 8, 1, -5133144430883700), (1, 9, 1, 0, 9, -5133144430883700), (1, 9, 1, 8, 1, 5133144430883700), (1, 1, 9, 1, 8, 5133144430883700), (1, 1, 9, 9, 0, -5133144430883700), (1, 9, 1, 1, 8, -5133144430883700), (1, 9, 1, 9, 0, 5133144430883700), (2, 0, 8, 1, 9, -8555240718139500), (2, 0, 8, 9, 1, 8555240718139500), (2, 8, 0, 1, 9, 8555240718139500), (2, 8, 0, 9, 1, -8555240718139500), (2, 0, 9, 0, 9, -8555240718139500), (2, 0, 9, 8, 1, 8555240718139500), (2, 8, 1, 0, 9, 8555240718139500), (2, 8, 1, 8, 1, -8720593866800550), (10, 0, 1, 0, 9, 23741372616192000), (10, 0, 1, 8, 1, -5179935843532800), (10, 0, 9, 0, 1, 23741372616192000), (10, 8, 1, 0, 1, -5179935843532800), (18, 0, 1, 0, 1, -3453290562355200), (2, 0, 9, 1, 8, -8555240718139500), (2, 0, 9, 9, 0, 8555240718139500), (2, 8, 1, 1, 8, 8720593866800550), (2, 8, 1, 9, 0, -8555240718139500), (10, 0, 1, 1, 8, 5179935843532800), (10, 0, 1, 9, 0, -23741372616192000), (10, 0, 9, 1, 0, -23741372616192000), (10, 8, 1, 1, 0, 5179935843532800), (18, 0, 1, 1, 0, 3453290562355200), (2, 1, 8, 0, 9, -8555240718139500), (2, 1, 8, 8, 1, 8720593866800550), (2, 9, 0, 0, 9, 8555240718139500), (2, 9, 0, 8, 1, -8555240718139500), (10, 1, 0, 0, 9, -23741372616192000), (10, 1, 0, 8, 1, 5179935843532800), (10, 1, 8, 0, 1, 5179935843532800), (10, 9, 0, 0, 1, -23741372616192000), (18, 1, 0, 0, 1, 3453290562355200), (2, 1, 8, 1, 8, -8720593866800550), (2, 1, 8, 9, 0, 8555240718139500), (2, 9, 0, 1, 8, 8555240718139500), (2, 9, 0, 9, 0, -8555240718139500), (10, 1, 0, 1, 8, -5179935843532800), (10, 1, 0, 9, 0, 23741372616192000), (10, 1, 8, 1, 0, -5179935843532800), (10, 9, 0, 1, 0, 23741372616192000), (18, 1, 0, 1, 0, -3453290562355200), (2, 1, 9, 0, 8, -8555240718139500), (2, 1, 9, 8, 0, 8555240718139500), (2, 9, 1, 0, 8, 8555240718139500), (2, 9, 1, 8, 0, -8555240718139500), (3, 0, 8, 0, 9, 27702235765117200), (3, 0, 8, 8, 1, -8863467371757600), (3, 0, 16, 0, 1, 508382375268600), (3, 8, 0, 0, 9, -27702235765117200), (3, 8, 0, 8, 1, 8863467371757600), (3, 16, 0, 0, 1, -508382375268600), (11, 0, 8, 0, 1, -31373400984132720), (11, 8, 0, 0, 1, 31373400984132720), (3, 0, 8, 1, 8, 8863467371757600), (3, 0, 8, 9, 0, -27702235765117200), (3, 0, 16, 1, 0, -508382375268600), (3, 8, 0, 1, 8, -8863467371757600), (3, 8, 0, 9, 0, 27702235765117200), (3, 16, 0, 1, 0, 508382375268600), (11, 0, 8, 1, 0, 31373400984132720), (11, 8, 0, 1, 0, -31373400984132720), (3, 0, 1, 0, 16, 508382375268600), (3, 0, 1, 16, 0, -508382375268600), (3, 0, 9, 0, 8, 27702235765117200), (3, 0, 9, 8, 0, -27702235765117200), (3, 8, 1, 0, 8, -8863467371757600), (3, 8, 1, 8, 0, 8863467371757600), (11, 0, 1, 0, 8, -31373400984132720), (11, 0, 1, 8, 0, 31373400984132720), (3, 1, 0, 0, 16, -508382375268600), (3, 1, 0, 16, 0, 508382375268600), (3, 1, 8, 0, 8, 8863467371757600), (3, 1, 8, 8, 0, -8863467371757600), (3, 9, 0, 0, 8, -27702235765117200), (3, 9, 0, 8, 0, 27702235765117200), (11, 1, 0, 0, 8, 31373400984132720), (11, 1, 0, 8, 0, -31373400984132720), (4, 0, 8, 0, 8, -16403130171187200), (4, 0, 8, 8, 0, 16403130171187200), (4, 8, 0, 0, 8, 16403130171187200), (4, 8, 0, 8, 0, -16403130171187200)]
private def n6L4V_V2_4 : List N6L4Tag := [(17, 0, 8, 1, 8, 1), (17, 1, 8, 0, 8, 1), (17, 0, 8, 8, 1, -1), (17, 1, 8, 8, 0, -1), (17, 8, 0, 1, 8, -1), (17, 8, 1, 0, 8, -1), (17, 8, 0, 8, 1, 1), (17, 8, 1, 8, 0, 1)]
private def n6L4Vc_V2_4 : List N6L4Tag := [(17, 0, 8, 1, 8, 8)]
private def n6L4U_V2_4 : List N6L4Tag := [(0, 1, 9, 1, 9, 2530325294795648), (0, 1, 9, 9, 1, -2530325294795648), (0, 9, 1, 1, 9, -2530325294795648), (0, 9, 1, 9, 1, 2530325294795648), (1, 0, 9, 1, 9, -3795487942193472), (1, 0, 9, 9, 1, 3795487942193472), (1, 8, 1, 1, 9, 3795487942193472), (1, 8, 1, 9, 1, -3795487942193472), (1, 1, 8, 1, 9, -3795487942193472), (1, 1, 8, 9, 1, 3795487942193472), (1, 9, 0, 1, 9, 3795487942193472), (1, 9, 0, 9, 1, -3795487942193472), (1, 1, 9, 0, 9, -3795487942193472), (1, 1, 9, 8, 1, 3795487942193472), (1, 9, 1, 0, 9, 3795487942193472), (1, 9, 1, 8, 1, -3795487942193472), (1, 1, 9, 1, 8, -3795487942193472), (1, 1, 9, 9, 0, 3795487942193472), (1, 9, 1, 1, 8, 3795487942193472), (1, 9, 1, 9, 0, -3795487942193472), (2, 0, 8, 1, 9, 6325813236989120), (2, 0, 8, 9, 1, -6325813236989120), (2, 8, 0, 1, 9, -6325813236989120), (2, 8, 0, 9, 1, 6325813236989120), (2, 0, 9, 0, 9, 6325813236989120), (2, 0, 9, 8, 1, -6325813236989120), (2, 8, 1, 0, 9, -6325813236989120), (2, 8, 1, 8, 1, 4792532691376388), (10, 0, 1, 0, 9, -5179935843532800), (10, 0, 1, 8, 1, 6474919804416000), (10, 0, 9, 0, 1, -5179935843532800), (10, 8, 1, 0, 1, 6474919804416000), (18, 0, 1, 0, 1, -1726645281177600), (2, 0, 9, 1, 8, 6325813236989120), (2, 0, 9, 9, 0, -6325813236989120), (2, 8, 1, 1, 8, -4792532691376388), (2, 8, 1, 9, 0, 6325813236989120), (10, 0, 1, 1, 8, -6474919804416000), (10, 0, 1, 9, 0, 5179935843532800), (10, 0, 9, 1, 0, 5179935843532800), (10, 8, 1, 1, 0, -6474919804416000), (18, 0, 1, 1, 0, 1726645281177600), (2, 1, 8, 0, 9, 6325813236989120), (2, 1, 8, 8, 1, -4792532691376388), (2, 9, 0, 0, 9, -6325813236989120), (2, 9, 0, 8, 1, 6325813236989120), (10, 1, 0, 0, 9, 5179935843532800), (10, 1, 0, 8, 1, -6474919804416000), (10, 1, 8, 0, 1, -6474919804416000), (10, 9, 0, 0, 1, 5179935843532800), (18, 1, 0, 0, 1, 1726645281177600), (2, 1, 8, 1, 8, 4792532691376388), (2, 1, 8, 9, 0, -6325813236989120), (2, 9, 0, 1, 8, -6325813236989120), (2, 9, 0, 9, 0, 6325813236989120), (10, 1, 0, 1, 8, 6474919804416000), (10, 1, 0, 9, 0, -5179935843532800), (10, 1, 8, 1, 0, 6474919804416000), (10, 9, 0, 1, 0, -5179935843532800), (18, 1, 0, 1, 0, -1726645281177600), (2, 1, 9, 0, 8, 6325813236989120), (2, 1, 9, 8, 0, -6325813236989120), (2, 9, 1, 0, 8, -6325813236989120), (2, 9, 1, 8, 0, 6325813236989120), (3, 0, 8, 0, 9, -15539807530598400), (3, 0, 8, 8, 1, 8136647269846200), (3, 0, 16, 0, 1, -241209803923620), (3, 8, 0, 0, 9, 15539807530598400), (3, 8, 0, 8, 1, -8136647269846200), (3, 16, 0, 0, 1, 241209803923620), (11, 0, 8, 0, 1, 9064887726182400), (11, 8, 0, 0, 1, -9064887726182400), (3, 0, 8, 1, 8, -8136647269846200), (3, 0, 8, 9, 0, 15539807530598400), (3, 0, 16, 1, 0, 241209803923620), (3, 8, 0, 1, 8, 8136647269846200), (3, 8, 0, 9, 0, -15539807530598400), (3, 16, 0, 1, 0, -241209803923620), (11, 0, 8, 1, 0, -9064887726182400), (11, 8, 0, 1, 0, 9064887726182400), (3, 0, 1, 0, 16, -241209803923620), (3, 0, 1, 16, 0, 241209803923620), (3, 0, 9, 0, 8, -15539807530598400), (3, 0, 9, 8, 0, 15539807530598400), (3, 8, 1, 0, 8, 8136647269846200), (3, 8, 1, 8, 0, -8136647269846200), (11, 0, 1, 0, 8, 9064887726182400), (11, 0, 1, 8, 0, -9064887726182400), (3, 1, 0, 0, 16, 241209803923620), (3, 1, 0, 16, 0, -241209803923620), (3, 1, 8, 0, 8, -8136647269846200), (3, 1, 8, 8, 0, 8136647269846200), (3, 9, 0, 0, 8, 15539807530598400), (3, 9, 0, 8, 0, -15539807530598400), (11, 1, 0, 0, 8, -9064887726182400), (11, 1, 0, 8, 0, 9064887726182400), (4, 0, 8, 0, 8, 18993098092953600), (4, 0, 8, 8, 0, -18993098092953600), (4, 8, 0, 0, 8, -18993098092953600), (4, 8, 0, 8, 0, 18993098092953600)]
private def n6L4V_V2_5 : List N6L4Tag := [(25, 0, 1, 0, 8, 1), (25, 1, 0, 0, 8, -1), (25, 0, 1, 8, 0, -1), (25, 1, 0, 8, 0, 1), (25, 0, 8, 0, 1, 1), (25, 0, 8, 1, 0, -1), (25, 8, 0, 0, 1, -1), (25, 8, 0, 1, 0, 1)]
private def n6L4Vc_V2_5 : List N6L4Tag := [(25, 0, 1, 0, 8, 8)]
private def n6L4U_V2_5 : List N6L4Tag := [(0, 1, 9, 1, 9, 2266221931545600), (0, 1, 9, 9, 1, -2266221931545600), (0, 9, 1, 1, 9, -2266221931545600), (0, 9, 1, 9, 1, 2266221931545600), (1, 0, 9, 1, 9, -3399332897318400), (1, 0, 9, 9, 1, 3399332897318400), (1, 8, 1, 1, 9, 3399332897318400), (1, 8, 1, 9, 1, -3399332897318400), (1, 1, 8, 1, 9, -3399332897318400), (1, 1, 8, 9, 1, 3399332897318400), (1, 9, 0, 1, 9, 3399332897318400), (1, 9, 0, 9, 1, -3399332897318400), (1, 1, 9, 0, 9, -3399332897318400), (1, 1, 9, 8, 1, 3399332897318400), (1, 9, 1, 0, 9, 3399332897318400), (1, 9, 1, 8, 1, -3399332897318400), (1, 1, 9, 1, 8, -3399332897318400), (1, 1, 9, 9, 0, 3399332897318400), (1, 9, 1, 1, 8, 3399332897318400), (1, 9, 1, 9, 0, -3399332897318400), (2, 0, 8, 1, 9, 5665554828864000), (2, 0, 8, 9, 1, -5665554828864000), (2, 8, 0, 1, 9, -5665554828864000), (2, 8, 0, 9, 1, 5665554828864000), (2, 0, 9, 0, 9, 5665554828864000), (2, 0, 9, 8, 1, -5665554828864000), (2, 8, 1, 0, 9, -5665554828864000), (2, 8, 1, 8, 1, 8210500817161560), (10, 0, 1, 0, 9, -31373400984132720), (10, 0, 1, 8, 1, 9064887726182400), (10, 0, 9, 0, 1, -31373400984132720), (10, 8, 1, 0, 1, 9064887726182400), (18, 0, 1, 0, 1, -5179935843532800), (2, 0, 9, 1, 8, 5665554828864000), (2, 0, 9, 9, 0, -5665554828864000), (2, 8, 1, 1, 8, -8210500817161560), (2, 8, 1, 9, 0, 5665554828864000), (10, 0, 1, 1, 8, -9064887726182400), (10, 0, 1, 9, 0, 31373400984132720), (10, 0, 9, 1, 0, 31373400984132720), (10, 8, 1, 1, 0, -9064887726182400), (18, 0, 1, 1, 0, 5179935843532800), (2, 1, 8, 0, 9, 5665554828864000), (2, 1, 8, 8, 1, -8210500817161560), (2, 9, 0, 0, 9, -5665554828864000), (2, 9, 0, 8, 1, 5665554828864000), (10, 1, 0, 0, 9, 31373400984132720), (10, 1, 0, 8, 1, -9064887726182400), (10, 1, 8, 0, 1, -9064887726182400), (10, 9, 0, 0, 1, 31373400984132720), (18, 1, 0, 0, 1, 5179935843532800), (2, 1, 8, 1, 8, 8210500817161560), (2, 1, 8, 9, 0, -5665554828864000), (2, 9, 0, 1, 8, -5665554828864000), (2, 9, 0, 9, 0, 5665554828864000), (10, 1, 0, 1, 8, 9064887726182400), (10, 1, 0, 9, 0, -31373400984132720), (10, 1, 8, 1, 0, 9064887726182400), (10, 9, 0, 1, 0, -31373400984132720), (18, 1, 0, 1, 0, -5179935843532800), (2, 1, 9, 0, 8, 5665554828864000), (2, 1, 9, 8, 0, -5665554828864000), (2, 9, 1, 0, 8, -5665554828864000), (2, 9, 1, 8, 0, 5665554828864000), (3, 0, 8, 0, 9, -35827889584435200), (3, 0, 8, 8, 1, 1726645281177600), (3, 0, 16, 0, 1, -1173941535212340), (3, 8, 0, 0, 9, 35827889584435200), (3, 8, 0, 8, 1, -1726645281177600), (3, 16, 0, 0, 1, 1173941535212340), (11, 0, 8, 0, 1, 56547632958566400), (11, 8, 0, 0, 1, -56547632958566400), (3, 0, 8, 1, 8, -1726645281177600), (3, 0, 8, 9, 0, 35827889584435200), (3, 0, 16, 1, 0, 1173941535212340), (3, 8, 0, 1, 8, 1726645281177600), (3, 8, 0, 9, 0, -35827889584435200), (3, 16, 0, 1, 0, -1173941535212340), (11, 0, 8, 1, 0, -56547632958566400), (11, 8, 0, 1, 0, 56547632958566400), (3, 0, 1, 0, 16, -1173941535212340), (3, 0, 1, 16, 0, 1173941535212340), (3, 0, 9, 0, 8, -35827889584435200), (3, 0, 9, 8, 0, 35827889584435200), (3, 8, 1, 0, 8, 1726645281177600), (3, 8, 1, 8, 0, -1726645281177600), (11, 0, 1, 0, 8, 56547632958566400), (11, 0, 1, 8, 0, -56547632958566400), (3, 1, 0, 0, 16, 1173941535212340), (3, 1, 0, 16, 0, -1173941535212340), (3, 1, 8, 0, 8, -1726645281177600), (3, 1, 8, 8, 0, 1726645281177600), (3, 9, 0, 0, 8, 35827889584435200), (3, 9, 0, 8, 0, -35827889584435200), (11, 1, 0, 0, 8, -56547632958566400), (11, 1, 0, 8, 0, 56547632958566400), (4, 0, 8, 0, 8, 6474919804416000), (4, 0, 8, 8, 0, -6474919804416000), (4, 8, 0, 0, 8, -6474919804416000), (4, 8, 0, 8, 0, 6474919804416000)]
private def n6L4V_V2_6 : List N6L4Tag := [(24, 0, 2, 0, 8, 1), (24, 2, 0, 0, 8, -1), (24, 0, 2, 8, 0, -1), (24, 2, 0, 8, 0, 1), (24, 0, 8, 0, 2, 1), (24, 0, 8, 2, 0, -1), (24, 8, 0, 0, 2, -1), (24, 8, 0, 2, 0, 1)]
private def n6L4Vc_V2_6 : List N6L4Tag := [(24, 0, 2, 0, 8, 8)]
private def n6L4U_V2_6 : List N6L4Tag := [(0, 1, 9, 1, 9, 629506092096000), (0, 1, 9, 9, 1, -629506092096000), (0, 9, 1, 1, 9, -629506092096000), (0, 9, 1, 9, 1, 629506092096000), (1, 0, 9, 1, 9, -944259138144000), (1, 0, 9, 9, 1, 944259138144000), (1, 8, 1, 1, 9, 944259138144000), (1, 8, 1, 9, 1, -944259138144000), (1, 1, 8, 1, 9, -944259138144000), (1, 1, 8, 9, 1, 944259138144000), (1, 9, 0, 1, 9, 944259138144000), (1, 9, 0, 9, 1, -944259138144000), (1, 1, 9, 0, 9, -944259138144000), (1, 1, 9, 8, 1, 944259138144000), (1, 9, 1, 0, 9, 944259138144000), (1, 9, 1, 8, 1, -944259138144000), (1, 1, 9, 1, 8, -944259138144000), (1, 1, 9, 9, 0, 944259138144000), (1, 9, 1, 1, 8, 944259138144000), (1, 9, 1, 9, 0, -944259138144000), (2, 0, 8, 1, 9, 1573765230240000), (2, 0, 8, 9, 1, -1573765230240000), (2, 8, 0, 1, 9, -1573765230240000), (2, 8, 0, 9, 1, 1573765230240000), (2, 0, 9, 0, 9, 1573765230240000), (2, 0, 9, 8, 1, -1573765230240000), (2, 8, 1, 0, 9, -1573765230240000), (2, 8, 1, 8, 1, 1097459156062220), (10, 0, 1, 0, 9, 508382375268600), (10, 0, 1, 8, 1, -241209803923620), (10, 0, 9, 0, 1, 508382375268600), (10, 8, 1, 0, 1, -241209803923620), (18, 0, 1, 0, 1, -1878401214093600), (2, 0, 9, 1, 8, 1573765230240000), (2, 0, 9, 9, 0, -1573765230240000), (2, 8, 1, 1, 8, -1097459156062220), (2, 8, 1, 9, 0, 1573765230240000), (10, 0, 1, 1, 8, 241209803923620), (10, 0, 1, 9, 0, -508382375268600), (10, 0, 9, 1, 0, -508382375268600), (10, 8, 1, 1, 0, 241209803923620), (18, 0, 1, 1, 0, 1878401214093600), (2, 1, 8, 0, 9, 1573765230240000), (2, 1, 8, 8, 1, -1097459156062220), (2, 9, 0, 0, 9, -1573765230240000), (2, 9, 0, 8, 1, 1573765230240000), (10, 1, 0, 0, 9, -508382375268600), (10, 1, 0, 8, 1, 241209803923620), (10, 1, 8, 0, 1, 241209803923620), (10, 9, 0, 0, 1, -508382375268600), (18, 1, 0, 0, 1, 1878401214093600), (2, 1, 8, 1, 8, 1097459156062220), (2, 1, 8, 9, 0, -1573765230240000), (2, 9, 0, 1, 8, -1573765230240000), (2, 9, 0, 9, 0, 1573765230240000), (10, 1, 0, 1, 8, -241209803923620), (10, 1, 0, 9, 0, 508382375268600), (10, 1, 8, 1, 0, -241209803923620), (10, 9, 0, 1, 0, 508382375268600), (18, 1, 0, 1, 0, -1878401214093600), (2, 1, 9, 0, 8, 1573765230240000), (2, 1, 9, 8, 0, -1573765230240000), (2, 9, 1, 0, 8, -1573765230240000), (2, 9, 1, 8, 0, 1573765230240000), (3, 0, 8, 0, 9, -5792420814558960), (3, 0, 8, 8, 1, 2158306601472000), (3, 0, 16, 0, 1, 4316613202944000), (3, 8, 0, 0, 9, 5792420814558960), (3, 8, 0, 8, 1, -2158306601472000), (3, 16, 0, 0, 1, -4316613202944000), (11, 0, 8, 0, 1, -1173941535212340), (11, 8, 0, 0, 1, 1173941535212340), (3, 0, 8, 1, 8, -2158306601472000), (3, 0, 8, 9, 0, 5792420814558960), (3, 0, 16, 1, 0, -4316613202944000), (3, 8, 0, 1, 8, 2158306601472000), (3, 8, 0, 9, 0, -5792420814558960), (3, 16, 0, 1, 0, 4316613202944000), (11, 0, 8, 1, 0, 1173941535212340), (11, 8, 0, 1, 0, -1173941535212340), (3, 0, 1, 0, 16, 4316613202944000), (3, 0, 1, 16, 0, -4316613202944000), (3, 0, 9, 0, 8, -5792420814558960), (3, 0, 9, 8, 0, 5792420814558960), (3, 8, 1, 0, 8, 2158306601472000), (3, 8, 1, 8, 0, -2158306601472000), (11, 0, 1, 0, 8, -1173941535212340), (11, 0, 1, 8, 0, 1173941535212340), (3, 1, 0, 0, 16, -4316613202944000), (3, 1, 0, 16, 0, 4316613202944000), (3, 1, 8, 0, 8, -2158306601472000), (3, 1, 8, 8, 0, 2158306601472000), (3, 9, 0, 0, 8, 5792420814558960), (3, 9, 0, 8, 0, -5792420814558960), (11, 1, 0, 0, 8, 1173941535212340), (11, 1, 0, 8, 0, -1173941535212340), (4, 0, 8, 0, 8, 6474919804416000), (4, 0, 8, 8, 0, -6474919804416000), (4, 8, 0, 0, 8, -6474919804416000), (4, 8, 0, 8, 0, 6474919804416000)]
private def n6L4V_V2_7 : List N6L4Tag := [(24, 0, 1, 0, 9, 1), (24, 1, 0, 0, 9, -1), (24, 0, 1, 9, 0, -1), (24, 1, 0, 9, 0, 1), (24, 0, 9, 0, 1, 1), (24, 0, 9, 1, 0, -1), (24, 9, 0, 0, 1, -1), (24, 9, 0, 1, 0, 1)]
private def n6L4Vc_V2_7 : List N6L4Tag := [(24, 0, 1, 0, 9, 8)]
private def n6L4U_V2_7 : List N6L4Tag := [(0, 1, 9, 1, 9, -23714580677887596), (0, 1, 9, 9, 1, 23714580677887596), (0, 9, 1, 1, 9, 23714580677887596), (0, 9, 1, 9, 1, -23714580677887596), (1, 0, 9, 1, 9, 35571871016831394), (1, 0, 9, 9, 1, -35571871016831394), (1, 8, 1, 1, 9, -35571871016831394), (1, 8, 1, 9, 1, 35571871016831394), (1, 1, 8, 1, 9, 35571871016831394), (1, 1, 8, 9, 1, -35571871016831394), (1, 9, 0, 1, 9, -35571871016831394), (1, 9, 0, 9, 1, 35571871016831394), (1, 1, 9, 0, 9, 35571871016831394), (1, 1, 9, 8, 1, -35571871016831394), (1, 9, 1, 0, 9, -35571871016831394), (1, 9, 1, 8, 1, 35571871016831394), (1, 1, 9, 1, 8, 35571871016831394), (1, 1, 9, 9, 0, -35571871016831394), (1, 9, 1, 1, 8, -35571871016831394), (1, 9, 1, 9, 0, 35571871016831394), (2, 0, 8, 1, 9, -59286451694718990), (2, 0, 8, 9, 1, 59286451694718990), (2, 8, 0, 1, 9, 59286451694718990), (2, 8, 0, 9, 1, -59286451694718990), (2, 0, 9, 0, 9, -59286451694718990), (2, 0, 9, 8, 1, 59286451694718990), (2, 8, 1, 0, 9, 59286451694718990), (2, 8, 1, 8, 1, -49209390513561600), (10, 0, 1, 0, 9, 27702235765117200), (10, 0, 1, 8, 1, -15539807530598400), (10, 0, 9, 0, 1, 27702235765117200), (10, 8, 1, 0, 1, -15539807530598400), (18, 0, 1, 0, 1, 8385712325411400), (2, 0, 9, 1, 8, -59286451694718990), (2, 0, 9, 9, 0, 59286451694718990), (2, 8, 1, 1, 8, 49209390513561600), (2, 8, 1, 9, 0, -59286451694718990), (10, 0, 1, 1, 8, 15539807530598400), (10, 0, 1, 9, 0, -27702235765117200), (10, 0, 9, 1, 0, -27702235765117200), (10, 8, 1, 1, 0, 15539807530598400), (18, 0, 1, 1, 0, -8385712325411400), (2, 1, 8, 0, 9, -59286451694718990), (2, 1, 8, 8, 1, 49209390513561600), (2, 9, 0, 0, 9, 59286451694718990), (2, 9, 0, 8, 1, -59286451694718990), (10, 1, 0, 0, 9, -27702235765117200), (10, 1, 0, 8, 1, 15539807530598400), (10, 1, 8, 0, 1, 15539807530598400), (10, 9, 0, 0, 1, -27702235765117200), (18, 1, 0, 0, 1, -8385712325411400), (2, 1, 8, 1, 8, -49209390513561600), (2, 1, 8, 9, 0, 59286451694718990), (2, 9, 0, 1, 8, 59286451694718990), (2, 9, 0, 9, 0, -59286451694718990), (10, 1, 0, 1, 8, -15539807530598400), (10, 1, 0, 9, 0, 27702235765117200), (10, 1, 8, 1, 0, -15539807530598400), (10, 9, 0, 1, 0, 27702235765117200), (18, 1, 0, 1, 0, 8385712325411400), (2, 1, 9, 0, 8, -59286451694718990), (2, 1, 9, 8, 0, 59286451694718990), (2, 9, 1, 0, 8, 59286451694718990), (2, 9, 1, 8, 0, -59286451694718990), (3, 0, 8, 0, 9, 146764848900096000), (3, 0, 8, 8, 1, -99282103667712000), (3, 0, 16, 0, 1, -5792420814558960), (3, 8, 0, 0, 9, -146764848900096000), (3, 8, 0, 8, 1, 99282103667712000), (3, 16, 0, 0, 1, 5792420814558960), (11, 0, 8, 0, 1, -35827889584435200), (11, 8, 0, 0, 1, 35827889584435200), (3, 0, 8, 1, 8, 99282103667712000), (3, 0, 8, 9, 0, -146764848900096000), (3, 0, 16, 1, 0, 5792420814558960), (3, 8, 0, 1, 8, -99282103667712000), (3, 8, 0, 9, 0, 146764848900096000), (3, 16, 0, 1, 0, -5792420814558960), (11, 0, 8, 1, 0, 35827889584435200), (11, 8, 0, 1, 0, -35827889584435200), (3, 0, 1, 0, 16, -5792420814558960), (3, 0, 1, 16, 0, 5792420814558960), (3, 0, 9, 0, 8, 146764848900096000), (3, 0, 9, 8, 0, -146764848900096000), (3, 8, 1, 0, 8, -99282103667712000), (3, 8, 1, 8, 0, 99282103667712000), (11, 0, 1, 0, 8, -35827889584435200), (11, 0, 1, 8, 0, 35827889584435200), (3, 1, 0, 0, 16, 5792420814558960), (3, 1, 0, 16, 0, -5792420814558960), (3, 1, 8, 0, 8, 99282103667712000), (3, 1, 8, 8, 0, -99282103667712000), (3, 9, 0, 0, 8, -146764848900096000), (3, 9, 0, 8, 0, 146764848900096000), (11, 1, 0, 0, 8, 35827889584435200), (11, 1, 0, 8, 0, -35827889584435200), (4, 0, 8, 0, 8, -209355740342784000), (4, 0, 8, 8, 0, 209355740342784000), (4, 8, 0, 0, 8, 209355740342784000), (4, 8, 0, 8, 0, -209355740342784000)]
private def n6L4V_V2_8 : List N6L4Tag := [(24, 0, 1, 1, 8, 1), (24, 1, 0, 1, 8, -1), (24, 0, 1, 8, 1, -1), (24, 1, 0, 8, 1, 1), (24, 1, 8, 0, 1, 1), (24, 1, 8, 1, 0, -1), (24, 8, 1, 0, 1, -1), (24, 8, 1, 1, 0, 1)]
private def n6L4Vc_V2_8 : List N6L4Tag := [(24, 0, 1, 1, 8, 8)]
private def n6L4U_V2_8 : List N6L4Tag := [(0, 1, 9, 1, 9, 19101013423027200), (0, 1, 9, 9, 1, -19101013423027200), (0, 9, 1, 1, 9, -19101013423027200), (0, 9, 1, 9, 1, 19101013423027200), (1, 0, 9, 1, 9, -28651520134540800), (1, 0, 9, 9, 1, 28651520134540800), (1, 8, 1, 1, 9, 28651520134540800), (1, 8, 1, 9, 1, -28651520134540800), (1, 1, 8, 1, 9, -28651520134540800), (1, 1, 8, 9, 1, 28651520134540800), (1, 9, 0, 1, 9, 28651520134540800), (1, 9, 0, 9, 1, -28651520134540800), (1, 1, 9, 0, 9, -28651520134540800), (1, 1, 9, 8, 1, 28651520134540800), (1, 9, 1, 0, 9, 28651520134540800), (1, 9, 1, 8, 1, -28651520134540800), (1, 1, 9, 1, 8, -28651520134540800), (1, 1, 9, 9, 0, 28651520134540800), (1, 9, 1, 1, 8, 28651520134540800), (1, 9, 1, 9, 0, -28651520134540800), (2, 0, 8, 1, 9, 47752533557568000), (2, 0, 8, 9, 1, -47752533557568000), (2, 8, 0, 1, 9, -47752533557568000), (2, 8, 0, 9, 1, 47752533557568000), (2, 0, 9, 0, 9, 47752533557568000), (2, 0, 9, 8, 1, -47752533557568000), (2, 8, 1, 0, 9, -47752533557568000), (2, 8, 1, 8, 1, 38417857506201600), (10, 0, 1, 0, 9, -8863467371757600), (10, 0, 1, 8, 1, 8136647269846200), (10, 0, 9, 0, 1, -8863467371757600), (10, 8, 1, 0, 1, 8136647269846200), (18, 0, 1, 0, 1, 1962710065713600), (2, 0, 9, 1, 8, 47752533557568000), (2, 0, 9, 9, 0, -47752533557568000), (2, 8, 1, 1, 8, -38417857506201600), (2, 8, 1, 9, 0, 47752533557568000), (10, 0, 1, 1, 8, -8136647269846200), (10, 0, 1, 9, 0, 8863467371757600), (10, 0, 9, 1, 0, 8863467371757600), (10, 8, 1, 1, 0, -8136647269846200), (18, 0, 1, 1, 0, -1962710065713600), (2, 1, 8, 0, 9, 47752533557568000), (2, 1, 8, 8, 1, -38417857506201600), (2, 9, 0, 0, 9, -47752533557568000), (2, 9, 0, 8, 1, 47752533557568000), (10, 1, 0, 0, 9, 8863467371757600), (10, 1, 0, 8, 1, -8136647269846200), (10, 1, 8, 0, 1, -8136647269846200), (10, 9, 0, 0, 1, 8863467371757600), (18, 1, 0, 0, 1, -1962710065713600), (2, 1, 8, 1, 8, 38417857506201600), (2, 1, 8, 9, 0, -47752533557568000), (2, 9, 0, 1, 8, -47752533557568000), (2, 9, 0, 9, 0, 47752533557568000), (10, 1, 0, 1, 8, 8136647269846200), (10, 1, 0, 9, 0, -8863467371757600), (10, 1, 8, 1, 0, 8136647269846200), (10, 9, 0, 1, 0, -8863467371757600), (18, 1, 0, 1, 0, 1962710065713600), (2, 1, 9, 0, 8, 47752533557568000), (2, 1, 9, 8, 0, -47752533557568000), (2, 9, 1, 0, 8, -47752533557568000), (2, 9, 1, 8, 0, 47752533557568000), (3, 0, 8, 0, 9, -99282103667712000), (3, 0, 8, 8, 1, 87195586699468800), (3, 0, 16, 0, 1, 2158306601472000), (3, 8, 0, 0, 9, 99282103667712000), (3, 8, 0, 8, 1, -87195586699468800), (3, 16, 0, 0, 1, -2158306601472000), (11, 0, 8, 0, 1, 1726645281177600), (11, 8, 0, 0, 1, -1726645281177600), (3, 0, 8, 1, 8, -87195586699468800), (3, 0, 8, 9, 0, 99282103667712000), (3, 0, 16, 1, 0, -2158306601472000), (3, 8, 0, 1, 8, 87195586699468800), (3, 8, 0, 9, 0, -99282103667712000), (3, 16, 0, 1, 0, 2158306601472000), (11, 0, 8, 1, 0, -1726645281177600), (11, 8, 0, 1, 0, 1726645281177600), (3, 0, 1, 0, 16, 2158306601472000), (3, 0, 1, 16, 0, -2158306601472000), (3, 0, 9, 0, 8, -99282103667712000), (3, 0, 9, 8, 0, 99282103667712000), (3, 8, 1, 0, 8, 87195586699468800), (3, 8, 1, 8, 0, -87195586699468800), (11, 0, 1, 0, 8, 1726645281177600), (11, 0, 1, 8, 0, -1726645281177600), (3, 1, 0, 0, 16, -2158306601472000), (3, 1, 0, 16, 0, 2158306601472000), (3, 1, 8, 0, 8, -87195586699468800), (3, 1, 8, 8, 0, 87195586699468800), (3, 9, 0, 0, 8, 99282103667712000), (3, 9, 0, 8, 0, -99282103667712000), (11, 1, 0, 0, 8, -1726645281177600), (11, 1, 0, 8, 0, 1726645281177600), (4, 0, 8, 0, 8, 173096189438054400), (4, 0, 8, 8, 0, -173096189438054400), (4, 8, 0, 0, 8, -173096189438054400), (4, 8, 0, 8, 0, 173096189438054400)]
private def n6L4V_V2_9 : List N6L4Tag := [(0, 8, 9, 8, 9, 2), (0, 8, 9, 9, 8, -2), (0, 9, 8, 8, 9, -2), (0, 9, 8, 9, 8, 2), (8, 0, 9, 8, 9, -3), (8, 0, 9, 9, 8, 3), (8, 1, 8, 8, 9, 3), (8, 1, 8, 9, 8, -3), (8, 8, 1, 8, 9, -3), (8, 8, 1, 9, 8, 3), (8, 9, 0, 8, 9, 3), (8, 9, 0, 9, 8, -3), (8, 8, 9, 0, 9, -3), (8, 8, 9, 1, 8, 3), (8, 9, 8, 0, 9, 3), (8, 9, 8, 1, 8, -3), (8, 8, 9, 8, 1, -3), (8, 8, 9, 9, 0, 3), (8, 9, 8, 8, 1, 3), (8, 9, 8, 9, 0, -3), (16, 0, 1, 8, 9, 5), (16, 0, 1, 9, 8, -5), (16, 1, 0, 8, 9, -5), (16, 1, 0, 9, 8, 5), (16, 0, 9, 0, 9, 5), (16, 0, 9, 1, 8, -5), (16, 1, 8, 0, 9, -5), (16, 0, 9, 8, 1, 5), (16, 0, 9, 9, 0, -5), (16, 1, 8, 9, 0, 5), (16, 8, 1, 0, 9, 5), (16, 9, 0, 0, 9, -5), (16, 9, 0, 1, 8, 5), (16, 8, 1, 9, 0, -5), (16, 9, 0, 8, 1, -5), (16, 9, 0, 9, 0, 5), (16, 8, 9, 0, 1, 5), (16, 8, 9, 1, 0, -5), (16, 9, 8, 0, 1, -5), (16, 9, 8, 1, 0, 5)]
private def n6L4Vc_V2_9 : List N6L4Tag := [(0, 8, 9, 8, 9, 8), (8, 0, 9, 8, 9, -24), (8, 1, 8, 8, 9, 24), (16, 0, 1, 8, 9, 40), (16, 0, 9, 0, 9, 20), (16, 0, 9, 1, 8, -40)]
private def n6L4U_V2_9 : List N6L4Tag := [(0, 1, 9, 1, 9, 2302193708236800), (0, 1, 9, 9, 1, -2302193708236800), (0, 9, 1, 1, 9, -2302193708236800), (0, 9, 1, 9, 1, 2302193708236800), (1, 0, 9, 1, 9, -3453290562355200), (1, 0, 9, 9, 1, 3453290562355200), (1, 8, 1, 1, 9, 3453290562355200), (1, 8, 1, 9, 1, -3453290562355200), (1, 1, 8, 1, 9, -3453290562355200), (1, 1, 8, 9, 1, 3453290562355200), (1, 9, 0, 1, 9, 3453290562355200), (1, 9, 0, 9, 1, -3453290562355200), (1, 1, 9, 0, 9, -3453290562355200), (1, 1, 9, 8, 1, 3453290562355200), (1, 9, 1, 0, 9, 3453290562355200), (1, 9, 1, 8, 1, -3453290562355200), (1, 1, 9, 1, 8, -3453290562355200), (1, 1, 9, 9, 0, 3453290562355200), (1, 9, 1, 1, 8, 3453290562355200), (1, 9, 1, 9, 0, -3453290562355200), (2, 0, 8, 1, 9, 5755484270592000), (2, 0, 8, 9, 1, -5755484270592000), (2, 8, 0, 1, 9, -5755484270592000), (2, 8, 0, 9, 1, 5755484270592000), (2, 0, 9, 0, 9, 5755484270592000), (2, 0, 9, 8, 1, -5755484270592000), (2, 8, 1, 0, 9, -5755484270592000), (2, 8, 1, 8, 1, 4417157870776448), (10, 0, 1, 0, 9, -1711048143627900), (10, 0, 1, 8, 1, 1265162647397824), (10, 0, 9, 0, 1, -1711048143627900), (10, 8, 1, 0, 1, 1265162647397824), (18, 0, 1, 0, 1, 355092606384992), (2, 0, 9, 1, 8, 5755484270592000), (2, 0, 9, 9, 0, -5755484270592000), (2, 8, 1, 1, 8, -4417157870776448), (2, 8, 1, 9, 0, 5755484270592000), (10, 0, 1, 1, 8, -1265162647397824), (10, 0, 1, 9, 0, 1711048143627900), (10, 0, 9, 1, 0, 1711048143627900), (10, 8, 1, 1, 0, -1265162647397824), (18, 0, 1, 1, 0, -355092606384992), (2, 1, 8, 0, 9, 5755484270592000), (2, 1, 8, 8, 1, -4417157870776448), (2, 9, 0, 0, 9, -5755484270592000), (2, 9, 0, 8, 1, 5755484270592000), (10, 1, 0, 0, 9, 1711048143627900), (10, 1, 0, 8, 1, -1265162647397824), (10, 1, 8, 0, 1, -1265162647397824), (10, 9, 0, 0, 1, 1711048143627900), (18, 1, 0, 0, 1, -355092606384992), (2, 1, 8, 1, 8, 4417157870776448), (2, 1, 8, 9, 0, -5755484270592000), (2, 9, 0, 1, 8, -5755484270592000), (2, 9, 0, 9, 0, 5755484270592000), (10, 1, 0, 1, 8, 1265162647397824), (10, 1, 0, 9, 0, -1711048143627900), (10, 1, 8, 1, 0, 1265162647397824), (10, 9, 0, 1, 0, -1711048143627900), (18, 1, 0, 1, 0, 355092606384992), (2, 1, 9, 0, 8, 5755484270592000), (2, 1, 9, 8, 0, -5755484270592000), (2, 9, 1, 0, 8, -5755484270592000), (2, 9, 1, 8, 0, 5755484270592000), (3, 0, 8, 0, 9, -11857290338943798), (3, 0, 8, 8, 1, 9550506711513600), (3, 0, 16, 0, 1, 314753046048000), (3, 8, 0, 0, 9, 11857290338943798), (3, 8, 0, 8, 1, -9550506711513600), (3, 16, 0, 0, 1, -314753046048000), (11, 0, 8, 0, 1, 1133110965772800), (11, 8, 0, 0, 1, -1133110965772800), (3, 0, 8, 1, 8, -9550506711513600), (3, 0, 8, 9, 0, 11857290338943798), (3, 0, 16, 1, 0, -314753046048000), (3, 8, 0, 1, 8, 9550506711513600), (3, 8, 0, 9, 0, -11857290338943798), (3, 16, 0, 1, 0, 314753046048000), (11, 0, 8, 1, 0, -1133110965772800), (11, 8, 0, 1, 0, 1133110965772800), (3, 0, 1, 0, 16, 314753046048000), (3, 0, 1, 16, 0, -314753046048000), (3, 0, 9, 0, 8, -11857290338943798), (3, 0, 9, 8, 0, 11857290338943798), (3, 8, 1, 0, 8, 9550506711513600), (3, 8, 1, 8, 0, -9550506711513600), (11, 0, 1, 0, 8, 1133110965772800), (11, 0, 1, 8, 0, -1133110965772800), (3, 1, 0, 0, 16, -314753046048000), (3, 1, 0, 16, 0, 314753046048000), (3, 1, 8, 0, 8, -9550506711513600), (3, 1, 8, 8, 0, 9550506711513600), (3, 9, 0, 0, 8, 11857290338943798), (3, 9, 0, 8, 0, -11857290338943798), (11, 1, 0, 0, 8, -1133110965772800), (11, 1, 0, 8, 0, 1133110965772800), (4, 0, 8, 0, 8, 19478717078284800), (4, 0, 8, 8, 0, -19478717078284800), (4, 8, 0, 0, 8, -19478717078284800), (4, 8, 0, 8, 0, 19478717078284800)]
private def n6L4Vs_V2 : List (List N6L4Tag) := [n6L4V_V2_0, n6L4V_V2_1, n6L4V_V2_2, n6L4V_V2_3, n6L4V_V2_4, n6L4V_V2_5, n6L4V_V2_6, n6L4V_V2_7, n6L4V_V2_8, n6L4V_V2_9]
private def n6L4Vcs_V2 : List (List N6L4Tag) := [n6L4Vc_V2_0, n6L4Vc_V2_1, n6L4Vc_V2_2, n6L4Vc_V2_3, n6L4Vc_V2_4, n6L4Vc_V2_5, n6L4Vc_V2_6, n6L4Vc_V2_7, n6L4Vc_V2_8, n6L4Vc_V2_9]
private def n6L4Us_V2 : List (List N6L4Tag) := [n6L4U_V2_0, n6L4U_V2_1, n6L4U_V2_2, n6L4U_V2_3, n6L4U_V2_4, n6L4U_V2_5, n6L4U_V2_6, n6L4U_V2_7, n6L4U_V2_8, n6L4U_V2_9]
private def n6L4G_V2 : List (List ℤ) := [
  [18993098092953600, 863322640588800, -5099839256853600, -3453290562355200, -1726645281177600, -5179935843532800, -1878401214093600, 8385712325411400, 1962710065713600, 355092606384992],
  [863322640588800, 22302145351275888, 77699037652992000, -8720593866800550, 4792532691376388, 8210500817161560, 1097459156062220, -49209390513561600, 38417857506201600, 4417157870776448],
  [-5099839256853600, 77699037652992000, 362595509047296000, -16403130171187200, 18993098092953600, 6474919804416000, 6474919804416000, -209355740342784000, 173096189438054400, 19478717078284800],
  [-3453290562355200, -8720593866800550, -16403130171187200, 23741372616192000, -5179935843532800, -31373400984132720, 508382375268600, 27702235765117200, -8863467371757600, -1711048143627900],
  [-1726645281177600, 4792532691376388, 18993098092953600, -5179935843532800, 6474919804416000, 9064887726182400, -241209803923620, -15539807530598400, 8136647269846200, 1265162647397824],
  [-5179935843532800, 8210500817161560, 6474919804416000, -31373400984132720, 9064887726182400, 56547632958566400, -1173941535212340, -35827889584435200, 1726645281177600, 1133110965772800],
  [-1878401214093600, 1097459156062220, 6474919804416000, 508382375268600, -241209803923620, -1173941535212340, 4316613202944000, -5792420814558960, 2158306601472000, 314753046048000],
  [8385712325411400, -49209390513561600, -209355740342784000, 27702235765117200, -15539807530598400, -35827889584435200, -5792420814558960, 146764848900096000, -99282103667712000, -11857290338943798],
  [1962710065713600, 38417857506201600, 173096189438054400, -8863467371757600, 8136647269846200, 1726645281177600, 2158306601472000, -99282103667712000, 87195586699468800, 9550506711513600],
  [355092606384992, 4417157870776448, 19478717078284800, -1711048143627900, 1265162647397824, 1133110965772800, 314753046048000, -11857290338943798, 9550506711513600, 1151096854118400]
]
private def n6L4Sqs_V2 : List (ℤ × List ℤ) := [
  (105386064525, [3296, 160, -944, -640, -320, -960, -352, 1552, 368, 65]),
  (421544258100, [0, 1792, 6608, -728, 416, 720, 104, -4208, 3248, 373]),
  (421544258100, [0, 0, 3312, 648, 24, -1200, 72, -1096, 1480, 153]),
  (105386064525, [0, 0, 0, 3088, -720, -4688, 64, 2736, 144, -101]),
  (105386064525, [0, 0, 0, 0, 1392, 560, -272, 48, -256, 61]),
  (105386064525, [0, 0, 0, 0, 0, 1632, -336, -416, -16, -57]),
  (1686177032400, [0, 0, 0, 0, 0, 0, 312, -256, -76, 5]),
  (431661320294400, [0, 0, 0, 0, 0, 0, 0, 21, -5, -1]),
  (168617703240000, [0, 0, 0, 0, 0, 0, 0, 0, 24, 1]),
  (1920661025968125, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (323745990220800, [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1511017990003200, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (1294983960883200, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (647491980441600, [1, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (1942475941324800, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (2050391271398400, [1, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (2405442556339200, [1, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (2212264266508800, [1, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (9251021550218, [16, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (3075586907097600, [0, 1, -1, 0, 0, 0, 0, 0, 0, 0]),
  (2610047587190400, [0, 1, 0, 1, 0, 0, 0, 0, 0, 0]),
  (2131582422554368, [0, 1, 0, 0, -1, 0, 0, 0, 0, 0]),
  (2233911761564160, [0, 1, 0, 0, 0, -1, 0, 0, 0, 0]),
  (2389631151550720, [0, 1, 0, 0, 0, 0, -1, 0, 0, 0]),
  (3183502237171200, [0, 1, 0, 0, 0, 0, 0, 1, 0, 0]),
  (1025195635699200, [0, 1, 0, 0, 0, 0, 0, 0, -1, 0]),
  (10302385221058, [0, 16, 0, 0, 0, 0, 0, 0, 0, -1]),
  (9712379706624000, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0]),
  (8579268740851200, [0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
  (11331109657728000, [0, 0, 1, 0, 0, -1, 0, 0, 0, 0]),
  (10845490672396800, [0, 0, 1, 0, 0, 0, -1, 0, 0, 0]),
  (7473136607596800, [0, 0, 1, 0, 0, 0, 0, 1, 0, 0]),
  (944259138144000, [0, 0, 1, 0, 0, 0, 0, 0, 1, 0]),
  (29824256260575, [0, 0, 16, 0, 0, 0, 0, 0, 0, 1]),
  (2320179596582400, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0]),
  (1728592478603520, [0, 0, 0, 1, 0, 1, 0, 0, 0, 0]),
  (215830660147200, [0, 0, 0, 1, 0, 0, 1, 0, 0, 0]),
  (4746143334912000, [0, 0, 0, 1, 0, 0, 0, -1, 0, 0]),
  (3178522976563200, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0]),
  (26241130066725, [0, 0, 0, 16, 0, 0, 0, 0, 0, 1]),
  (4208697872870400, [0, 0, 0, 0, 1, -1, 0, 0, 0, 0]),
  (1516349871617280, [0, 0, 0, 0, 1, 0, -1, 0, 0, 0]),
  (7365221277523200, [0, 0, 0, 0, 1, 0, 0, 1, 0, 0]),
  (2913713911987200, [0, 0, 0, 0, 1, 0, 0, 0, -1, 0]),
  (25491656514254, [0, 0, 0, 0, 16, 0, 0, 0, 0, -1]),
  (427871010140160, [0, 0, 0, 0, 0, 1, -1, 0, 0, 0]),
  (7230327114931200, [0, 0, 0, 0, 0, 1, 0, 1, 0, 0]),
  (404682487776000, [0, 0, 0, 0, 0, 1, 0, 0, -1, 0]),
  (25924971873150, [0, 0, 0, 0, 0, 16, 0, 0, 0, -1]),
  (7474342111157760, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0]),
  (4424528533017600, [0, 0, 0, 0, 0, 0, 1, 0, -1, 0]),
  (41241079917450, [0, 0, 0, 0, 0, 0, 16, 0, 0, -1]),
  (2616946754284800, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0]),
  (23548848219183, [0, 0, 0, 0, 0, 0, 0, 16, 0, 1]),
  (4531600774575, [0, 0, 0, 0, 0, 0, 0, 0, 16, 1]),
  (55928465724232192, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (51338904476939136, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20018090359680000, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (38402941092286080, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (35366472929238528, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (30385339865909760, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (32293204078945280, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (11585271712968192, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (50158628912313600, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (138946378233187, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
]

private def n6L4V_V3_0 : List N6L4Tag := [(18, 0, 0, 8, 8, -1), (18, 8, 8, 0, 0, 1)]
private def n6L4Vc_V3_0 : List N6L4Tag := [(18, 0, 0, 8, 8, -2)]
private def n6L4U_V3_0 : List N6L4Tag := [(0, 1, 1, 1, 17, -6535622177582400), (0, 1, 1, 9, 9, 14750453135150208), (0, 1, 1, 17, 1, -6535622177582400), (0, 1, 17, 1, 1, 6535622177582400), (0, 9, 9, 1, 1, -14750453135150208), (0, 17, 1, 1, 1, 6535622177582400), (8, 1, 1, 1, 9, 63454214083276800), (8, 1, 1, 9, 1, 63454214083276800), (8, 1, 9, 1, 1, -63454214083276800), (8, 9, 1, 1, 1, -63454214083276800), (1, 0, 1, 1, 17, 9803433266373600), (1, 0, 1, 9, 9, -22125679702725312), (1, 0, 1, 17, 1, 9803433266373600), (1, 0, 17, 1, 1, -9803433266373600), (1, 8, 9, 1, 1, 22125679702725312), (1, 16, 1, 1, 1, -9803433266373600), (9, 0, 1, 1, 9, -95181321124915200), (9, 0, 1, 9, 1, -95181321124915200), (9, 0, 9, 1, 1, 95181321124915200), (9, 8, 1, 1, 1, -17266452811776000), (17, 0, 1, 1, 1, 492093905135616000), (1, 1, 0, 1, 17, 9803433266373600), (1, 1, 0, 9, 9, -22125679702725312), (1, 1, 0, 17, 1, 9803433266373600), (1, 1, 16, 1, 1, -9803433266373600), (1, 9, 8, 1, 1, 22125679702725312), (1, 17, 0, 1, 1, -9803433266373600), (9, 1, 0, 1, 9, -95181321124915200), (9, 1, 0, 9, 1, -95181321124915200), (9, 1, 8, 1, 1, -17266452811776000), (9, 9, 0, 1, 1, 95181321124915200), (17, 1, 0, 1, 1, 492093905135616000), (1, 1, 1, 0, 17, 9803433266373600), (1, 1, 1, 8, 9, -22125679702725312), (1, 1, 1, 16, 1, 9803433266373600), (1, 1, 17, 0, 1, -9803433266373600), (1, 9, 9, 0, 1, 22125679702725312), (1, 17, 1, 0, 1, -9803433266373600), (9, 1, 1, 0, 9, -95181321124915200), (9, 1, 1, 8, 1, 17266452811776000), (9, 1, 9, 0, 1, 95181321124915200), (9, 9, 1, 0, 1, 95181321124915200), (17, 1, 1, 0, 1, -492093905135616000), (1, 1, 1, 1, 16, 9803433266373600), (1, 1, 1, 9, 8, -22125679702725312), (1, 1, 1, 17, 0, 9803433266373600), (1, 1, 17, 1, 0, -9803433266373600), (1, 9, 9, 1, 0, 22125679702725312), (1, 17, 1, 1, 0, -9803433266373600), (9, 1, 1, 1, 8, 17266452811776000), (9, 1, 1, 9, 0, -95181321124915200), (9, 1, 9, 1, 0, 95181321124915200), (9, 9, 1, 1, 0, 95181321124915200), (17, 1, 1, 1, 0, -492093905135616000), (2, 0, 0, 1, 17, -16339055443956000), (2, 0, 0, 9, 9, 36876132837875520), (2, 0, 0, 17, 1, -16339055443956000), (2, 0, 16, 1, 1, 16339055443956000), (2, 8, 8, 1, 1, -60432584841216000), (2, 16, 0, 1, 1, 16339055443956000), (10, 0, 0, 1, 9, 183887722445414400), (10, 0, 0, 9, 1, 183887722445414400), (10, 0, 8, 1, 1, 37986196185907200), (10, 8, 0, 1, 1, 37986196185907200), (18, 0, 0, 1, 1, -911668708461772800), (2, 0, 1, 0, 17, -16339055443956000), (2, 0, 1, 8, 9, 36876132837875520), (2, 0, 1, 16, 1, -16339055443956000), (2, 0, 17, 0, 1, 16339055443956000), (2, 8, 9, 0, 1, -36876132837875520), (2, 16, 1, 0, 1, 16339055443956000), (10, 0, 1, 0, 9, 207197433741312000), (10, 0, 1, 8, 1, -23309711295897600), (10, 0, 9, 0, 1, -207197433741312000), (10, 8, 1, 0, 1, 23309711295897600), (2, 0, 1, 1, 16, -16339055443956000), (2, 0, 1, 9, 8, 36876132837875520), (2, 0, 1, 17, 0, -16339055443956000), (2, 0, 17, 1, 0, 16339055443956000), (2, 8, 9, 1, 0, -36876132837875520), (2, 16, 1, 1, 0, 16339055443956000), (10, 0, 1, 1, 8, -23309711295897600), (10, 0, 1, 9, 0, 207197433741312000), (10, 0, 9, 1, 0, -207197433741312000), (10, 8, 1, 1, 0, 23309711295897600), (2, 1, 0, 0, 17, -16339055443956000), (2, 1, 0, 8, 9, 36876132837875520), (2, 1, 0, 16, 1, -16339055443956000), (2, 1, 16, 0, 1, 16339055443956000), (2, 9, 8, 0, 1, -36876132837875520), (2, 17, 0, 0, 1, 16339055443956000), (10, 1, 0, 0, 9, 207197433741312000), (10, 1, 0, 8, 1, -23309711295897600), (10, 1, 8, 0, 1, 23309711295897600), (10, 9, 0, 0, 1, -207197433741312000), (2, 1, 0, 1, 16, -16339055443956000), (2, 1, 0, 9, 8, 36876132837875520), (2, 1, 0, 17, 0, -16339055443956000), (2, 1, 16, 1, 0, 16339055443956000), (2, 9, 8, 1, 0, -36876132837875520), (2, 17, 0, 1, 0, 16339055443956000), (10, 1, 0, 1, 8, -23309711295897600), (10, 1, 0, 9, 0, 207197433741312000), (10, 1, 8, 1, 0, 23309711295897600), (10, 9, 0, 1, 0, -207197433741312000), (2, 1, 1, 0, 16, -16339055443956000), (2, 1, 1, 8, 8, 60432584841216000), (2, 1, 1, 16, 0, -16339055443956000), (2, 1, 17, 0, 0, 16339055443956000), (2, 9, 9, 0, 0, -36876132837875520), (2, 17, 1, 0, 0, 16339055443956000), (10, 1, 1, 0, 8, -37986196185907200), (10, 1, 1, 8, 0, -37986196185907200), (10, 1, 9, 0, 0, -183887722445414400), (10, 9, 1, 0, 0, -183887722445414400), (18, 1, 1, 0, 0, 911668708461772800), (3, 0, 0, 0, 17, 91512199902412800), (3, 0, 0, 8, 9, -190021326602713200), (3, 0, 0, 16, 1, 57930298125134400), (3, 0, 8, 0, 9, 39332209535677800), (3, 0, 8, 8, 1, 6043258484121600), (3, 0, 16, 0, 1, -58682333081584800), (3, 8, 0, 0, 9, 39332209535677800), (3, 8, 0, 8, 1, 6043258484121600), (3, 8, 8, 0, 1, 75109069731225600), (3, 16, 0, 0, 1, -58682333081584800), (11, 0, 0, 0, 9, -442021191981465600), (11, 0, 0, 8, 1, 92375522543001600), (11, 0, 8, 0, 1, 16403130171187200), (11, 8, 0, 0, 1, 16403130171187200), (19, 0, 0, 0, 1, 439431224059699200), (3, 0, 0, 1, 16, 57930298125134400), (3, 0, 0, 9, 8, -190021326602713200), (3, 0, 0, 17, 0, 91512199902412800), (3, 0, 8, 1, 8, 6043258484121600), (3, 0, 8, 9, 0, 39332209535677800), (3, 0, 16, 1, 0, -58682333081584800), (3, 8, 0, 1, 8, 6043258484121600), (3, 8, 0, 9, 0, 39332209535677800), (3, 8, 8, 1, 0, 75109069731225600), (3, 16, 0, 1, 0, -58682333081584800), (11, 0, 0, 1, 8, 92375522543001600), (11, 0, 0, 9, 0, -442021191981465600), (11, 0, 8, 1, 0, 16403130171187200), (11, 8, 0, 1, 0, 16403130171187200), (19, 0, 0, 1, 0, 439431224059699200), (3, 0, 1, 0, 16, 58682333081584800), (3, 0, 1, 8, 8, -75109069731225600), (3, 0, 1, 16, 0, 58682333081584800), (3, 0, 9, 0, 8, -39332209535677800), (3, 0, 9, 8, 0, -39332209535677800), (3, 0, 17, 0, 0, -91512199902412800), (3, 8, 1, 0, 8, -6043258484121600), (3, 8, 1, 8, 0, -6043258484121600), (3, 8, 9, 0, 0, 190021326602713200), (3, 16, 1, 0, 0, -57930298125134400), (11, 0, 1, 0, 8, -16403130171187200), (11, 0, 1, 8, 0, -16403130171187200), (11, 0, 9, 0, 0, 442021191981465600), (11, 8, 1, 0, 0, -92375522543001600), (19, 0, 1, 0, 0, -439431224059699200), (3, 1, 0, 0, 16, 58682333081584800), (3, 1, 0, 8, 8, -75109069731225600), (3, 1, 0, 16, 0, 58682333081584800), (3, 1, 8, 0, 8, -6043258484121600), (3, 1, 8, 8, 0, -6043258484121600), (3, 1, 16, 0, 0, -57930298125134400), (3, 9, 0, 0, 8, -39332209535677800), (3, 9, 0, 8, 0, -39332209535677800), (3, 9, 8, 0, 0, 190021326602713200), (3, 17, 0, 0, 0, -91512199902412800), (11, 1, 0, 0, 8, -16403130171187200), (11, 1, 0, 8, 0, -16403130171187200), (11, 1, 8, 0, 0, -92375522543001600), (11, 9, 0, 0, 0, 442021191981465600), (19, 1, 0, 0, 0, -439431224059699200), (4, 0, 0, 0, 16, -138833072139686400), (4, 0, 0, 8, 8, 233229487388940000), (4, 0, 0, 16, 0, -138833072139686400), (4, 0, 16, 0, 0, 138833072139686400), (4, 8, 8, 0, 0, -233229487388940000), (4, 16, 0, 0, 0, 138833072139686400), (12, 0, 0, 0, 8, 89785554621235200), (12, 0, 0, 8, 0, 89785554621235200), (12, 0, 8, 0, 0, -89785554621235200), (12, 8, 0, 0, 0, -89785554621235200)]
private def n6L4V_V3_1 : List N6L4Tag := [(16, 1, 1, 8, 8, -1), (16, 8, 8, 1, 1, 1)]
private def n6L4Vc_V3_1 : List N6L4Tag := [(16, 1, 1, 8, 8, -2)]
private def n6L4U_V3_1 : List N6L4Tag := [(0, 1, 1, 9, 9, 26502947224658688), (0, 9, 9, 1, 1, -26502947224658688), (8, 1, 1, 1, 9, -6496495063938768), (8, 1, 1, 9, 1, -6496495063938768), (8, 1, 9, 1, 1, 6496495063938768), (8, 9, 1, 1, 1, 6496495063938768), (1, 0, 1, 9, 9, -39754420836988032), (1, 8, 9, 1, 1, 39754420836988032), (9, 0, 1, 1, 9, 9744742595908152), (9, 0, 1, 9, 1, 9744742595908152), (9, 0, 9, 1, 1, -9744742595908152), (9, 8, 1, 1, 1, -17719903670503272), (17, 0, 1, 1, 1, 19856420733542400), (1, 1, 0, 9, 9, -39754420836988032), (1, 9, 8, 1, 1, 39754420836988032), (9, 1, 0, 1, 9, 9744742595908152), (9, 1, 0, 9, 1, 9744742595908152), (9, 1, 8, 1, 1, -17719903670503272), (9, 9, 0, 1, 1, -9744742595908152), (17, 1, 0, 1, 1, 19856420733542400), (1, 1, 1, 8, 9, -39754420836988032), (1, 9, 9, 0, 1, 39754420836988032), (9, 1, 1, 0, 9, 9744742595908152), (9, 1, 1, 8, 1, 17719903670503272), (9, 1, 9, 0, 1, -9744742595908152), (9, 9, 1, 0, 1, -9744742595908152), (17, 1, 1, 0, 1, -19856420733542400), (1, 1, 1, 9, 8, -39754420836988032), (1, 9, 9, 1, 0, 39754420836988032), (9, 1, 1, 1, 8, 17719903670503272), (9, 1, 1, 9, 0, 9744742595908152), (9, 1, 9, 1, 0, -9744742595908152), (9, 9, 1, 1, 0, -9744742595908152), (17, 1, 1, 1, 0, -19856420733542400), (2, 0, 0, 9, 9, 66257368061646720), (2, 8, 8, 1, 1, -73930281650052576), (10, 0, 0, 1, 9, -8633226405888000), (10, 0, 0, 9, 1, -8633226405888000), (10, 0, 8, 1, 1, 43286701645181624), (10, 8, 0, 1, 1, 43286701645181624), (18, 0, 0, 1, 1, -60432584841216000), (2, 0, 1, 8, 9, 66257368061646720), (2, 8, 9, 0, 1, -66257368061646720), (10, 0, 1, 0, 9, 3738103984936230), (10, 0, 1, 8, 1, -43553487541021038), (10, 0, 9, 0, 1, -3738103984936230), (10, 8, 1, 0, 1, 43553487541021038), (2, 0, 1, 9, 8, 66257368061646720), (2, 8, 9, 1, 0, -66257368061646720), (10, 0, 1, 1, 8, -43553487541021038), (10, 0, 1, 9, 0, 3738103984936230), (10, 0, 9, 1, 0, -3738103984936230), (10, 8, 1, 1, 0, 43553487541021038), (2, 1, 0, 8, 9, 66257368061646720), (2, 9, 8, 0, 1, -66257368061646720), (10, 1, 0, 0, 9, 3738103984936230), (10, 1, 0, 8, 1, -43553487541021038), (10, 1, 8, 0, 1, 43553487541021038), (10, 9, 0, 0, 1, -3738103984936230), (2, 1, 0, 9, 8, 66257368061646720), (2, 9, 8, 1, 0, -66257368061646720), (10, 1, 0, 1, 8, -43553487541021038), (10, 1, 0, 9, 0, 3738103984936230), (10, 1, 8, 1, 0, 43553487541021038), (10, 9, 0, 1, 0, -3738103984936230), (2, 1, 1, 8, 8, 73930281650052576), (2, 9, 9, 0, 0, -66257368061646720), (10, 1, 1, 0, 8, -43286701645181624), (10, 1, 1, 8, 0, -43286701645181624), (10, 1, 9, 0, 0, 8633226405888000), (10, 9, 1, 0, 0, 8633226405888000), (18, 1, 1, 0, 0, 60432584841216000), (3, 0, 0, 0, 17, 1888518276288000), (3, 0, 0, 8, 9, -172664528117760000), (3, 0, 0, 16, 1, 4245309583522840), (3, 0, 8, 0, 9, 23309711295897600), (3, 0, 8, 8, 1, -12086516968243200), (3, 0, 16, 0, 1, 3779604755599820), (3, 8, 0, 0, 9, 23309711295897600), (3, 8, 0, 8, 1, -12086516968243200), (3, 8, 8, 0, 1, 108778652714188800), (3, 16, 0, 0, 1, 3779604755599820), (11, 0, 0, 0, 9, -25899679217664000), (11, 0, 0, 8, 1, 86332264058880000), (11, 0, 8, 0, 1, -48346067872972800), (11, 8, 0, 0, 1, -48346067872972800), (19, 0, 0, 0, 1, 32806260342374400), (3, 0, 0, 1, 16, 4245309583522840), (3, 0, 0, 9, 8, -172664528117760000), (3, 0, 0, 17, 0, 1888518276288000), (3, 0, 8, 1, 8, -12086516968243200), (3, 0, 8, 9, 0, 23309711295897600), (3, 0, 16, 1, 0, 3779604755599820), (3, 8, 0, 1, 8, -12086516968243200), (3, 8, 0, 9, 0, 23309711295897600), (3, 8, 8, 1, 0, 108778652714188800), (3, 16, 0, 1, 0, 3779604755599820), (11, 0, 0, 1, 8, 86332264058880000), (11, 0, 0, 9, 0, -25899679217664000), (11, 0, 8, 1, 0, -48346067872972800), (11, 8, 0, 1, 0, -48346067872972800), (19, 0, 0, 1, 0, 32806260342374400), (3, 0, 1, 0, 16, -3779604755599820), (3, 0, 1, 8, 8, -108778652714188800), (3, 0, 1, 16, 0, -3779604755599820), (3, 0, 9, 0, 8, -23309711295897600), (3, 0, 9, 8, 0, -23309711295897600), (3, 0, 17, 0, 0, -1888518276288000), (3, 8, 1, 0, 8, 12086516968243200), (3, 8, 1, 8, 0, 12086516968243200), (3, 8, 9, 0, 0, 172664528117760000), (3, 16, 1, 0, 0, -4245309583522840), (11, 0, 1, 0, 8, 48346067872972800), (11, 0, 1, 8, 0, 48346067872972800), (11, 0, 9, 0, 0, 25899679217664000), (11, 8, 1, 0, 0, -86332264058880000), (19, 0, 1, 0, 0, -32806260342374400), (3, 1, 0, 0, 16, -3779604755599820), (3, 1, 0, 8, 8, -108778652714188800), (3, 1, 0, 16, 0, -3779604755599820), (3, 1, 8, 0, 8, 12086516968243200), (3, 1, 8, 8, 0, 12086516968243200), (3, 1, 16, 0, 0, -4245309583522840), (3, 9, 0, 0, 8, -23309711295897600), (3, 9, 0, 8, 0, -23309711295897600), (3, 9, 8, 0, 0, 172664528117760000), (3, 17, 0, 0, 0, -1888518276288000), (11, 1, 0, 0, 8, 48346067872972800), (11, 1, 0, 8, 0, 48346067872972800), (11, 1, 8, 0, 0, -86332264058880000), (11, 9, 0, 0, 0, 25899679217664000), (19, 1, 0, 0, 0, -32806260342374400), (4, 0, 0, 0, 16, 17266452811776000), (4, 0, 0, 8, 8, 291803052519014400), (4, 0, 0, 16, 0, 17266452811776000), (4, 0, 16, 0, 0, -17266452811776000), (4, 8, 8, 0, 0, -291803052519014400), (4, 16, 0, 0, 0, -17266452811776000), (12, 0, 0, 0, 8, -80289005574758400), (12, 0, 0, 8, 0, -80289005574758400), (12, 0, 8, 0, 0, 80289005574758400), (12, 8, 0, 0, 0, 80289005574758400)]
private def n6L4V_V3_2 : List N6L4Tag := [(32, 0, 0, 1, 1, -1), (32, 1, 1, 0, 0, 1)]
private def n6L4Vc_V3_2 : List N6L4Tag := [(32, 0, 0, 1, 1, -2)]
private def n6L4U_V3_2 : List N6L4Tag := [(0, 1, 1, 1, 17, -10036125696844800), (0, 1, 1, 9, 9, -139426606455091200), (0, 1, 1, 17, 1, -10036125696844800), (0, 1, 17, 1, 1, 10036125696844800), (0, 9, 9, 1, 1, 139426606455091200), (0, 17, 1, 1, 1, 10036125696844800), (8, 1, 1, 1, 9, -9189281218387200), (8, 1, 1, 9, 1, -9189281218387200), (8, 1, 9, 1, 1, 9189281218387200), (8, 9, 1, 1, 1, 9189281218387200), (1, 0, 1, 1, 17, 15054188545267200), (1, 0, 1, 9, 9, 209139909682636800), (1, 0, 1, 17, 1, 15054188545267200), (1, 0, 17, 1, 1, -15054188545267200), (1, 8, 9, 1, 1, -209139909682636800), (1, 16, 1, 1, 1, -15054188545267200), (9, 0, 1, 1, 9, 13783921827580800), (9, 0, 1, 9, 1, 13783921827580800), (9, 0, 9, 1, 1, -13783921827580800), (9, 8, 1, 1, 1, 25036356577075200), (17, 0, 1, 1, 1, -123958742477875200), (1, 1, 0, 1, 17, 15054188545267200), (1, 1, 0, 9, 9, 209139909682636800), (1, 1, 0, 17, 1, 15054188545267200), (1, 1, 16, 1, 1, -15054188545267200), (1, 9, 8, 1, 1, -209139909682636800), (1, 17, 0, 1, 1, -15054188545267200), (9, 1, 0, 1, 9, 13783921827580800), (9, 1, 0, 9, 1, 13783921827580800), (9, 1, 8, 1, 1, 25036356577075200), (9, 9, 0, 1, 1, -13783921827580800), (17, 1, 0, 1, 1, -123958742477875200), (1, 1, 1, 0, 17, 15054188545267200), (1, 1, 1, 8, 9, 209139909682636800), (1, 1, 1, 16, 1, 15054188545267200), (1, 1, 17, 0, 1, -15054188545267200), (1, 9, 9, 0, 1, -209139909682636800), (1, 17, 1, 0, 1, -15054188545267200), (9, 1, 1, 0, 9, 13783921827580800), (9, 1, 1, 8, 1, -25036356577075200), (9, 1, 9, 0, 1, -13783921827580800), (9, 9, 1, 0, 1, -13783921827580800), (17, 1, 1, 0, 1, 123958742477875200), (1, 1, 1, 1, 16, 15054188545267200), (1, 1, 1, 9, 8, 209139909682636800), (1, 1, 1, 17, 0, 15054188545267200), (1, 1, 17, 1, 0, -15054188545267200), (1, 9, 9, 1, 0, -209139909682636800), (1, 17, 1, 1, 0, -15054188545267200), (9, 1, 1, 1, 8, -25036356577075200), (9, 1, 1, 9, 0, 13783921827580800), (9, 1, 9, 1, 0, -13783921827580800), (9, 9, 1, 1, 0, -13783921827580800), (17, 1, 1, 1, 0, 123958742477875200), (2, 0, 0, 1, 17, -25090314242112000), (2, 0, 0, 9, 9, -348566516137728000), (2, 0, 0, 17, 1, -25090314242112000), (2, 0, 16, 1, 1, 25090314242112000), (2, 8, 8, 1, 1, 291803052519014400), (2, 16, 0, 1, 1, 25090314242112000), (10, 0, 0, 1, 9, -56115971638272000), (10, 0, 0, 9, 1, -56115971638272000), (10, 0, 8, 1, 1, -33669582982963200), (10, 8, 0, 1, 1, -33669582982963200), (18, 0, 0, 1, 1, 233229487388940000), (2, 0, 1, 0, 17, -25090314242112000), (2, 0, 1, 8, 9, -348566516137728000), (2, 0, 1, 16, 1, -25090314242112000), (2, 0, 17, 0, 1, 25090314242112000), (2, 8, 9, 0, 1, 348566516137728000), (2, 16, 1, 0, 1, 25090314242112000), (10, 0, 1, 0, 9, -60432584841216000), (10, 0, 1, 8, 1, 99282103667712000), (10, 0, 9, 0, 1, 60432584841216000), (10, 8, 1, 0, 1, -99282103667712000), (2, 0, 1, 1, 16, -25090314242112000), (2, 0, 1, 9, 8, -348566516137728000), (2, 0, 1, 17, 0, -25090314242112000), (2, 0, 17, 1, 0, 25090314242112000), (2, 8, 9, 1, 0, 348566516137728000), (2, 16, 1, 1, 0, 25090314242112000), (10, 0, 1, 1, 8, 99282103667712000), (10, 0, 1, 9, 0, -60432584841216000), (10, 0, 9, 1, 0, 60432584841216000), (10, 8, 1, 1, 0, -99282103667712000), (2, 1, 0, 0, 17, -25090314242112000), (2, 1, 0, 8, 9, -348566516137728000), (2, 1, 0, 16, 1, -25090314242112000), (2, 1, 16, 0, 1, 25090314242112000), (2, 9, 8, 0, 1, 348566516137728000), (2, 17, 0, 0, 1, 25090314242112000), (10, 1, 0, 0, 9, -60432584841216000), (10, 1, 0, 8, 1, 99282103667712000), (10, 1, 8, 0, 1, -99282103667712000), (10, 9, 0, 0, 1, 60432584841216000), (2, 1, 0, 1, 16, -25090314242112000), (2, 1, 0, 9, 8, -348566516137728000), (2, 1, 0, 17, 0, -25090314242112000), (2, 1, 16, 1, 0, 25090314242112000), (2, 9, 8, 1, 0, 348566516137728000), (2, 17, 0, 1, 0, 25090314242112000), (10, 1, 0, 1, 8, 99282103667712000), (10, 1, 0, 9, 0, -60432584841216000), (10, 1, 8, 1, 0, -99282103667712000), (10, 9, 0, 1, 0, 60432584841216000), (2, 1, 1, 0, 16, -25090314242112000), (2, 1, 1, 8, 8, -291803052519014400), (2, 1, 1, 16, 0, -25090314242112000), (2, 1, 17, 0, 0, 25090314242112000), (2, 9, 9, 0, 0, 348566516137728000), (2, 17, 1, 0, 0, 25090314242112000), (10, 1, 1, 0, 8, 33669582982963200), (10, 1, 1, 8, 0, 33669582982963200), (10, 1, 9, 0, 0, 56115971638272000), (10, 9, 1, 0, 0, 56115971638272000), (18, 1, 1, 0, 0, -233229487388940000), (3, 0, 0, 0, 17, 18993098092953600), (3, 0, 0, 8, 9, 803753378388172800), (3, 0, 0, 16, 1, 32806260342374400), (3, 0, 8, 0, 9, -31079615061196800), (3, 0, 8, 8, 1, 75972392371814400), (3, 0, 16, 0, 1, -66475843325337600), (3, 8, 0, 0, 9, -31079615061196800), (3, 8, 0, 8, 1, 75972392371814400), (3, 8, 8, 0, 1, -582742782397440000), (3, 16, 0, 0, 1, -66475843325337600), (11, 0, 0, 0, 9, 163167979071283200), (11, 0, 0, 8, 1, -264176728020172800), (11, 0, 8, 0, 1, 48346067872972800), (11, 8, 0, 0, 1, 48346067872972800), (19, 0, 0, 0, 1, -68202488606515200), (3, 0, 0, 1, 16, 32806260342374400), (3, 0, 0, 9, 8, 803753378388172800), (3, 0, 0, 17, 0, 18993098092953600), (3, 0, 8, 1, 8, 75972392371814400), (3, 0, 8, 9, 0, -31079615061196800), (3, 0, 16, 1, 0, -66475843325337600), (3, 8, 0, 1, 8, 75972392371814400), (3, 8, 0, 9, 0, -31079615061196800), (3, 8, 8, 1, 0, -582742782397440000), (3, 16, 0, 1, 0, -66475843325337600), (11, 0, 0, 1, 8, -264176728020172800), (11, 0, 0, 9, 0, 163167979071283200), (11, 0, 8, 1, 0, 48346067872972800), (11, 8, 0, 1, 0, 48346067872972800), (19, 0, 0, 1, 0, -68202488606515200), (3, 0, 1, 0, 16, 66475843325337600), (3, 0, 1, 8, 8, 582742782397440000), (3, 0, 1, 16, 0, 66475843325337600), (3, 0, 9, 0, 8, 31079615061196800), (3, 0, 9, 8, 0, 31079615061196800), (3, 0, 17, 0, 0, -18993098092953600), (3, 8, 1, 0, 8, -75972392371814400), (3, 8, 1, 8, 0, -75972392371814400), (3, 8, 9, 0, 0, -803753378388172800), (3, 16, 1, 0, 0, -32806260342374400), (11, 0, 1, 0, 8, -48346067872972800), (11, 0, 1, 8, 0, -48346067872972800), (11, 0, 9, 0, 0, -163167979071283200), (11, 8, 1, 0, 0, 264176728020172800), (19, 0, 1, 0, 0, 68202488606515200), (3, 1, 0, 0, 16, 66475843325337600), (3, 1, 0, 8, 8, 582742782397440000), (3, 1, 0, 16, 0, 66475843325337600), (3, 1, 8, 0, 8, -75972392371814400), (3, 1, 8, 8, 0, -75972392371814400), (3, 1, 16, 0, 0, -32806260342374400), (3, 9, 0, 0, 8, 31079615061196800), (3, 9, 0, 8, 0, 31079615061196800), (3, 9, 8, 0, 0, -803753378388172800), (3, 17, 0, 0, 0, -18993098092953600), (11, 1, 0, 0, 8, -48346067872972800), (11, 1, 0, 8, 0, -48346067872972800), (11, 1, 8, 0, 0, 264176728020172800), (11, 9, 0, 0, 0, -163167979071283200), (19, 1, 0, 0, 0, 68202488606515200), (4, 0, 0, 0, 16, -185614367726592000), (4, 0, 0, 8, 8, -1541894236091596800), (4, 0, 0, 16, 0, -185614367726592000), (4, 0, 16, 0, 0, 185614367726592000), (4, 8, 8, 0, 0, 1541894236091596800), (4, 16, 0, 0, 0, 185614367726592000), (12, 0, 0, 0, 8, 397128414670848000), (12, 0, 0, 8, 0, 397128414670848000), (12, 0, 8, 0, 0, -397128414670848000), (12, 8, 0, 0, 0, -397128414670848000)]
private def n6L4V_V3_3 : List N6L4Tag := [(10, 0, 8, 8, 8, -1), (10, 8, 0, 8, 8, -1), (10, 8, 8, 0, 8, 1), (10, 8, 8, 8, 0, 1)]
private def n6L4Vc_V3_3 : List N6L4Tag := [(10, 0, 8, 8, 8, -4)]
private def n6L4U_V3_3 : List N6L4Tag := [(0, 1, 1, 1, 17, 8147607420556800), (0, 1, 1, 9, 9, -12226061468013120), (0, 1, 1, 17, 1, 8147607420556800), (0, 1, 17, 1, 1, -8147607420556800), (0, 9, 9, 1, 1, 12226061468013120), (0, 17, 1, 1, 1, -8147607420556800), (8, 1, 1, 1, 9, -43534217525755488), (8, 1, 1, 9, 1, -43534217525755488), (8, 1, 9, 1, 1, 43534217525755488), (8, 9, 1, 1, 1, 43534217525755488), (1, 0, 1, 1, 17, -12221411130835200), (1, 0, 1, 9, 9, 18339092202019680), (1, 0, 1, 17, 1, -12221411130835200), (1, 0, 17, 1, 1, 12221411130835200), (1, 8, 9, 1, 1, -18339092202019680), (1, 16, 1, 1, 1, 12221411130835200), (9, 0, 1, 1, 9, 65301326288633232), (9, 0, 1, 9, 1, 65301326288633232), (9, 0, 9, 1, 1, -65301326288633232), (9, 8, 1, 1, 1, 3884951882649600), (17, 0, 1, 1, 1, -314681102494617600), (1, 1, 0, 1, 17, -12221411130835200), (1, 1, 0, 9, 9, 18339092202019680), (1, 1, 0, 17, 1, -12221411130835200), (1, 1, 16, 1, 1, 12221411130835200), (1, 9, 8, 1, 1, -18339092202019680), (1, 17, 0, 1, 1, 12221411130835200), (9, 1, 0, 1, 9, 65301326288633232), (9, 1, 0, 9, 1, 65301326288633232), (9, 1, 8, 1, 1, 3884951882649600), (9, 9, 0, 1, 1, -65301326288633232), (17, 1, 0, 1, 1, -314681102494617600), (1, 1, 1, 0, 17, -12221411130835200), (1, 1, 1, 8, 9, 18339092202019680), (1, 1, 1, 16, 1, -12221411130835200), (1, 1, 17, 0, 1, 12221411130835200), (1, 9, 9, 0, 1, -18339092202019680), (1, 17, 1, 0, 1, 12221411130835200), (9, 1, 1, 0, 9, 65301326288633232), (9, 1, 1, 8, 1, -3884951882649600), (9, 1, 9, 0, 1, -65301326288633232), (9, 9, 1, 0, 1, -65301326288633232), (17, 1, 1, 0, 1, 314681102494617600), (1, 1, 1, 1, 16, -12221411130835200), (1, 1, 1, 9, 8, 18339092202019680), (1, 1, 1, 17, 0, -12221411130835200), (1, 1, 17, 1, 0, 12221411130835200), (1, 9, 9, 1, 0, -18339092202019680), (1, 17, 1, 1, 0, 12221411130835200), (9, 1, 1, 1, 8, -3884951882649600), (9, 1, 1, 9, 0, 65301326288633232), (9, 1, 9, 1, 0, -65301326288633232), (9, 9, 1, 1, 0, -65301326288633232), (17, 1, 1, 1, 0, 314681102494617600), (2, 0, 0, 1, 17, 20369018551392000), (2, 0, 0, 9, 9, -30565153670032800), (2, 0, 0, 17, 1, 20369018551392000), (2, 0, 16, 1, 1, -20369018551392000), (2, 8, 8, 1, 1, 19856420733542400), (2, 16, 0, 1, 1, -20369018551392000), (10, 0, 0, 1, 9, -135109993252147200), (10, 0, 0, 9, 1, -135109993252147200), (10, 0, 8, 1, 1, 43166132029440000), (10, 8, 0, 1, 1, 43166132029440000), (18, 0, 0, 1, 1, 492093905135616000), (2, 0, 1, 0, 17, 20369018551392000), (2, 0, 1, 8, 9, -30565153670032800), (2, 0, 1, 16, 1, 20369018551392000), (2, 0, 17, 0, 1, -20369018551392000), (2, 8, 9, 0, 1, 30565153670032800), (2, 16, 1, 0, 1, -20369018551392000), (10, 0, 1, 0, 9, -115685233838899200), (10, 0, 1, 8, 1, -4316613202944000), (10, 0, 9, 0, 1, 115685233838899200), (10, 8, 1, 0, 1, 4316613202944000), (2, 0, 1, 1, 16, 20369018551392000), (2, 0, 1, 9, 8, -30565153670032800), (2, 0, 1, 17, 0, 20369018551392000), (2, 0, 17, 1, 0, -20369018551392000), (2, 8, 9, 1, 0, 30565153670032800), (2, 16, 1, 1, 0, -20369018551392000), (10, 0, 1, 1, 8, -4316613202944000), (10, 0, 1, 9, 0, -115685233838899200), (10, 0, 9, 1, 0, 115685233838899200), (10, 8, 1, 1, 0, 4316613202944000), (2, 1, 0, 0, 17, 20369018551392000), (2, 1, 0, 8, 9, -30565153670032800), (2, 1, 0, 16, 1, 20369018551392000), (2, 1, 16, 0, 1, -20369018551392000), (2, 9, 8, 0, 1, 30565153670032800), (2, 17, 0, 0, 1, -20369018551392000), (10, 1, 0, 0, 9, -115685233838899200), (10, 1, 0, 8, 1, -4316613202944000), (10, 1, 8, 0, 1, 4316613202944000), (10, 9, 0, 0, 1, 115685233838899200), (2, 1, 0, 1, 16, 20369018551392000), (2, 1, 0, 9, 8, -30565153670032800), (2, 1, 0, 17, 0, 20369018551392000), (2, 1, 16, 1, 0, -20369018551392000), (2, 9, 8, 1, 0, 30565153670032800), (2, 17, 0, 1, 0, -20369018551392000), (10, 1, 0, 1, 8, -4316613202944000), (10, 1, 0, 9, 0, -115685233838899200), (10, 1, 8, 1, 0, 4316613202944000), (10, 9, 0, 1, 0, 115685233838899200), (2, 1, 1, 0, 16, 20369018551392000), (2, 1, 1, 8, 8, -19856420733542400), (2, 1, 1, 16, 0, 20369018551392000), (2, 1, 17, 0, 0, -20369018551392000), (2, 9, 9, 0, 0, 30565153670032800), (2, 17, 1, 0, 0, -20369018551392000), (10, 1, 1, 0, 8, -43166132029440000), (10, 1, 1, 8, 0, -43166132029440000), (10, 1, 9, 0, 0, 135109993252147200), (10, 9, 1, 0, 0, 135109993252147200), (18, 1, 1, 0, 0, -492093905135616000), (3, 0, 0, 0, 17, -69173726577177600), (3, 0, 0, 8, 9, 120136741204435200), (3, 0, 0, 16, 1, -58732918392556800), (3, 0, 8, 0, 9, -9332979859375200), (3, 0, 8, 8, 1, 3694969260360000), (3, 0, 16, 0, 1, 58975727885222400), (3, 8, 0, 0, 9, -9332979859375200), (3, 8, 0, 8, 1, 3694969260360000), (3, 8, 8, 0, 1, -37714146271401600), (3, 16, 0, 0, 1, 58975727885222400), (11, 0, 0, 0, 9, 262881744059289600), (11, 0, 0, 8, 1, -31079615061196800), (11, 0, 8, 0, 1, -74245747090636800), (11, 8, 0, 0, 1, -74245747090636800), (19, 0, 0, 0, 1, -195974239413657600), (3, 0, 0, 1, 16, -58732918392556800), (3, 0, 0, 9, 8, 120136741204435200), (3, 0, 0, 17, 0, -69173726577177600), (3, 0, 8, 1, 8, 3694969260360000), (3, 0, 8, 9, 0, -9332979859375200), (3, 0, 16, 1, 0, 58975727885222400), (3, 8, 0, 1, 8, 3694969260360000), (3, 8, 0, 9, 0, -9332979859375200), (3, 8, 8, 1, 0, -37714146271401600), (3, 16, 0, 1, 0, 58975727885222400), (11, 0, 0, 1, 8, -31079615061196800), (11, 0, 0, 9, 0, 262881744059289600), (11, 0, 8, 1, 0, -74245747090636800), (11, 8, 0, 1, 0, -74245747090636800), (19, 0, 0, 1, 0, -195974239413657600), (3, 0, 1, 0, 16, -58975727885222400), (3, 0, 1, 8, 8, 37714146271401600), (3, 0, 1, 16, 0, -58975727885222400), (3, 0, 9, 0, 8, 9332979859375200), (3, 0, 9, 8, 0, 9332979859375200), (3, 0, 17, 0, 0, 69173726577177600), (3, 8, 1, 0, 8, -3694969260360000), (3, 8, 1, 8, 0, -3694969260360000), (3, 8, 9, 0, 0, -120136741204435200), (3, 16, 1, 0, 0, 58732918392556800), (11, 0, 1, 0, 8, 74245747090636800), (11, 0, 1, 8, 0, 74245747090636800), (11, 0, 9, 0, 0, -262881744059289600), (11, 8, 1, 0, 0, 31079615061196800), (19, 0, 1, 0, 0, 195974239413657600), (3, 1, 0, 0, 16, -58975727885222400), (3, 1, 0, 8, 8, 37714146271401600), (3, 1, 0, 16, 0, -58975727885222400), (3, 1, 8, 0, 8, -3694969260360000), (3, 1, 8, 8, 0, -3694969260360000), (3, 1, 16, 0, 0, 58732918392556800), (3, 9, 0, 0, 8, 9332979859375200), (3, 9, 0, 8, 0, 9332979859375200), (3, 9, 8, 0, 0, -120136741204435200), (3, 17, 0, 0, 0, 69173726577177600), (11, 1, 0, 0, 8, 74245747090636800), (11, 1, 0, 8, 0, 74245747090636800), (11, 1, 8, 0, 0, 31079615061196800), (11, 9, 0, 0, 0, -262881744059289600), (19, 1, 0, 0, 0, 195974239413657600), (4, 0, 0, 0, 16, 139642437115238400), (4, 0, 0, 8, 8, -123958742477875200), (4, 0, 0, 16, 0, 139642437115238400), (4, 0, 16, 0, 0, -139642437115238400), (4, 8, 8, 0, 0, 123958742477875200), (4, 16, 0, 0, 0, -139642437115238400), (12, 0, 0, 0, 8, -126476766846259200), (12, 0, 0, 8, 0, -126476766846259200), (12, 0, 8, 0, 0, 126476766846259200), (12, 8, 0, 0, 0, 126476766846259200)]
private def n6L4V_V3_4 : List N6L4Tag := [(9, 1, 8, 8, 8, -1), (9, 8, 1, 8, 8, -1), (9, 8, 8, 1, 8, 1), (9, 8, 8, 8, 1, 1)]
private def n6L4Vc_V3_4 : List N6L4Tag := [(9, 1, 8, 8, 8, -4)]
private def n6L4U_V3_4 : List N6L4Tag := [(0, 1, 1, 1, 17, -3291417567244800), (0, 1, 1, 9, 9, 4065619292044800), (0, 1, 1, 17, 1, -3291417567244800), (0, 1, 17, 1, 1, 3291417567244800), (0, 9, 9, 1, 1, -4065619292044800), (0, 17, 1, 1, 1, 3291417567244800), (8, 1, 1, 1, 9, -13278771360082592), (8, 1, 1, 9, 1, -13278771360082592), (8, 1, 9, 1, 1, 13278771360082592), (8, 9, 1, 1, 1, 13278771360082592), (1, 0, 1, 1, 17, 4937126350867200), (1, 0, 1, 9, 9, -6098428938067200), (1, 0, 1, 17, 1, 4937126350867200), (1, 0, 17, 1, 1, -4937126350867200), (1, 8, 9, 1, 1, 6098428938067200), (1, 16, 1, 1, 1, -4937126350867200), (9, 0, 1, 1, 9, 19918157040123888), (9, 0, 1, 9, 1, 19918157040123888), (9, 0, 9, 1, 1, -19918157040123888), (9, 8, 1, 1, 1, -26763001858252800), (17, 0, 1, 1, 1, 3884951882649600), (1, 1, 0, 1, 17, 4937126350867200), (1, 1, 0, 9, 9, -6098428938067200), (1, 1, 0, 17, 1, 4937126350867200), (1, 1, 16, 1, 1, -4937126350867200), (1, 9, 8, 1, 1, 6098428938067200), (1, 17, 0, 1, 1, -4937126350867200), (9, 1, 0, 1, 9, 19918157040123888), (9, 1, 0, 9, 1, 19918157040123888), (9, 1, 8, 1, 1, -26763001858252800), (9, 9, 0, 1, 1, -19918157040123888), (17, 1, 0, 1, 1, 3884951882649600), (1, 1, 1, 0, 17, 4937126350867200), (1, 1, 1, 8, 9, -6098428938067200), (1, 1, 1, 16, 1, 4937126350867200), (1, 1, 17, 0, 1, -4937126350867200), (1, 9, 9, 0, 1, 6098428938067200), (1, 17, 1, 0, 1, -4937126350867200), (9, 1, 1, 0, 9, 19918157040123888), (9, 1, 1, 8, 1, 26763001858252800), (9, 1, 9, 0, 1, -19918157040123888), (9, 9, 1, 0, 1, -19918157040123888), (17, 1, 1, 0, 1, -3884951882649600), (1, 1, 1, 1, 16, 4937126350867200), (1, 1, 1, 9, 8, -6098428938067200), (1, 1, 1, 17, 0, 4937126350867200), (1, 1, 17, 1, 0, -4937126350867200), (1, 9, 9, 1, 0, 6098428938067200), (1, 17, 1, 1, 0, -4937126350867200), (9, 1, 1, 1, 8, 26763001858252800), (9, 1, 1, 9, 0, 19918157040123888), (9, 1, 9, 1, 0, -19918157040123888), (9, 9, 1, 1, 0, -19918157040123888), (17, 1, 1, 1, 0, -3884951882649600), (2, 0, 0, 1, 17, -8228543918112000), (2, 0, 0, 9, 9, 10164048230112000), (2, 0, 0, 17, 1, -8228543918112000), (2, 0, 16, 1, 1, 8228543918112000), (2, 8, 8, 1, 1, -17719903670503272), (2, 16, 0, 1, 1, 8228543918112000), (10, 0, 0, 1, 9, -27626324498841600), (10, 0, 0, 9, 1, -27626324498841600), (10, 0, 8, 1, 1, 44029454670028800), (10, 8, 0, 1, 1, 44029454670028800), (18, 0, 0, 1, 1, -17266452811776000), (2, 0, 1, 0, 17, -8228543918112000), (2, 0, 1, 8, 9, 10164048230112000), (2, 0, 1, 16, 1, -8228543918112000), (2, 0, 17, 0, 1, 8228543918112000), (2, 8, 9, 0, 1, -10164048230112000), (2, 16, 1, 0, 1, 8228543918112000), (10, 0, 1, 0, 9, -18561436772659200), (10, 0, 1, 8, 1, -40144502787379200), (10, 0, 9, 0, 1, 18561436772659200), (10, 8, 1, 0, 1, 40144502787379200), (2, 0, 1, 1, 16, -8228543918112000), (2, 0, 1, 9, 8, 10164048230112000), (2, 0, 1, 17, 0, -8228543918112000), (2, 0, 17, 1, 0, 8228543918112000), (2, 8, 9, 1, 0, -10164048230112000), (2, 16, 1, 1, 0, 8228543918112000), (10, 0, 1, 1, 8, -40144502787379200), (10, 0, 1, 9, 0, -18561436772659200), (10, 0, 9, 1, 0, 18561436772659200), (10, 8, 1, 1, 0, 40144502787379200), (2, 1, 0, 0, 17, -8228543918112000), (2, 1, 0, 8, 9, 10164048230112000), (2, 1, 0, 16, 1, -8228543918112000), (2, 1, 16, 0, 1, 8228543918112000), (2, 9, 8, 0, 1, -10164048230112000), (2, 17, 0, 0, 1, 8228543918112000), (10, 1, 0, 0, 9, -18561436772659200), (10, 1, 0, 8, 1, -40144502787379200), (10, 1, 8, 0, 1, 40144502787379200), (10, 9, 0, 0, 1, 18561436772659200), (2, 1, 0, 1, 16, -8228543918112000), (2, 1, 0, 9, 8, 10164048230112000), (2, 1, 0, 17, 0, -8228543918112000), (2, 1, 16, 1, 0, 8228543918112000), (2, 9, 8, 1, 0, -10164048230112000), (2, 17, 0, 1, 0, 8228543918112000), (10, 1, 0, 1, 8, -40144502787379200), (10, 1, 0, 9, 0, -18561436772659200), (10, 1, 8, 1, 0, 40144502787379200), (10, 9, 0, 1, 0, 18561436772659200), (2, 1, 1, 0, 16, -8228543918112000), (2, 1, 1, 8, 8, 17719903670503272), (2, 1, 1, 16, 0, -8228543918112000), (2, 1, 17, 0, 0, 8228543918112000), (2, 9, 9, 0, 0, -10164048230112000), (2, 17, 1, 0, 0, 8228543918112000), (10, 1, 1, 0, 8, -44029454670028800), (10, 1, 1, 8, 0, -44029454670028800), (10, 1, 9, 0, 0, 27626324498841600), (10, 9, 1, 0, 0, 27626324498841600), (18, 1, 1, 0, 0, 17266452811776000), (3, 0, 0, 0, 17, 4107527250926400), (3, 0, 0, 8, 9, -57247099151387040), (3, 0, 0, 16, 1, 21395900364123600), (3, 0, 8, 0, 9, 28693792016961120), (3, 0, 8, 8, 1, -907063343978400), (3, 0, 16, 0, 1, -15085382820366600), (3, 8, 0, 0, 9, 28693792016961120), (3, 8, 0, 8, 1, -907063343978400), (3, 8, 8, 0, 1, 954176401432800), (3, 16, 0, 0, 1, -15085382820366600), (11, 0, 0, 0, 9, 11223194327654400), (11, 0, 0, 8, 1, 64317536723865600), (11, 0, 8, 0, 1, -48777729193267200), (11, 8, 0, 0, 1, -48777729193267200), (19, 0, 0, 0, 1, 12949839608832000), (3, 0, 0, 1, 16, 21395900364123600), (3, 0, 0, 9, 8, -57247099151387040), (3, 0, 0, 17, 0, 4107527250926400), (3, 0, 8, 1, 8, -907063343978400), (3, 0, 8, 9, 0, 28693792016961120), (3, 0, 16, 1, 0, -15085382820366600), (3, 8, 0, 1, 8, -907063343978400), (3, 8, 0, 9, 0, 28693792016961120), (3, 8, 8, 1, 0, 954176401432800), (3, 16, 0, 1, 0, -15085382820366600), (11, 0, 0, 1, 8, 64317536723865600), (11, 0, 0, 9, 0, 11223194327654400), (11, 0, 8, 1, 0, -48777729193267200), (11, 8, 0, 1, 0, -48777729193267200), (19, 0, 0, 1, 0, 12949839608832000), (3, 0, 1, 0, 16, 15085382820366600), (3, 0, 1, 8, 8, -954176401432800), (3, 0, 1, 16, 0, 15085382820366600), (3, 0, 9, 0, 8, -28693792016961120), (3, 0, 9, 8, 0, -28693792016961120), (3, 0, 17, 0, 0, -4107527250926400), (3, 8, 1, 0, 8, 907063343978400), (3, 8, 1, 8, 0, 907063343978400), (3, 8, 9, 0, 0, 57247099151387040), (3, 16, 1, 0, 0, -21395900364123600), (11, 0, 1, 0, 8, 48777729193267200), (11, 0, 1, 8, 0, 48777729193267200), (11, 0, 9, 0, 0, -11223194327654400), (11, 8, 1, 0, 0, -64317536723865600), (19, 0, 1, 0, 0, -12949839608832000), (3, 1, 0, 0, 16, 15085382820366600), (3, 1, 0, 8, 8, -954176401432800), (3, 1, 0, 16, 0, 15085382820366600), (3, 1, 8, 0, 8, 907063343978400), (3, 1, 8, 8, 0, 907063343978400), (3, 1, 16, 0, 0, -21395900364123600), (3, 9, 0, 0, 8, -28693792016961120), (3, 9, 0, 8, 0, -28693792016961120), (3, 9, 8, 0, 0, 57247099151387040), (3, 17, 0, 0, 0, -4107527250926400), (11, 1, 0, 0, 8, 48777729193267200), (11, 1, 0, 8, 0, 48777729193267200), (11, 1, 8, 0, 0, -64317536723865600), (11, 9, 0, 0, 0, -11223194327654400), (19, 1, 0, 0, 0, -12949839608832000), (4, 0, 0, 0, 16, -33669582982963200), (4, 0, 0, 8, 8, 25036356577075200), (4, 0, 0, 16, 0, -33669582982963200), (4, 0, 16, 0, 0, 33669582982963200), (4, 8, 8, 0, 0, -25036356577075200), (4, 16, 0, 0, 0, 33669582982963200), (12, 0, 0, 0, 8, 6043258484121600), (12, 0, 0, 8, 0, 6043258484121600), (12, 0, 8, 0, 0, -6043258484121600), (12, 8, 0, 0, 0, -6043258484121600)]
private def n6L4V_V3_5 : List N6L4Tag := [(17, 0, 0, 8, 9, -1), (17, 0, 0, 9, 8, -1), (17, 8, 9, 0, 0, 1), (17, 9, 8, 0, 0, 1)]
private def n6L4Vc_V3_5 : List N6L4Tag := [(17, 0, 0, 8, 9, -4)]
private def n6L4U_V3_5 : List N6L4Tag := [(0, 1, 1, 1, 17, 2347158429100800), (0, 1, 1, 9, 9, -5287851173606400), (0, 1, 1, 17, 1, 2347158429100800), (0, 1, 17, 1, 1, -2347158429100800), (0, 9, 9, 1, 1, 5287851173606400), (0, 17, 1, 1, 1, -2347158429100800), (8, 1, 1, 1, 9, -41184538878554400), (8, 1, 1, 9, 1, -41184538878554400), (8, 1, 9, 1, 1, 41184538878554400), (8, 9, 1, 1, 1, 41184538878554400), (1, 0, 1, 1, 17, -3520737643651200), (1, 0, 1, 9, 9, 7931776760409600), (1, 0, 1, 17, 1, -3520737643651200), (1, 0, 17, 1, 1, 3520737643651200), (1, 8, 9, 1, 1, -7931776760409600), (1, 16, 1, 1, 1, 3520737643651200), (9, 0, 1, 1, 9, 61776808317831600), (9, 0, 1, 9, 1, 61776808317831600), (9, 0, 9, 1, 1, -61776808317831600), (9, 8, 1, 1, 1, -27626324498841600), (17, 0, 1, 1, 1, -135109993252147200), (1, 1, 0, 1, 17, -3520737643651200), (1, 1, 0, 9, 9, 7931776760409600), (1, 1, 0, 17, 1, -3520737643651200), (1, 1, 16, 1, 1, 3520737643651200), (1, 9, 8, 1, 1, -7931776760409600), (1, 17, 0, 1, 1, 3520737643651200), (9, 1, 0, 1, 9, 61776808317831600), (9, 1, 0, 9, 1, 61776808317831600), (9, 1, 8, 1, 1, -27626324498841600), (9, 9, 0, 1, 1, -61776808317831600), (17, 1, 0, 1, 1, -135109993252147200), (1, 1, 1, 0, 17, -3520737643651200), (1, 1, 1, 8, 9, 7931776760409600), (1, 1, 1, 16, 1, -3520737643651200), (1, 1, 17, 0, 1, 3520737643651200), (1, 9, 9, 0, 1, -7931776760409600), (1, 17, 1, 0, 1, 3520737643651200), (9, 1, 1, 0, 9, 61776808317831600), (9, 1, 1, 8, 1, 27626324498841600), (9, 1, 9, 0, 1, -61776808317831600), (9, 9, 1, 0, 1, -61776808317831600), (17, 1, 1, 0, 1, 135109993252147200), (1, 1, 1, 1, 16, -3520737643651200), (1, 1, 1, 9, 8, 7931776760409600), (1, 1, 1, 17, 0, -3520737643651200), (1, 1, 17, 1, 0, 3520737643651200), (1, 9, 9, 1, 0, -7931776760409600), (1, 17, 1, 1, 0, 3520737643651200), (9, 1, 1, 1, 8, 27626324498841600), (9, 1, 1, 9, 0, 61776808317831600), (9, 1, 9, 1, 0, -61776808317831600), (9, 9, 1, 1, 0, -61776808317831600), (17, 1, 1, 1, 0, 135109993252147200), (2, 0, 0, 1, 17, 5867896072752000), (2, 0, 0, 9, 9, -13219627934016000), (2, 0, 0, 17, 1, 5867896072752000), (2, 0, 16, 1, 1, -5867896072752000), (2, 8, 8, 1, 1, -8633226405888000), (2, 16, 0, 1, 1, -5867896072752000), (10, 0, 0, 1, 9, -116980217799782400), (10, 0, 0, 9, 1, -116980217799782400), (10, 0, 8, 1, 1, 87627248019763200), (10, 8, 0, 1, 1, 87627248019763200), (18, 0, 0, 1, 1, 183887722445414400), (2, 0, 1, 0, 17, 5867896072752000), (2, 0, 1, 8, 9, -13219627934016000), (2, 0, 1, 16, 1, 5867896072752000), (2, 0, 17, 0, 1, -5867896072752000), (2, 8, 9, 0, 1, 13219627934016000), (2, 16, 1, 0, 1, -5867896072752000), (10, 0, 1, 0, 9, -85900602738585600), (10, 0, 1, 8, 1, -57842616919449600), (10, 0, 9, 0, 1, 85900602738585600), (10, 8, 1, 0, 1, 57842616919449600), (2, 0, 1, 1, 16, 5867896072752000), (2, 0, 1, 9, 8, -13219627934016000), (2, 0, 1, 17, 0, 5867896072752000), (2, 0, 17, 1, 0, -5867896072752000), (2, 8, 9, 1, 0, 13219627934016000), (2, 16, 1, 1, 0, -5867896072752000), (10, 0, 1, 1, 8, -57842616919449600), (10, 0, 1, 9, 0, -85900602738585600), (10, 0, 9, 1, 0, 85900602738585600), (10, 8, 1, 1, 0, 57842616919449600), (2, 1, 0, 0, 17, 5867896072752000), (2, 1, 0, 8, 9, -13219627934016000), (2, 1, 0, 16, 1, 5867896072752000), (2, 1, 16, 0, 1, -5867896072752000), (2, 9, 8, 0, 1, 13219627934016000), (2, 17, 0, 0, 1, -5867896072752000), (10, 1, 0, 0, 9, -85900602738585600), (10, 1, 0, 8, 1, -57842616919449600), (10, 1, 8, 0, 1, 57842616919449600), (10, 9, 0, 0, 1, 85900602738585600), (2, 1, 0, 1, 16, 5867896072752000), (2, 1, 0, 9, 8, -13219627934016000), (2, 1, 0, 17, 0, 5867896072752000), (2, 1, 16, 1, 0, -5867896072752000), (2, 9, 8, 1, 0, 13219627934016000), (2, 17, 0, 1, 0, -5867896072752000), (10, 1, 0, 1, 8, -57842616919449600), (10, 1, 0, 9, 0, -85900602738585600), (10, 1, 8, 1, 0, 57842616919449600), (10, 9, 0, 1, 0, 85900602738585600), (2, 1, 1, 0, 16, 5867896072752000), (2, 1, 1, 8, 8, 8633226405888000), (2, 1, 1, 16, 0, 5867896072752000), (2, 1, 17, 0, 0, -5867896072752000), (2, 9, 9, 0, 0, 13219627934016000), (2, 17, 1, 0, 0, -5867896072752000), (10, 1, 1, 0, 8, -87627248019763200), (10, 1, 1, 8, 0, -87627248019763200), (10, 1, 9, 0, 0, 116980217799782400), (10, 9, 1, 0, 0, 116980217799782400), (18, 1, 1, 0, 0, -183887722445414400), (3, 0, 0, 0, 17, -45324438630912000), (3, 0, 0, 8, 9, -17266452811776000), (3, 0, 0, 16, 1, -8201565085593600), (3, 0, 8, 0, 9, 39712841467084800), (3, 0, 8, 8, 1, 5611597163827200), (3, 0, 16, 0, 1, 17844903622835520), (3, 8, 0, 0, 9, 39712841467084800), (3, 8, 0, 8, 1, 5611597163827200), (3, 8, 8, 0, 1, -37981026858163200), (3, 16, 0, 0, 1, 17844903622835520), (11, 0, 0, 0, 9, 157556381907456000), (11, 0, 0, 8, 1, 81152328215347200), (11, 0, 8, 0, 1, -108346991393894400), (11, 8, 0, 0, 1, -108346991393894400), (19, 0, 0, 0, 1, -62590891442688000), (3, 0, 0, 1, 16, -8201565085593600), (3, 0, 0, 9, 8, -17266452811776000), (3, 0, 0, 17, 0, -45324438630912000), (3, 0, 8, 1, 8, 5611597163827200), (3, 0, 8, 9, 0, 39712841467084800), (3, 0, 16, 1, 0, 17844903622835520), (3, 8, 0, 1, 8, 5611597163827200), (3, 8, 0, 9, 0, 39712841467084800), (3, 8, 8, 1, 0, -37981026858163200), (3, 16, 0, 1, 0, 17844903622835520), (11, 0, 0, 1, 8, 81152328215347200), (11, 0, 0, 9, 0, 157556381907456000), (11, 0, 8, 1, 0, -108346991393894400), (11, 8, 0, 1, 0, -108346991393894400), (19, 0, 0, 1, 0, -62590891442688000), (3, 0, 1, 0, 16, -17844903622835520), (3, 0, 1, 8, 8, 37981026858163200), (3, 0, 1, 16, 0, -17844903622835520), (3, 0, 9, 0, 8, -39712841467084800), (3, 0, 9, 8, 0, -39712841467084800), (3, 0, 17, 0, 0, 45324438630912000), (3, 8, 1, 0, 8, -5611597163827200), (3, 8, 1, 8, 0, -5611597163827200), (3, 8, 9, 0, 0, 17266452811776000), (3, 16, 1, 0, 0, 8201565085593600), (11, 0, 1, 0, 8, 108346991393894400), (11, 0, 1, 8, 0, 108346991393894400), (11, 0, 9, 0, 0, -157556381907456000), (11, 8, 1, 0, 0, -81152328215347200), (19, 0, 1, 0, 0, 62590891442688000), (3, 1, 0, 0, 16, -17844903622835520), (3, 1, 0, 8, 8, 37981026858163200), (3, 1, 0, 16, 0, -17844903622835520), (3, 1, 8, 0, 8, -5611597163827200), (3, 1, 8, 8, 0, -5611597163827200), (3, 1, 16, 0, 0, 8201565085593600), (3, 9, 0, 0, 8, -39712841467084800), (3, 9, 0, 8, 0, -39712841467084800), (3, 9, 8, 0, 0, 17266452811776000), (3, 17, 0, 0, 0, 45324438630912000), (11, 1, 0, 0, 8, 108346991393894400), (11, 1, 0, 8, 0, 108346991393894400), (11, 1, 8, 0, 0, -81152328215347200), (11, 9, 0, 0, 0, -157556381907456000), (19, 1, 0, 0, 0, 62590891442688000), (4, 0, 0, 0, 16, 39281180146790400), (4, 0, 0, 8, 8, -56115971638272000), (4, 0, 0, 16, 0, 39281180146790400), (4, 0, 16, 0, 0, -39281180146790400), (4, 8, 8, 0, 0, 56115971638272000), (4, 16, 0, 0, 0, -39281180146790400), (12, 0, 0, 0, 8, -47914406552678400), (12, 0, 0, 8, 0, -47914406552678400), (12, 0, 8, 0, 0, 47914406552678400), (12, 8, 0, 0, 0, 47914406552678400)]
private def n6L4V_V3_6 : List N6L4Tag := [(17, 0, 1, 8, 8, -1), (17, 1, 0, 8, 8, -1), (17, 8, 8, 0, 1, 1), (17, 8, 8, 1, 0, 1)]
private def n6L4Vc_V3_6 : List N6L4Tag := [(17, 0, 1, 8, 8, -4)]
private def n6L4U_V3_6 : List N6L4Tag := [(0, 1, 1, 1, 17, -566555482886400), (0, 1, 1, 9, 9, -309823258602704), (0, 1, 1, 17, 1, -566555482886400), (0, 1, 17, 1, 1, 566555482886400), (0, 9, 9, 1, 1, 309823258602704), (0, 17, 1, 1, 1, 566555482886400), (8, 1, 1, 1, 9, 32158314519542400), (8, 1, 1, 9, 1, 32158314519542400), (8, 1, 9, 1, 1, -32158314519542400), (8, 9, 1, 1, 1, -32158314519542400), (1, 0, 1, 1, 17, 849833224329600), (1, 0, 1, 9, 9, 464734887904056), (1, 0, 1, 17, 1, 849833224329600), (1, 0, 17, 1, 1, -849833224329600), (1, 8, 9, 1, 1, -464734887904056), (1, 16, 1, 1, 1, -849833224329600), (9, 0, 1, 1, 9, -48237471779313600), (9, 0, 1, 9, 1, -48237471779313600), (9, 0, 9, 1, 1, 48237471779313600), (9, 8, 1, 1, 1, 44029454670028800), (17, 0, 1, 1, 1, 43166132029440000), (1, 1, 0, 1, 17, 849833224329600), (1, 1, 0, 9, 9, 464734887904056), (1, 1, 0, 17, 1, 849833224329600), (1, 1, 16, 1, 1, -849833224329600), (1, 9, 8, 1, 1, -464734887904056), (1, 17, 0, 1, 1, -849833224329600), (9, 1, 0, 1, 9, -48237471779313600), (9, 1, 0, 9, 1, -48237471779313600), (9, 1, 8, 1, 1, 44029454670028800), (9, 9, 0, 1, 1, 48237471779313600), (17, 1, 0, 1, 1, 43166132029440000), (1, 1, 1, 0, 17, 849833224329600), (1, 1, 1, 8, 9, 464734887904056), (1, 1, 1, 16, 1, 849833224329600), (1, 1, 17, 0, 1, -849833224329600), (1, 9, 9, 0, 1, -464734887904056), (1, 17, 1, 0, 1, -849833224329600), (9, 1, 1, 0, 9, -48237471779313600), (9, 1, 1, 8, 1, -44029454670028800), (9, 1, 9, 0, 1, 48237471779313600), (9, 9, 1, 0, 1, 48237471779313600), (17, 1, 1, 0, 1, -43166132029440000), (1, 1, 1, 1, 16, 849833224329600), (1, 1, 1, 9, 8, 464734887904056), (1, 1, 1, 17, 0, 849833224329600), (1, 1, 17, 1, 0, -849833224329600), (1, 9, 9, 1, 0, -464734887904056), (1, 17, 1, 1, 0, -849833224329600), (9, 1, 1, 1, 8, -44029454670028800), (9, 1, 1, 9, 0, -48237471779313600), (9, 1, 9, 1, 0, 48237471779313600), (9, 9, 1, 1, 0, 48237471779313600), (17, 1, 1, 1, 0, -43166132029440000), (2, 0, 0, 1, 17, -1416388707216000), (2, 0, 0, 9, 9, -774558146506760), (2, 0, 0, 17, 1, -1416388707216000), (2, 0, 16, 1, 1, 1416388707216000), (2, 8, 8, 1, 1, 43286701645181624), (2, 16, 0, 1, 1, 1416388707216000), (10, 0, 0, 1, 9, 87627248019763200), (10, 0, 0, 9, 1, 87627248019763200), (10, 0, 8, 1, 1, -160578011149516800), (10, 8, 0, 1, 1, -160578011149516800), (18, 0, 0, 1, 1, 37986196185907200), (2, 0, 1, 0, 17, -1416388707216000), (2, 0, 1, 8, 9, -774558146506760), (2, 0, 1, 16, 1, -1416388707216000), (2, 0, 17, 0, 1, 1416388707216000), (2, 8, 9, 0, 1, 774558146506760), (2, 16, 1, 0, 1, 1416388707216000), (10, 0, 1, 0, 9, 31079615061196800), (10, 0, 1, 8, 1, 86763925379174400), (10, 0, 9, 0, 1, -31079615061196800), (10, 8, 1, 0, 1, -86763925379174400), (2, 0, 1, 1, 16, -1416388707216000), (2, 0, 1, 9, 8, -774558146506760), (2, 0, 1, 17, 0, -1416388707216000), (2, 0, 17, 1, 0, 1416388707216000), (2, 8, 9, 1, 0, 774558146506760), (2, 16, 1, 1, 0, 1416388707216000), (10, 0, 1, 1, 8, 86763925379174400), (10, 0, 1, 9, 0, 31079615061196800), (10, 0, 9, 1, 0, -31079615061196800), (10, 8, 1, 1, 0, -86763925379174400), (2, 1, 0, 0, 17, -1416388707216000), (2, 1, 0, 8, 9, -774558146506760), (2, 1, 0, 16, 1, -1416388707216000), (2, 1, 16, 0, 1, 1416388707216000), (2, 9, 8, 0, 1, 774558146506760), (2, 17, 0, 0, 1, 1416388707216000), (10, 1, 0, 0, 9, 31079615061196800), (10, 1, 0, 8, 1, 86763925379174400), (10, 1, 8, 0, 1, -86763925379174400), (10, 9, 0, 0, 1, -31079615061196800), (2, 1, 0, 1, 16, -1416388707216000), (2, 1, 0, 9, 8, -774558146506760), (2, 1, 0, 17, 0, -1416388707216000), (2, 1, 16, 1, 0, 1416388707216000), (2, 9, 8, 1, 0, 774558146506760), (2, 17, 0, 1, 0, 1416388707216000), (10, 1, 0, 1, 8, 86763925379174400), (10, 1, 0, 9, 0, 31079615061196800), (10, 1, 8, 1, 0, -86763925379174400), (10, 9, 0, 1, 0, -31079615061196800), (2, 1, 1, 0, 16, -1416388707216000), (2, 1, 1, 8, 8, -43286701645181624), (2, 1, 1, 16, 0, -1416388707216000), (2, 1, 17, 0, 0, 1416388707216000), (2, 9, 9, 0, 0, 774558146506760), (2, 17, 1, 0, 0, 1416388707216000), (10, 1, 1, 0, 8, 160578011149516800), (10, 1, 1, 8, 0, 160578011149516800), (10, 1, 9, 0, 0, -87627248019763200), (10, 9, 1, 0, 0, -87627248019763200), (18, 1, 1, 0, 0, -37986196185907200), (3, 0, 0, 0, 17, 17698114132070400), (3, 0, 0, 8, 9, 63885875403571200), (3, 0, 0, 16, 1, 190549205973000), (3, 0, 8, 0, 9, -62159230122393600), (3, 0, 8, 8, 1, -7338242445004800), (3, 0, 16, 0, 1, -10685390342609220), (3, 8, 0, 0, 9, -62159230122393600), (3, 8, 0, 8, 1, -7338242445004800), (3, 8, 8, 0, 1, -1726645281177600), (3, 16, 0, 0, 1, -10685390342609220), (11, 0, 0, 0, 9, -39712841467084800), (11, 0, 0, 8, 1, -126908428166553600), (11, 0, 8, 0, 1, 164509169311540560), (11, 8, 0, 0, 1, 164509169311540560), (19, 0, 0, 0, 1, -84605618777702400), (3, 0, 0, 1, 16, 190549205973000), (3, 0, 0, 9, 8, 63885875403571200), (3, 0, 0, 17, 0, 17698114132070400), (3, 0, 8, 1, 8, -7338242445004800), (3, 0, 8, 9, 0, -62159230122393600), (3, 0, 16, 1, 0, -10685390342609220), (3, 8, 0, 1, 8, -7338242445004800), (3, 8, 0, 9, 0, -62159230122393600), (3, 8, 8, 1, 0, -1726645281177600), (3, 16, 0, 1, 0, -10685390342609220), (11, 0, 0, 1, 8, -126908428166553600), (11, 0, 0, 9, 0, -39712841467084800), (11, 0, 8, 1, 0, 164509169311540560), (11, 8, 0, 1, 0, 164509169311540560), (19, 0, 0, 1, 0, -84605618777702400), (3, 0, 1, 0, 16, 10685390342609220), (3, 0, 1, 8, 8, 1726645281177600), (3, 0, 1, 16, 0, 10685390342609220), (3, 0, 9, 0, 8, 62159230122393600), (3, 0, 9, 8, 0, 62159230122393600), (3, 0, 17, 0, 0, -17698114132070400), (3, 8, 1, 0, 8, 7338242445004800), (3, 8, 1, 8, 0, 7338242445004800), (3, 8, 9, 0, 0, -63885875403571200), (3, 16, 1, 0, 0, -190549205973000), (11, 0, 1, 0, 8, -164509169311540560), (11, 0, 1, 8, 0, -164509169311540560), (11, 0, 9, 0, 0, 39712841467084800), (11, 8, 1, 0, 0, 126908428166553600), (19, 0, 1, 0, 0, 84605618777702400), (3, 1, 0, 0, 16, 10685390342609220), (3, 1, 0, 8, 8, 1726645281177600), (3, 1, 0, 16, 0, 10685390342609220), (3, 1, 8, 0, 8, 7338242445004800), (3, 1, 8, 8, 0, 7338242445004800), (3, 1, 16, 0, 0, -190549205973000), (3, 9, 0, 0, 8, 62159230122393600), (3, 9, 0, 8, 0, 62159230122393600), (3, 9, 8, 0, 0, -63885875403571200), (3, 17, 0, 0, 0, -17698114132070400), (11, 1, 0, 0, 8, -164509169311540560), (11, 1, 0, 8, 0, -164509169311540560), (11, 1, 8, 0, 0, 126908428166553600), (11, 9, 0, 0, 0, 39712841467084800), (19, 1, 0, 0, 0, 84605618777702400), (4, 0, 0, 0, 16, -28921308459724800), (4, 0, 0, 8, 8, -33669582982963200), (4, 0, 0, 16, 0, -28921308459724800), (4, 0, 16, 0, 0, 28921308459724800), (4, 8, 8, 0, 0, 33669582982963200), (4, 16, 0, 0, 0, 28921308459724800), (12, 0, 0, 0, 8, 90217215941529600), (12, 0, 0, 8, 0, 90217215941529600), (12, 0, 8, 0, 0, -90217215941529600), (12, 8, 0, 0, 0, -90217215941529600)]
private def n6L4V_V3_7 : List N6L4Tag := [(25, 0, 0, 0, 9, -1), (25, 0, 0, 9, 0, -1), (25, 0, 9, 0, 0, 1), (25, 9, 0, 0, 0, 1)]
private def n6L4Vc_V3_7 : List N6L4Tag := [(25, 0, 0, 0, 9, -4)]
private def n6L4U_V3_7 : List N6L4Tag := [(0, 1, 1, 1, 17, -6416465667292800), (0, 1, 1, 9, 9, 14244823569715200), (0, 1, 1, 17, 1, -6416465667292800), (0, 1, 17, 1, 1, 6416465667292800), (0, 9, 9, 1, 1, -14244823569715200), (0, 17, 1, 1, 1, 6416465667292800), (8, 1, 1, 1, 9, 55185201916387200), (8, 1, 1, 9, 1, 55185201916387200), (8, 1, 9, 1, 1, -55185201916387200), (8, 9, 1, 1, 1, -55185201916387200), (1, 0, 1, 1, 17, 9624698500939200), (1, 0, 1, 9, 9, -21367235354572800), (1, 0, 1, 17, 1, 9624698500939200), (1, 0, 17, 1, 1, -9624698500939200), (1, 8, 9, 1, 1, 21367235354572800), (1, 16, 1, 1, 1, -9624698500939200), (9, 0, 1, 1, 9, -82777802874580800), (9, 0, 1, 9, 1, -82777802874580800), (9, 0, 9, 1, 1, 82777802874580800), (9, 8, 1, 1, 1, 11223194327654400), (17, 0, 1, 1, 1, 262881744059289600), (1, 1, 0, 1, 17, 9624698500939200), (1, 1, 0, 9, 9, -21367235354572800), (1, 1, 0, 17, 1, 9624698500939200), (1, 1, 16, 1, 1, -9624698500939200), (1, 9, 8, 1, 1, 21367235354572800), (1, 17, 0, 1, 1, -9624698500939200), (9, 1, 0, 1, 9, -82777802874580800), (9, 1, 0, 9, 1, -82777802874580800), (9, 1, 8, 1, 1, 11223194327654400), (9, 9, 0, 1, 1, 82777802874580800), (17, 1, 0, 1, 1, 262881744059289600), (1, 1, 1, 0, 17, 9624698500939200), (1, 1, 1, 8, 9, -21367235354572800), (1, 1, 1, 16, 1, 9624698500939200), (1, 1, 17, 0, 1, -9624698500939200), (1, 9, 9, 0, 1, 21367235354572800), (1, 17, 1, 0, 1, -9624698500939200), (9, 1, 1, 0, 9, -82777802874580800), (9, 1, 1, 8, 1, -11223194327654400), (9, 1, 9, 0, 1, 82777802874580800), (9, 9, 1, 0, 1, 82777802874580800), (17, 1, 1, 0, 1, -262881744059289600), (1, 1, 1, 1, 16, 9624698500939200), (1, 1, 1, 9, 8, -21367235354572800), (1, 1, 1, 17, 0, 9624698500939200), (1, 1, 17, 1, 0, -9624698500939200), (1, 9, 9, 1, 0, 21367235354572800), (1, 17, 1, 1, 0, -9624698500939200), (9, 1, 1, 1, 8, -11223194327654400), (9, 1, 1, 9, 0, -82777802874580800), (9, 1, 9, 1, 0, 82777802874580800), (9, 9, 1, 1, 0, 82777802874580800), (17, 1, 1, 1, 0, -262881744059289600), (2, 0, 0, 1, 17, -16041164168232000), (2, 0, 0, 9, 9, 35612058924288000), (2, 0, 0, 17, 1, -16041164168232000), (2, 0, 16, 1, 1, 16041164168232000), (2, 8, 8, 1, 1, -25899679217664000), (2, 16, 0, 1, 1, 16041164168232000), (10, 0, 0, 1, 9, 157556381907456000), (10, 0, 0, 9, 1, 157556381907456000), (10, 0, 8, 1, 1, -39712841467084800), (10, 8, 0, 1, 1, -39712841467084800), (18, 0, 0, 1, 1, -442021191981465600), (2, 0, 1, 0, 17, -16041164168232000), (2, 0, 1, 8, 9, 35612058924288000), (2, 0, 1, 16, 1, -16041164168232000), (2, 0, 17, 0, 1, 16041164168232000), (2, 8, 9, 0, 1, -35612058924288000), (2, 16, 1, 0, 1, 16041164168232000), (10, 0, 1, 0, 9, 149786478142156800), (10, 0, 1, 8, 1, 31079615061196800), (10, 0, 9, 0, 1, -149786478142156800), (10, 8, 1, 0, 1, -31079615061196800), (2, 0, 1, 1, 16, -16041164168232000), (2, 0, 1, 9, 8, 35612058924288000), (2, 0, 1, 17, 0, -16041164168232000), (2, 0, 17, 1, 0, 16041164168232000), (2, 8, 9, 1, 0, -35612058924288000), (2, 16, 1, 1, 0, 16041164168232000), (10, 0, 1, 1, 8, 31079615061196800), (10, 0, 1, 9, 0, 149786478142156800), (10, 0, 9, 1, 0, -149786478142156800), (10, 8, 1, 1, 0, -31079615061196800), (2, 1, 0, 0, 17, -16041164168232000), (2, 1, 0, 8, 9, 35612058924288000), (2, 1, 0, 16, 1, -16041164168232000), (2, 1, 16, 0, 1, 16041164168232000), (2, 9, 8, 0, 1, -35612058924288000), (2, 17, 0, 0, 1, 16041164168232000), (10, 1, 0, 0, 9, 149786478142156800), (10, 1, 0, 8, 1, 31079615061196800), (10, 1, 8, 0, 1, -31079615061196800), (10, 9, 0, 0, 1, -149786478142156800), (2, 1, 0, 1, 16, -16041164168232000), (2, 1, 0, 9, 8, 35612058924288000), (2, 1, 0, 17, 0, -16041164168232000), (2, 1, 16, 1, 0, 16041164168232000), (2, 9, 8, 1, 0, -35612058924288000), (2, 17, 0, 1, 0, 16041164168232000), (10, 1, 0, 1, 8, 31079615061196800), (10, 1, 0, 9, 0, 149786478142156800), (10, 1, 8, 1, 0, -31079615061196800), (10, 9, 0, 1, 0, -149786478142156800), (2, 1, 1, 0, 16, -16041164168232000), (2, 1, 1, 8, 8, 25899679217664000), (2, 1, 1, 16, 0, -16041164168232000), (2, 1, 17, 0, 0, 16041164168232000), (2, 9, 9, 0, 0, -35612058924288000), (2, 17, 1, 0, 0, 16041164168232000), (10, 1, 1, 0, 8, 39712841467084800), (10, 1, 1, 8, 0, 39712841467084800), (10, 1, 9, 0, 0, -157556381907456000), (10, 9, 1, 0, 0, -157556381907456000), (18, 1, 1, 0, 0, 442021191981465600), (3, 0, 0, 0, 17, 84605618777702400), (3, 0, 0, 8, 9, -50936035794739200), (3, 0, 0, 16, 1, 29352969780019200), (3, 0, 8, 0, 9, -18993098092953600), (3, 0, 8, 8, 1, -6906581124710400), (3, 0, 16, 0, 1, -38849518826496000), (3, 8, 0, 0, 9, -18993098092953600), (3, 8, 0, 8, 1, -6906581124710400), (3, 8, 8, 0, 1, 82447312176230400), (3, 16, 0, 0, 1, -38849518826496000), (11, 0, 0, 0, 9, -307342860049612800), (11, 0, 0, 8, 1, -33669582982963200), (11, 0, 8, 0, 1, 74677408410931200), (11, 8, 0, 0, 1, 74677408410931200), (19, 0, 0, 0, 1, 211082385623961600), (3, 0, 0, 1, 16, 29352969780019200), (3, 0, 0, 9, 8, -50936035794739200), (3, 0, 0, 17, 0, 84605618777702400), (3, 0, 8, 1, 8, -6906581124710400), (3, 0, 8, 9, 0, -18993098092953600), (3, 0, 16, 1, 0, -38849518826496000), (3, 8, 0, 1, 8, -6906581124710400), (3, 8, 0, 9, 0, -18993098092953600), (3, 8, 8, 1, 0, 82447312176230400), (3, 16, 0, 1, 0, -38849518826496000), (11, 0, 0, 1, 8, -33669582982963200), (11, 0, 0, 9, 0, -307342860049612800), (11, 0, 8, 1, 0, 74677408410931200), (11, 8, 0, 1, 0, 74677408410931200), (19, 0, 0, 1, 0, 211082385623961600), (3, 0, 1, 0, 16, 38849518826496000), (3, 0, 1, 8, 8, -82447312176230400), (3, 0, 1, 16, 0, 38849518826496000), (3, 0, 9, 0, 8, 18993098092953600), (3, 0, 9, 8, 0, 18993098092953600), (3, 0, 17, 0, 0, -84605618777702400), (3, 8, 1, 0, 8, 6906581124710400), (3, 8, 1, 8, 0, 6906581124710400), (3, 8, 9, 0, 0, 50936035794739200), (3, 16, 1, 0, 0, -29352969780019200), (11, 0, 1, 0, 8, -74677408410931200), (11, 0, 1, 8, 0, -74677408410931200), (11, 0, 9, 0, 0, 307342860049612800), (11, 8, 1, 0, 0, 33669582982963200), (19, 0, 1, 0, 0, -211082385623961600), (3, 1, 0, 0, 16, 38849518826496000), (3, 1, 0, 8, 8, -82447312176230400), (3, 1, 0, 16, 0, 38849518826496000), (3, 1, 8, 0, 8, 6906581124710400), (3, 1, 8, 8, 0, 6906581124710400), (3, 1, 16, 0, 0, -29352969780019200), (3, 9, 0, 0, 8, 18993098092953600), (3, 9, 0, 8, 0, 18993098092953600), (3, 9, 8, 0, 0, 50936035794739200), (3, 17, 0, 0, 0, -84605618777702400), (11, 1, 0, 0, 8, -74677408410931200), (11, 1, 0, 8, 0, -74677408410931200), (11, 1, 8, 0, 0, 33669582982963200), (11, 9, 0, 0, 0, 307342860049612800), (19, 1, 0, 0, 0, -211082385623961600), (4, 0, 0, 0, 16, -80720666895052800), (4, 0, 0, 8, 8, 163167979071283200), (4, 0, 0, 16, 0, -80720666895052800), (4, 0, 16, 0, 0, 80720666895052800), (4, 8, 8, 0, 0, -163167979071283200), (4, 16, 0, 0, 0, 80720666895052800), (12, 0, 0, 0, 8, 37986196185907200), (12, 0, 0, 8, 0, 37986196185907200), (12, 0, 8, 0, 0, -37986196185907200), (12, 8, 0, 0, 0, -37986196185907200)]
private def n6L4V_V3_8 : List N6L4Tag := [(25, 0, 0, 1, 8, -1), (25, 0, 0, 8, 1, -1), (25, 1, 8, 0, 0, 1), (25, 8, 1, 0, 0, 1)]
private def n6L4Vc_V3_8 : List N6L4Tag := [(25, 0, 0, 1, 8, -4)]
private def n6L4U_V3_8 : List N6L4Tag := [(0, 1, 1, 1, 17, 3615163557465600), (0, 1, 1, 9, 9, -27518409168768000), (0, 1, 1, 17, 1, 3615163557465600), (0, 1, 17, 1, 1, -3615163557465600), (0, 9, 9, 1, 1, 27518409168768000), (0, 17, 1, 1, 1, -3615163557465600), (8, 1, 1, 1, 9, 42716454950635200), (8, 1, 1, 9, 1, 42716454950635200), (8, 1, 9, 1, 1, -42716454950635200), (8, 9, 1, 1, 1, -42716454950635200), (1, 0, 1, 1, 17, -5422745336198400), (1, 0, 1, 9, 9, 41277613753152000), (1, 0, 1, 17, 1, -5422745336198400), (1, 0, 17, 1, 1, 5422745336198400), (1, 8, 9, 1, 1, -41277613753152000), (1, 16, 1, 1, 1, 5422745336198400), (9, 0, 1, 1, 9, -64074682425952800), (9, 0, 1, 9, 1, -64074682425952800), (9, 0, 9, 1, 1, 64074682425952800), (9, 8, 1, 1, 1, 64317536723865600), (17, 0, 1, 1, 1, -31079615061196800), (1, 1, 0, 1, 17, -5422745336198400), (1, 1, 0, 9, 9, 41277613753152000), (1, 1, 0, 17, 1, -5422745336198400), (1, 1, 16, 1, 1, 5422745336198400), (1, 9, 8, 1, 1, -41277613753152000), (1, 17, 0, 1, 1, 5422745336198400), (9, 1, 0, 1, 9, -64074682425952800), (9, 1, 0, 9, 1, -64074682425952800), (9, 1, 8, 1, 1, 64317536723865600), (9, 9, 0, 1, 1, 64074682425952800), (17, 1, 0, 1, 1, -31079615061196800), (1, 1, 1, 0, 17, -5422745336198400), (1, 1, 1, 8, 9, 41277613753152000), (1, 1, 1, 16, 1, -5422745336198400), (1, 1, 17, 0, 1, 5422745336198400), (1, 9, 9, 0, 1, -41277613753152000), (1, 17, 1, 0, 1, 5422745336198400), (9, 1, 1, 0, 9, -64074682425952800), (9, 1, 1, 8, 1, -64317536723865600), (9, 1, 9, 0, 1, 64074682425952800), (9, 9, 1, 0, 1, 64074682425952800), (17, 1, 1, 0, 1, 31079615061196800), (1, 1, 1, 1, 16, -5422745336198400), (1, 1, 1, 9, 8, 41277613753152000), (1, 1, 1, 17, 0, -5422745336198400), (1, 1, 17, 1, 0, 5422745336198400), (1, 9, 9, 1, 0, -41277613753152000), (1, 17, 1, 1, 0, 5422745336198400), (9, 1, 1, 1, 8, -64317536723865600), (9, 1, 1, 9, 0, -64074682425952800), (9, 1, 9, 1, 0, 64074682425952800), (9, 9, 1, 1, 0, 64074682425952800), (17, 1, 1, 1, 0, 31079615061196800), (2, 0, 0, 1, 17, 9037908893664000), (2, 0, 0, 9, 9, -68796022921920000), (2, 0, 0, 17, 1, 9037908893664000), (2, 0, 16, 1, 1, -9037908893664000), (2, 8, 8, 1, 1, 86332264058880000), (2, 16, 0, 1, 1, -9037908893664000), (10, 0, 0, 1, 9, 81152328215347200), (10, 0, 0, 9, 1, 81152328215347200), (10, 0, 8, 1, 1, -126908428166553600), (10, 8, 0, 1, 1, -126908428166553600), (18, 0, 0, 1, 1, 92375522543001600), (2, 0, 1, 0, 17, 9037908893664000), (2, 0, 1, 8, 9, -68796022921920000), (2, 0, 1, 16, 1, 9037908893664000), (2, 0, 17, 0, 1, -9037908893664000), (2, 8, 9, 0, 1, 68796022921920000), (2, 16, 1, 0, 1, -9037908893664000), (10, 0, 1, 0, 9, 55473274080570600), (10, 0, 1, 8, 1, 135109993252147200), (10, 0, 9, 0, 1, -55473274080570600), (10, 8, 1, 0, 1, -135109993252147200), (2, 0, 1, 1, 16, 9037908893664000), (2, 0, 1, 9, 8, -68796022921920000), (2, 0, 1, 17, 0, 9037908893664000), (2, 0, 17, 1, 0, -9037908893664000), (2, 8, 9, 1, 0, 68796022921920000), (2, 16, 1, 1, 0, -9037908893664000), (10, 0, 1, 1, 8, 135109993252147200), (10, 0, 1, 9, 0, 55473274080570600), (10, 0, 9, 1, 0, -55473274080570600), (10, 8, 1, 1, 0, -135109993252147200), (2, 1, 0, 0, 17, 9037908893664000), (2, 1, 0, 8, 9, -68796022921920000), (2, 1, 0, 16, 1, 9037908893664000), (2, 1, 16, 0, 1, -9037908893664000), (2, 9, 8, 0, 1, 68796022921920000), (2, 17, 0, 0, 1, -9037908893664000), (10, 1, 0, 0, 9, 55473274080570600), (10, 1, 0, 8, 1, 135109993252147200), (10, 1, 8, 0, 1, -135109993252147200), (10, 9, 0, 0, 1, -55473274080570600), (2, 1, 0, 1, 16, 9037908893664000), (2, 1, 0, 9, 8, -68796022921920000), (2, 1, 0, 17, 0, 9037908893664000), (2, 1, 16, 1, 0, -9037908893664000), (2, 9, 8, 1, 0, 68796022921920000), (2, 17, 0, 1, 0, -9037908893664000), (10, 1, 0, 1, 8, 135109993252147200), (10, 1, 0, 9, 0, 55473274080570600), (10, 1, 8, 1, 0, -135109993252147200), (10, 9, 0, 1, 0, -55473274080570600), (2, 1, 1, 0, 16, 9037908893664000), (2, 1, 1, 8, 8, -86332264058880000), (2, 1, 1, 16, 0, 9037908893664000), (2, 1, 17, 0, 0, -9037908893664000), (2, 9, 9, 0, 0, 68796022921920000), (2, 17, 1, 0, 0, -9037908893664000), (10, 1, 1, 0, 8, 126908428166553600), (10, 1, 1, 8, 0, 126908428166553600), (10, 1, 9, 0, 0, -81152328215347200), (10, 9, 1, 0, 0, -81152328215347200), (18, 1, 1, 0, 0, -92375522543001600), (3, 0, 0, 0, 17, 16403130171187200), (3, 0, 0, 8, 9, 293961359120486400), (3, 0, 0, 16, 1, -38785044622567080), (3, 0, 8, 0, 9, -88058909340057600), (3, 0, 8, 8, 1, 1294983960883200), (3, 0, 16, 0, 1, 15509993317770540), (3, 8, 0, 0, 9, -88058909340057600), (3, 8, 0, 8, 1, 1294983960883200), (3, 8, 8, 0, 1, -58274278239744000), (3, 16, 0, 0, 1, 15509993317770540), (11, 0, 0, 0, 9, -33669582982963200), (11, 0, 0, 8, 1, -243888645966336000), (11, 0, 8, 0, 1, 146333187579801600), (11, 8, 0, 0, 1, 146333187579801600), (19, 0, 0, 0, 1, -43166132029440000), (3, 0, 0, 1, 16, -38785044622567080), (3, 0, 0, 9, 8, 293961359120486400), (3, 0, 0, 17, 0, 16403130171187200), (3, 0, 8, 1, 8, 1294983960883200), (3, 0, 8, 9, 0, -88058909340057600), (3, 0, 16, 1, 0, 15509993317770540), (3, 8, 0, 1, 8, 1294983960883200), (3, 8, 0, 9, 0, -88058909340057600), (3, 8, 8, 1, 0, -58274278239744000), (3, 16, 0, 1, 0, 15509993317770540), (11, 0, 0, 1, 8, -243888645966336000), (11, 0, 0, 9, 0, -33669582982963200), (11, 0, 8, 1, 0, 146333187579801600), (11, 8, 0, 1, 0, 146333187579801600), (19, 0, 0, 1, 0, -43166132029440000), (3, 0, 1, 0, 16, -15509993317770540), (3, 0, 1, 8, 8, 58274278239744000), (3, 0, 1, 16, 0, -15509993317770540), (3, 0, 9, 0, 8, 88058909340057600), (3, 0, 9, 8, 0, 88058909340057600), (3, 0, 17, 0, 0, -16403130171187200), (3, 8, 1, 0, 8, -1294983960883200), (3, 8, 1, 8, 0, -1294983960883200), (3, 8, 9, 0, 0, -293961359120486400), (3, 16, 1, 0, 0, 38785044622567080), (11, 0, 1, 0, 8, -146333187579801600), (11, 0, 1, 8, 0, -146333187579801600), (11, 0, 9, 0, 0, 33669582982963200), (11, 8, 1, 0, 0, 243888645966336000), (19, 0, 1, 0, 0, 43166132029440000), (3, 1, 0, 0, 16, -15509993317770540), (3, 1, 0, 8, 8, 58274278239744000), (3, 1, 0, 16, 0, -15509993317770540), (3, 1, 8, 0, 8, -1294983960883200), (3, 1, 8, 8, 0, -1294983960883200), (3, 1, 16, 0, 0, 38785044622567080), (3, 9, 0, 0, 8, 88058909340057600), (3, 9, 0, 8, 0, 88058909340057600), (3, 9, 8, 0, 0, -293961359120486400), (3, 17, 0, 0, 0, -16403130171187200), (11, 1, 0, 0, 8, -146333187579801600), (11, 1, 0, 8, 0, -146333187579801600), (11, 1, 8, 0, 0, 243888645966336000), (11, 9, 0, 0, 0, 33669582982963200), (19, 1, 0, 0, 0, 43166132029440000), (4, 0, 0, 0, 16, 41007825427968000), (4, 0, 0, 8, 8, -264176728020172800), (4, 0, 0, 16, 0, 41007825427968000), (4, 0, 16, 0, 0, -41007825427968000), (4, 8, 8, 0, 0, 264176728020172800), (4, 16, 0, 0, 0, -41007825427968000), (12, 0, 0, 0, 8, 25899679217664000), (12, 0, 0, 8, 0, 25899679217664000), (12, 0, 8, 0, 0, -25899679217664000), (12, 8, 0, 0, 0, -25899679217664000)]
private def n6L4V_V3_9 : List N6L4Tag := [(33, 0, 0, 0, 1, -1), (33, 0, 0, 1, 0, -1), (33, 0, 1, 0, 0, 1), (33, 1, 0, 0, 0, 1)]
private def n6L4Vc_V3_9 : List N6L4Tag := [(33, 0, 0, 0, 1, -4)]
private def n6L4U_V3_9 : List N6L4Tag := [(0, 1, 1, 1, 17, 22176600330124800), (0, 1, 1, 9, 9, 27734239828915200), (0, 1, 1, 17, 1, 22176600330124800), (0, 1, 17, 1, 1, -22176600330124800), (0, 9, 9, 1, 1, -27734239828915200), (0, 17, 1, 1, 1, -22176600330124800), (8, 1, 1, 1, 9, -7985734425446400), (8, 1, 1, 9, 1, -7985734425446400), (8, 1, 9, 1, 1, 7985734425446400), (8, 9, 1, 1, 1, 7985734425446400), (1, 0, 1, 1, 17, -33264900495187200), (1, 0, 1, 9, 9, -41601359743372800), (1, 0, 1, 17, 1, -33264900495187200), (1, 0, 17, 1, 1, 33264900495187200), (1, 8, 9, 1, 1, 41601359743372800), (1, 16, 1, 1, 1, 33264900495187200), (9, 0, 1, 1, 9, 11978601638169600), (9, 0, 1, 9, 1, 11978601638169600), (9, 0, 9, 1, 1, -11978601638169600), (9, 8, 1, 1, 1, 6043258484121600), (17, 0, 1, 1, 1, -126476766846259200), (1, 1, 0, 1, 17, -33264900495187200), (1, 1, 0, 9, 9, -41601359743372800), (1, 1, 0, 17, 1, -33264900495187200), (1, 1, 16, 1, 1, 33264900495187200), (1, 9, 8, 1, 1, 41601359743372800), (1, 17, 0, 1, 1, 33264900495187200), (9, 1, 0, 1, 9, 11978601638169600), (9, 1, 0, 9, 1, 11978601638169600), (9, 1, 8, 1, 1, 6043258484121600), (9, 9, 0, 1, 1, -11978601638169600), (17, 1, 0, 1, 1, -126476766846259200), (1, 1, 1, 0, 17, -33264900495187200), (1, 1, 1, 8, 9, -41601359743372800), (1, 1, 1, 16, 1, -33264900495187200), (1, 1, 17, 0, 1, 33264900495187200), (1, 9, 9, 0, 1, 41601359743372800), (1, 17, 1, 0, 1, 33264900495187200), (9, 1, 1, 0, 9, 11978601638169600), (9, 1, 1, 8, 1, -6043258484121600), (9, 1, 9, 0, 1, -11978601638169600), (9, 9, 1, 0, 1, -11978601638169600), (17, 1, 1, 0, 1, 126476766846259200), (1, 1, 1, 1, 16, -33264900495187200), (1, 1, 1, 9, 8, -41601359743372800), (1, 1, 1, 17, 0, -33264900495187200), (1, 1, 17, 1, 0, 33264900495187200), (1, 9, 9, 1, 0, 41601359743372800), (1, 17, 1, 1, 0, 33264900495187200), (9, 1, 1, 1, 8, -6043258484121600), (9, 1, 1, 9, 0, 11978601638169600), (9, 1, 9, 1, 0, -11978601638169600), (9, 9, 1, 1, 0, -11978601638169600), (17, 1, 1, 1, 0, 126476766846259200), (2, 0, 0, 1, 17, 55441500825312000), (2, 0, 0, 9, 9, 69335599572288000), (2, 0, 0, 17, 1, 55441500825312000), (2, 0, 16, 1, 1, -55441500825312000), (2, 8, 8, 1, 1, -80289005574758400), (2, 16, 0, 1, 1, -55441500825312000), (10, 0, 0, 1, 9, -47914406552678400), (10, 0, 0, 9, 1, -47914406552678400), (10, 0, 8, 1, 1, 90217215941529600), (10, 8, 0, 1, 1, 90217215941529600), (18, 0, 0, 1, 1, 89785554621235200), (2, 0, 1, 0, 17, 55441500825312000), (2, 0, 1, 8, 9, 69335599572288000), (2, 0, 1, 16, 1, 55441500825312000), (2, 0, 17, 0, 1, -55441500825312000), (2, 8, 9, 0, 1, -69335599572288000), (2, 16, 1, 0, 1, -55441500825312000), (10, 0, 1, 0, 9, 5179935843532800), (10, 0, 1, 8, 1, -15539807530598400), (10, 0, 9, 0, 1, -5179935843532800), (10, 8, 1, 0, 1, 15539807530598400), (2, 0, 1, 1, 16, 55441500825312000), (2, 0, 1, 9, 8, 69335599572288000), (2, 0, 1, 17, 0, 55441500825312000), (2, 0, 17, 1, 0, -55441500825312000), (2, 8, 9, 1, 0, -69335599572288000), (2, 16, 1, 1, 0, -55441500825312000), (10, 0, 1, 1, 8, -15539807530598400), (10, 0, 1, 9, 0, 5179935843532800), (10, 0, 9, 1, 0, -5179935843532800), (10, 8, 1, 1, 0, 15539807530598400), (2, 1, 0, 0, 17, 55441500825312000), (2, 1, 0, 8, 9, 69335599572288000), (2, 1, 0, 16, 1, 55441500825312000), (2, 1, 16, 0, 1, -55441500825312000), (2, 9, 8, 0, 1, -69335599572288000), (2, 17, 0, 0, 1, -55441500825312000), (10, 1, 0, 0, 9, 5179935843532800), (10, 1, 0, 8, 1, -15539807530598400), (10, 1, 8, 0, 1, 15539807530598400), (10, 9, 0, 0, 1, -5179935843532800), (2, 1, 0, 1, 16, 55441500825312000), (2, 1, 0, 9, 8, 69335599572288000), (2, 1, 0, 17, 0, 55441500825312000), (2, 1, 16, 1, 0, -55441500825312000), (2, 9, 8, 1, 0, -69335599572288000), (2, 17, 0, 1, 0, -55441500825312000), (10, 1, 0, 1, 8, -15539807530598400), (10, 1, 0, 9, 0, 5179935843532800), (10, 1, 8, 1, 0, 15539807530598400), (10, 9, 0, 1, 0, -5179935843532800), (2, 1, 1, 0, 16, 55441500825312000), (2, 1, 1, 8, 8, 80289005574758400), (2, 1, 1, 16, 0, 55441500825312000), (2, 1, 17, 0, 0, -55441500825312000), (2, 9, 9, 0, 0, -69335599572288000), (2, 17, 1, 0, 0, -55441500825312000), (10, 1, 1, 0, 8, -90217215941529600), (10, 1, 1, 8, 0, -90217215941529600), (10, 1, 9, 0, 0, 47914406552678400), (10, 9, 1, 0, 0, 47914406552678400), (18, 1, 1, 0, 0, -89785554621235200), (3, 0, 0, 0, 17, -94965490464768000), (3, 0, 0, 8, 9, -98850442347417600), (3, 0, 0, 16, 1, -125613444205670400), (3, 0, 8, 0, 9, -5611597163827200), (3, 0, 8, 8, 1, -14676484890009600), (3, 0, 16, 0, 1, 136836638533324800), (3, 8, 0, 0, 9, -5611597163827200), (3, 8, 0, 8, 1, -14676484890009600), (3, 8, 8, 0, 1, 158419704548044800), (3, 16, 0, 0, 1, 136836638533324800), (11, 0, 0, 0, 9, 37986196185907200), (11, 0, 0, 8, 1, 25899679217664000), (11, 0, 8, 0, 1, -102735394230067200), (11, 8, 0, 0, 1, -102735394230067200), (19, 0, 0, 0, 1, 39712841467084800), (3, 0, 0, 1, 16, -125613444205670400), (3, 0, 0, 9, 8, -98850442347417600), (3, 0, 0, 17, 0, -94965490464768000), (3, 0, 8, 1, 8, -14676484890009600), (3, 0, 8, 9, 0, -5611597163827200), (3, 0, 16, 1, 0, 136836638533324800), (3, 8, 0, 1, 8, -14676484890009600), (3, 8, 0, 9, 0, -5611597163827200), (3, 8, 8, 1, 0, 158419704548044800), (3, 16, 0, 1, 0, 136836638533324800), (11, 0, 0, 1, 8, 25899679217664000), (11, 0, 0, 9, 0, 37986196185907200), (11, 0, 8, 1, 0, -102735394230067200), (11, 8, 0, 1, 0, -102735394230067200), (19, 0, 0, 1, 0, 39712841467084800), (3, 0, 1, 0, 16, -136836638533324800), (3, 0, 1, 8, 8, -158419704548044800), (3, 0, 1, 16, 0, -136836638533324800), (3, 0, 9, 0, 8, 5611597163827200), (3, 0, 9, 8, 0, 5611597163827200), (3, 0, 17, 0, 0, 94965490464768000), (3, 8, 1, 0, 8, 14676484890009600), (3, 8, 1, 8, 0, 14676484890009600), (3, 8, 9, 0, 0, 98850442347417600), (3, 16, 1, 0, 0, 125613444205670400), (11, 0, 1, 0, 8, 102735394230067200), (11, 0, 1, 8, 0, 102735394230067200), (11, 0, 9, 0, 0, -37986196185907200), (11, 8, 1, 0, 0, -25899679217664000), (19, 0, 1, 0, 0, -39712841467084800), (3, 1, 0, 0, 16, -136836638533324800), (3, 1, 0, 8, 8, -158419704548044800), (3, 1, 0, 16, 0, -136836638533324800), (3, 1, 8, 0, 8, 14676484890009600), (3, 1, 8, 8, 0, 14676484890009600), (3, 1, 16, 0, 0, 125613444205670400), (3, 9, 0, 0, 8, 5611597163827200), (3, 9, 0, 8, 0, 5611597163827200), (3, 9, 8, 0, 0, 98850442347417600), (3, 17, 0, 0, 0, 94965490464768000), (11, 1, 0, 0, 8, 102735394230067200), (11, 1, 0, 8, 0, 102735394230067200), (11, 1, 8, 0, 0, -25899679217664000), (11, 9, 0, 0, 0, -37986196185907200), (19, 1, 0, 0, 0, -39712841467084800), (4, 0, 0, 0, 16, 321156022299033600), (4, 0, 0, 8, 8, 397128414670848000), (4, 0, 0, 16, 0, 321156022299033600), (4, 0, 16, 0, 0, -321156022299033600), (4, 8, 8, 0, 0, -397128414670848000), (4, 16, 0, 0, 0, -321156022299033600), (12, 0, 0, 0, 8, -337127491149926400), (12, 0, 0, 8, 0, -337127491149926400), (12, 0, 8, 0, 0, 337127491149926400), (12, 8, 0, 0, 0, 337127491149926400)]
private def n6L4V_V3_10 : List N6L4Tag := [(24, 0, 0, 0, 10, -1), (24, 0, 0, 10, 0, -1), (24, 0, 10, 0, 0, 1), (24, 10, 0, 0, 0, 1)]
private def n6L4Vc_V3_10 : List N6L4Tag := [(24, 0, 0, 0, 10, -4)]
private def n6L4U_V3_10 : List N6L4Tag := [(0, 1, 1, 1, 17, 16313200729459200), (0, 1, 1, 9, 9, -755407310515200), (0, 1, 1, 17, 1, 16313200729459200), (0, 1, 17, 1, 1, -16313200729459200), (0, 9, 9, 1, 1, 755407310515200), (0, 17, 1, 1, 1, -16313200729459200), (8, 1, 1, 1, 9, -14123418823382400), (8, 1, 1, 9, 1, -14123418823382400), (8, 1, 9, 1, 1, 14123418823382400), (8, 9, 1, 1, 1, 14123418823382400), (1, 0, 1, 1, 17, -24469801094188800), (1, 0, 1, 9, 9, 1133110965772800), (1, 0, 1, 17, 1, -24469801094188800), (1, 0, 17, 1, 1, 24469801094188800), (1, 8, 9, 1, 1, -1133110965772800), (1, 16, 1, 1, 1, 24469801094188800), (9, 0, 1, 1, 9, 21185128235073600), (9, 0, 1, 9, 1, 21185128235073600), (9, 0, 9, 1, 1, -21185128235073600), (9, 8, 1, 1, 1, 4107527250926400), (17, 0, 1, 1, 1, -69173726577177600), (1, 1, 0, 1, 17, -24469801094188800), (1, 1, 0, 9, 9, 1133110965772800), (1, 1, 0, 17, 1, -24469801094188800), (1, 1, 16, 1, 1, 24469801094188800), (1, 9, 8, 1, 1, -1133110965772800), (1, 17, 0, 1, 1, 24469801094188800), (9, 1, 0, 1, 9, 21185128235073600), (9, 1, 0, 9, 1, 21185128235073600), (9, 1, 8, 1, 1, 4107527250926400), (9, 9, 0, 1, 1, -21185128235073600), (17, 1, 0, 1, 1, -69173726577177600), (1, 1, 1, 0, 17, -24469801094188800), (1, 1, 1, 8, 9, 1133110965772800), (1, 1, 1, 16, 1, -24469801094188800), (1, 1, 17, 0, 1, 24469801094188800), (1, 9, 9, 0, 1, -1133110965772800), (1, 17, 1, 0, 1, 24469801094188800), (9, 1, 1, 0, 9, 21185128235073600), (9, 1, 1, 8, 1, -4107527250926400), (9, 1, 9, 0, 1, -21185128235073600), (9, 9, 1, 0, 1, -21185128235073600), (17, 1, 1, 0, 1, 69173726577177600), (1, 1, 1, 1, 16, -24469801094188800), (1, 1, 1, 9, 8, 1133110965772800), (1, 1, 1, 17, 0, -24469801094188800), (1, 1, 17, 1, 0, 24469801094188800), (1, 9, 9, 1, 0, -1133110965772800), (1, 17, 1, 1, 0, 24469801094188800), (9, 1, 1, 1, 8, -4107527250926400), (9, 1, 1, 9, 0, 21185128235073600), (9, 1, 9, 1, 0, -21185128235073600), (9, 9, 1, 1, 0, -21185128235073600), (17, 1, 1, 1, 0, 69173726577177600), (2, 0, 0, 1, 17, 40783001823648000), (2, 0, 0, 9, 9, -1888518276288000), (2, 0, 0, 17, 1, 40783001823648000), (2, 0, 16, 1, 1, -40783001823648000), (2, 8, 8, 1, 1, 1888518276288000), (2, 16, 0, 1, 1, -40783001823648000), (10, 0, 0, 1, 9, -45324438630912000), (10, 0, 0, 9, 1, -45324438630912000), (10, 0, 8, 1, 1, 17698114132070400), (10, 8, 0, 1, 1, 17698114132070400), (18, 0, 0, 1, 1, 91512199902412800), (2, 0, 1, 0, 17, 40783001823648000), (2, 0, 1, 8, 9, -1888518276288000), (2, 0, 1, 16, 1, 40783001823648000), (2, 0, 17, 0, 1, -40783001823648000), (2, 8, 9, 0, 1, 1888518276288000), (2, 16, 1, 0, 1, -40783001823648000), (10, 0, 1, 0, 9, -34812811010930400), (10, 0, 1, 8, 1, -6906581124710400), (10, 0, 9, 0, 1, 34812811010930400), (10, 8, 1, 0, 1, 6906581124710400), (2, 0, 1, 1, 16, 40783001823648000), (2, 0, 1, 9, 8, -1888518276288000), (2, 0, 1, 17, 0, 40783001823648000), (2, 0, 17, 1, 0, -40783001823648000), (2, 8, 9, 1, 0, 1888518276288000), (2, 16, 1, 1, 0, -40783001823648000), (10, 0, 1, 1, 8, -6906581124710400), (10, 0, 1, 9, 0, -34812811010930400), (10, 0, 9, 1, 0, 34812811010930400), (10, 8, 1, 1, 0, 6906581124710400), (2, 1, 0, 0, 17, 40783001823648000), (2, 1, 0, 8, 9, -1888518276288000), (2, 1, 0, 16, 1, 40783001823648000), (2, 1, 16, 0, 1, -40783001823648000), (2, 9, 8, 0, 1, 1888518276288000), (2, 17, 0, 0, 1, -40783001823648000), (10, 1, 0, 0, 9, -34812811010930400), (10, 1, 0, 8, 1, -6906581124710400), (10, 1, 8, 0, 1, 6906581124710400), (10, 9, 0, 0, 1, 34812811010930400), (2, 1, 0, 1, 16, 40783001823648000), (2, 1, 0, 9, 8, -1888518276288000), (2, 1, 0, 17, 0, 40783001823648000), (2, 1, 16, 1, 0, -40783001823648000), (2, 9, 8, 1, 0, 1888518276288000), (2, 17, 0, 1, 0, -40783001823648000), (10, 1, 0, 1, 8, -6906581124710400), (10, 1, 0, 9, 0, -34812811010930400), (10, 1, 8, 1, 0, 6906581124710400), (10, 9, 0, 1, 0, 34812811010930400), (2, 1, 1, 0, 16, 40783001823648000), (2, 1, 1, 8, 8, -1888518276288000), (2, 1, 1, 16, 0, 40783001823648000), (2, 1, 17, 0, 0, -40783001823648000), (2, 9, 9, 0, 0, 1888518276288000), (2, 17, 1, 0, 0, -40783001823648000), (10, 1, 1, 0, 8, -17698114132070400), (10, 1, 1, 8, 0, -17698114132070400), (10, 1, 9, 0, 0, 45324438630912000), (10, 9, 1, 0, 0, 45324438630912000), (18, 1, 1, 0, 0, -91512199902412800), (3, 0, 0, 0, 17, -101785295115672000), (3, 0, 0, 8, 9, -8640392963605200), (3, 0, 0, 16, 1, -80720666895052800), (3, 0, 8, 0, 9, 184706489759400), (3, 0, 8, 8, 1, 4316613202944000), (3, 0, 16, 0, 1, 91943861222707200), (3, 8, 0, 0, 9, 184706489759400), (3, 8, 0, 8, 1, 4316613202944000), (3, 8, 8, 0, 1, -21087329967194400), (3, 16, 0, 0, 1, 91943861222707200), (11, 0, 0, 0, 9, 84605618777702400), (11, 0, 0, 8, 1, 16403130171187200), (11, 0, 8, 0, 1, -32806260342374400), (11, 8, 0, 0, 1, -32806260342374400), (19, 0, 0, 0, 1, -26763001858252800), (3, 0, 0, 1, 16, -80720666895052800), (3, 0, 0, 9, 8, -8640392963605200), (3, 0, 0, 17, 0, -101785295115672000), (3, 0, 8, 1, 8, 4316613202944000), (3, 0, 8, 9, 0, 184706489759400), (3, 0, 16, 1, 0, 91943861222707200), (3, 8, 0, 1, 8, 4316613202944000), (3, 8, 0, 9, 0, 184706489759400), (3, 8, 8, 1, 0, -21087329967194400), (3, 16, 0, 1, 0, 91943861222707200), (11, 0, 0, 1, 8, 16403130171187200), (11, 0, 0, 9, 0, 84605618777702400), (11, 0, 8, 1, 0, -32806260342374400), (11, 8, 0, 1, 0, -32806260342374400), (19, 0, 0, 1, 0, -26763001858252800), (3, 0, 1, 0, 16, -91943861222707200), (3, 0, 1, 8, 8, 21087329967194400), (3, 0, 1, 16, 0, -91943861222707200), (3, 0, 9, 0, 8, -184706489759400), (3, 0, 9, 8, 0, -184706489759400), (3, 0, 17, 0, 0, 101785295115672000), (3, 8, 1, 0, 8, -4316613202944000), (3, 8, 1, 8, 0, -4316613202944000), (3, 8, 9, 0, 0, 8640392963605200), (3, 16, 1, 0, 0, 80720666895052800), (11, 0, 1, 0, 8, 32806260342374400), (11, 0, 1, 8, 0, 32806260342374400), (11, 0, 9, 0, 0, -84605618777702400), (11, 8, 1, 0, 0, -16403130171187200), (19, 0, 1, 0, 0, 26763001858252800), (3, 1, 0, 0, 16, -91943861222707200), (3, 1, 0, 8, 8, 21087329967194400), (3, 1, 0, 16, 0, -91943861222707200), (3, 1, 8, 0, 8, -4316613202944000), (3, 1, 8, 8, 0, -4316613202944000), (3, 1, 16, 0, 0, 80720666895052800), (3, 9, 0, 0, 8, -184706489759400), (3, 9, 0, 8, 0, -184706489759400), (3, 9, 8, 0, 0, 8640392963605200), (3, 17, 0, 0, 0, 101785295115672000), (11, 1, 0, 0, 8, 32806260342374400), (11, 1, 0, 8, 0, 32806260342374400), (11, 1, 8, 0, 0, -16403130171187200), (11, 9, 0, 0, 0, -84605618777702400), (19, 1, 0, 0, 0, 26763001858252800), (4, 0, 0, 0, 16, 190794303570124800), (4, 0, 0, 8, 8, 18993098092953600), (4, 0, 0, 16, 0, 190794303570124800), (4, 0, 16, 0, 0, -190794303570124800), (4, 8, 8, 0, 0, -18993098092953600), (4, 16, 0, 0, 0, -190794303570124800), (12, 0, 0, 0, 8, -94965490464768000), (12, 0, 0, 8, 0, -94965490464768000), (12, 0, 8, 0, 0, 94965490464768000), (12, 8, 0, 0, 0, 94965490464768000)]
private def n6L4V_V3_11 : List N6L4Tag := [(24, 0, 0, 2, 8, -1), (24, 0, 0, 8, 2, -1), (24, 2, 8, 0, 0, 1), (24, 8, 2, 0, 0, 1)]
private def n6L4Vc_V3_11 : List N6L4Tag := [(24, 0, 0, 2, 8, -4)]
private def n6L4U_V3_11 : List N6L4Tag := [(0, 1, 1, 1, 17, 17626170578688000), (0, 1, 1, 9, 9, -1906504164633600), (0, 1, 1, 17, 1, 17626170578688000), (0, 1, 17, 1, 1, -17626170578688000), (0, 9, 9, 1, 1, 1906504164633600), (0, 17, 1, 1, 1, -17626170578688000), (8, 1, 1, 1, 9, 1848050027510400), (8, 1, 1, 9, 1, 1848050027510400), (8, 1, 9, 1, 1, -1848050027510400), (8, 9, 1, 1, 1, -1848050027510400), (1, 0, 1, 1, 17, -26439255868032000), (1, 0, 1, 9, 9, 2859756246950400), (1, 0, 1, 17, 1, -26439255868032000), (1, 0, 17, 1, 1, 26439255868032000), (1, 8, 9, 1, 1, -2859756246950400), (1, 16, 1, 1, 1, 26439255868032000), (9, 0, 1, 1, 9, -2772075041265600), (9, 0, 1, 9, 1, -2772075041265600), (9, 0, 9, 1, 1, 2772075041265600), (9, 8, 1, 1, 1, 21395900364123600), (17, 0, 1, 1, 1, -58732918392556800), (1, 1, 0, 1, 17, -26439255868032000), (1, 1, 0, 9, 9, 2859756246950400), (1, 1, 0, 17, 1, -26439255868032000), (1, 1, 16, 1, 1, 26439255868032000), (1, 9, 8, 1, 1, -2859756246950400), (1, 17, 0, 1, 1, 26439255868032000), (9, 1, 0, 1, 9, -2772075041265600), (9, 1, 0, 9, 1, -2772075041265600), (9, 1, 8, 1, 1, 21395900364123600), (9, 9, 0, 1, 1, 2772075041265600), (17, 1, 0, 1, 1, -58732918392556800), (1, 1, 1, 0, 17, -26439255868032000), (1, 1, 1, 8, 9, 2859756246950400), (1, 1, 1, 16, 1, -26439255868032000), (1, 1, 17, 0, 1, 26439255868032000), (1, 9, 9, 0, 1, -2859756246950400), (1, 17, 1, 0, 1, 26439255868032000), (9, 1, 1, 0, 9, -2772075041265600), (9, 1, 1, 8, 1, -21395900364123600), (9, 1, 9, 0, 1, 2772075041265600), (9, 9, 1, 0, 1, 2772075041265600), (17, 1, 1, 0, 1, 58732918392556800), (1, 1, 1, 1, 16, -26439255868032000), (1, 1, 1, 9, 8, 2859756246950400), (1, 1, 1, 17, 0, -26439255868032000), (1, 1, 17, 1, 0, 26439255868032000), (1, 9, 9, 1, 0, -2859756246950400), (1, 17, 1, 1, 0, 26439255868032000), (9, 1, 1, 1, 8, -21395900364123600), (9, 1, 1, 9, 0, -2772075041265600), (9, 1, 9, 1, 0, 2772075041265600), (9, 9, 1, 1, 0, 2772075041265600), (17, 1, 1, 1, 0, 58732918392556800), (2, 0, 0, 1, 17, 44065426446720000), (2, 0, 0, 9, 9, -4766260411584000), (2, 0, 0, 17, 1, 44065426446720000), (2, 0, 16, 1, 1, -44065426446720000), (2, 8, 8, 1, 1, 4245309583522840), (2, 16, 0, 1, 1, -44065426446720000), (10, 0, 0, 1, 9, -8201565085593600), (10, 0, 0, 9, 1, -8201565085593600), (10, 0, 8, 1, 1, 190549205973000), (10, 8, 0, 1, 1, 190549205973000), (18, 0, 0, 1, 1, 57930298125134400), (2, 0, 1, 0, 17, 44065426446720000), (2, 0, 1, 8, 9, -4766260411584000), (2, 0, 1, 16, 1, 44065426446720000), (2, 0, 17, 0, 1, -44065426446720000), (2, 8, 9, 0, 1, 4766260411584000), (2, 16, 1, 0, 1, -44065426446720000), (10, 0, 1, 0, 9, 5160061960305000), (10, 0, 1, 8, 1, 22421738108478660), (10, 0, 9, 0, 1, -5160061960305000), (10, 8, 1, 0, 1, -22421738108478660), (2, 0, 1, 1, 16, 44065426446720000), (2, 0, 1, 9, 8, -4766260411584000), (2, 0, 1, 17, 0, 44065426446720000), (2, 0, 17, 1, 0, -44065426446720000), (2, 8, 9, 1, 0, 4766260411584000), (2, 16, 1, 1, 0, -44065426446720000), (10, 0, 1, 1, 8, 22421738108478660), (10, 0, 1, 9, 0, 5160061960305000), (10, 0, 9, 1, 0, -5160061960305000), (10, 8, 1, 1, 0, -22421738108478660), (2, 1, 0, 0, 17, 44065426446720000), (2, 1, 0, 8, 9, -4766260411584000), (2, 1, 0, 16, 1, 44065426446720000), (2, 1, 16, 0, 1, -44065426446720000), (2, 9, 8, 0, 1, 4766260411584000), (2, 17, 0, 0, 1, -44065426446720000), (10, 1, 0, 0, 9, 5160061960305000), (10, 1, 0, 8, 1, 22421738108478660), (10, 1, 8, 0, 1, -22421738108478660), (10, 9, 0, 0, 1, -5160061960305000), (2, 1, 0, 1, 16, 44065426446720000), (2, 1, 0, 9, 8, -4766260411584000), (2, 1, 0, 17, 0, 44065426446720000), (2, 1, 16, 1, 0, -44065426446720000), (2, 9, 8, 1, 0, 4766260411584000), (2, 17, 0, 1, 0, -44065426446720000), (10, 1, 0, 1, 8, 22421738108478660), (10, 1, 0, 9, 0, 5160061960305000), (10, 1, 8, 1, 0, -22421738108478660), (10, 9, 0, 1, 0, -5160061960305000), (2, 1, 1, 0, 16, 44065426446720000), (2, 1, 1, 8, 8, -4245309583522840), (2, 1, 1, 16, 0, 44065426446720000), (2, 1, 17, 0, 0, -44065426446720000), (2, 9, 9, 0, 0, 4766260411584000), (2, 17, 1, 0, 0, -44065426446720000), (10, 1, 1, 0, 8, -190549205973000), (10, 1, 1, 8, 0, -190549205973000), (10, 1, 9, 0, 0, 8201565085593600), (10, 9, 1, 0, 0, 8201565085593600), (18, 1, 1, 0, 0, -57930298125134400), (3, 0, 0, 0, 17, -80720666895052800), (3, 0, 0, 8, 9, 39415604768893680), (3, 0, 0, 16, 1, -102303732909772800), (3, 0, 8, 0, 9, -24287437390532400), (3, 0, 8, 8, 1, 6474919804416000), (3, 0, 16, 0, 1, 99713764988006400), (3, 8, 0, 0, 9, -24287437390532400), (3, 8, 0, 8, 1, 6474919804416000), (3, 8, 8, 0, 1, 1294983960883200), (3, 16, 0, 0, 1, 99713764988006400), (11, 0, 0, 0, 9, 29352969780019200), (11, 0, 0, 8, 1, -38785044622567080), (11, 0, 8, 0, 1, -7338242445004800), (11, 8, 0, 0, 1, -7338242445004800), (19, 0, 0, 0, 1, 5179935843532800), (3, 0, 0, 1, 16, -102303732909772800), (3, 0, 0, 9, 8, 39415604768893680), (3, 0, 0, 17, 0, -80720666895052800), (3, 0, 8, 1, 8, 6474919804416000), (3, 0, 8, 9, 0, -24287437390532400), (3, 0, 16, 1, 0, 99713764988006400), (3, 8, 0, 1, 8, 6474919804416000), (3, 8, 0, 9, 0, -24287437390532400), (3, 8, 8, 1, 0, 1294983960883200), (3, 16, 0, 1, 0, 99713764988006400), (11, 0, 0, 1, 8, -38785044622567080), (11, 0, 0, 9, 0, 29352969780019200), (11, 0, 8, 1, 0, -7338242445004800), (11, 8, 0, 1, 0, -7338242445004800), (19, 0, 0, 1, 0, 5179935843532800), (3, 0, 1, 0, 16, -99713764988006400), (3, 0, 1, 8, 8, -1294983960883200), (3, 0, 1, 16, 0, -99713764988006400), (3, 0, 9, 0, 8, 24287437390532400), (3, 0, 9, 8, 0, 24287437390532400), (3, 0, 17, 0, 0, 80720666895052800), (3, 8, 1, 0, 8, -6474919804416000), (3, 8, 1, 8, 0, -6474919804416000), (3, 8, 9, 0, 0, -39415604768893680), (3, 16, 1, 0, 0, 102303732909772800), (11, 0, 1, 0, 8, 7338242445004800), (11, 0, 1, 8, 0, 7338242445004800), (11, 0, 9, 0, 0, -29352969780019200), (11, 8, 1, 0, 0, 38785044622567080), (19, 0, 1, 0, 0, -5179935843532800), (3, 1, 0, 0, 16, -99713764988006400), (3, 1, 0, 8, 8, -1294983960883200), (3, 1, 0, 16, 0, -99713764988006400), (3, 1, 8, 0, 8, -6474919804416000), (3, 1, 8, 8, 0, -6474919804416000), (3, 1, 16, 0, 0, 102303732909772800), (3, 9, 0, 0, 8, 24287437390532400), (3, 9, 0, 8, 0, 24287437390532400), (3, 9, 8, 0, 0, -39415604768893680), (3, 17, 0, 0, 0, 80720666895052800), (11, 1, 0, 0, 8, 7338242445004800), (11, 1, 0, 8, 0, 7338242445004800), (11, 1, 8, 0, 0, 38785044622567080), (11, 9, 0, 0, 0, -29352969780019200), (19, 1, 0, 0, 0, -5179935843532800), (4, 0, 0, 0, 16, 214535676186316800), (4, 0, 0, 8, 8, 32806260342374400), (4, 0, 0, 16, 0, 214535676186316800), (4, 0, 16, 0, 0, -214535676186316800), (4, 8, 8, 0, 0, -32806260342374400), (4, 16, 0, 0, 0, -214535676186316800), (12, 0, 0, 0, 8, -125613444205670400), (12, 0, 0, 8, 0, -125613444205670400), (12, 0, 8, 0, 0, 125613444205670400), (12, 8, 0, 0, 0, 125613444205670400)]
private def n6L4V_V3_12 : List N6L4Tag := [(32, 0, 0, 0, 2, -1), (32, 0, 0, 2, 0, -1), (32, 0, 2, 0, 0, 1), (32, 2, 0, 0, 0, 1)]
private def n6L4Vc_V3_12 : List N6L4Tag := [(32, 0, 0, 0, 2, -4)]
private def n6L4U_V3_12 : List N6L4Tag := [(0, 1, 1, 1, 17, -39497010806937600), (0, 1, 1, 9, 9, -7338242445004800), (0, 1, 1, 17, 1, -39497010806937600), (0, 1, 17, 1, 1, 39497010806937600), (0, 9, 9, 1, 1, 7338242445004800), (0, 17, 1, 1, 1, 39497010806937600), (8, 1, 1, 1, 9, 3462283506528000), (8, 1, 1, 9, 1, 3462283506528000), (8, 1, 9, 1, 1, -3462283506528000), (8, 9, 1, 1, 1, -3462283506528000), (1, 0, 1, 1, 17, 59245516210406400), (1, 0, 1, 9, 9, 11007363667507200), (1, 0, 1, 17, 1, 59245516210406400), (1, 0, 17, 1, 1, -59245516210406400), (1, 8, 9, 1, 1, -11007363667507200), (1, 16, 1, 1, 1, -59245516210406400), (9, 0, 1, 1, 9, -5193425259792000), (9, 0, 1, 9, 1, -5193425259792000), (9, 0, 9, 1, 1, 5193425259792000), (9, 8, 1, 1, 1, -33669582982963200), (17, 0, 1, 1, 1, 139642437115238400), (1, 1, 0, 1, 17, 59245516210406400), (1, 1, 0, 9, 9, 11007363667507200), (1, 1, 0, 17, 1, 59245516210406400), (1, 1, 16, 1, 1, -59245516210406400), (1, 9, 8, 1, 1, -11007363667507200), (1, 17, 0, 1, 1, -59245516210406400), (9, 1, 0, 1, 9, -5193425259792000), (9, 1, 0, 9, 1, -5193425259792000), (9, 1, 8, 1, 1, -33669582982963200), (9, 9, 0, 1, 1, 5193425259792000), (17, 1, 0, 1, 1, 139642437115238400), (1, 1, 1, 0, 17, 59245516210406400), (1, 1, 1, 8, 9, 11007363667507200), (1, 1, 1, 16, 1, 59245516210406400), (1, 1, 17, 0, 1, -59245516210406400), (1, 9, 9, 0, 1, -11007363667507200), (1, 17, 1, 0, 1, -59245516210406400), (9, 1, 1, 0, 9, -5193425259792000), (9, 1, 1, 8, 1, 33669582982963200), (9, 1, 9, 0, 1, 5193425259792000), (9, 9, 1, 0, 1, 5193425259792000), (17, 1, 1, 0, 1, -139642437115238400), (1, 1, 1, 1, 16, 59245516210406400), (1, 1, 1, 9, 8, 11007363667507200), (1, 1, 1, 17, 0, 59245516210406400), (1, 1, 17, 1, 0, -59245516210406400), (1, 9, 9, 1, 0, -11007363667507200), (1, 17, 1, 1, 0, -59245516210406400), (9, 1, 1, 1, 8, 33669582982963200), (9, 1, 1, 9, 0, -5193425259792000), (9, 1, 9, 1, 0, 5193425259792000), (9, 9, 1, 1, 0, 5193425259792000), (17, 1, 1, 1, 0, -139642437115238400), (2, 0, 0, 1, 17, -98742527017344000), (2, 0, 0, 9, 9, -18345606112512000), (2, 0, 0, 17, 1, -98742527017344000), (2, 0, 16, 1, 1, 98742527017344000), (2, 8, 8, 1, 1, 17266452811776000), (2, 16, 0, 1, 1, 98742527017344000), (10, 0, 0, 1, 9, 39281180146790400), (10, 0, 0, 9, 1, 39281180146790400), (10, 0, 8, 1, 1, -28921308459724800), (10, 8, 0, 1, 1, -28921308459724800), (18, 0, 0, 1, 1, -138833072139686400), (2, 0, 1, 0, 17, -98742527017344000), (2, 0, 1, 8, 9, -18345606112512000), (2, 0, 1, 16, 1, -98742527017344000), (2, 0, 17, 0, 1, 98742527017344000), (2, 8, 9, 0, 1, 18345606112512000), (2, 16, 1, 0, 1, 98742527017344000), (10, 0, 1, 0, 9, 3372354064800000), (10, 0, 1, 8, 1, -26331340537958400), (10, 0, 9, 0, 1, -3372354064800000), (10, 8, 1, 0, 1, 26331340537958400), (2, 0, 1, 1, 16, -98742527017344000), (2, 0, 1, 9, 8, -18345606112512000), (2, 0, 1, 17, 0, -98742527017344000), (2, 0, 17, 1, 0, 98742527017344000), (2, 8, 9, 1, 0, 18345606112512000), (2, 16, 1, 1, 0, 98742527017344000), (10, 0, 1, 1, 8, -26331340537958400), (10, 0, 1, 9, 0, 3372354064800000), (10, 0, 9, 1, 0, -3372354064800000), (10, 8, 1, 1, 0, 26331340537958400), (2, 1, 0, 0, 17, -98742527017344000), (2, 1, 0, 8, 9, -18345606112512000), (2, 1, 0, 16, 1, -98742527017344000), (2, 1, 16, 0, 1, 98742527017344000), (2, 9, 8, 0, 1, 18345606112512000), (2, 17, 0, 0, 1, 98742527017344000), (10, 1, 0, 0, 9, 3372354064800000), (10, 1, 0, 8, 1, -26331340537958400), (10, 1, 8, 0, 1, 26331340537958400), (10, 9, 0, 0, 1, -3372354064800000), (2, 1, 0, 1, 16, -98742527017344000), (2, 1, 0, 9, 8, -18345606112512000), (2, 1, 0, 17, 0, -98742527017344000), (2, 1, 16, 1, 0, 98742527017344000), (2, 9, 8, 1, 0, 18345606112512000), (2, 17, 0, 1, 0, 98742527017344000), (10, 1, 0, 1, 8, -26331340537958400), (10, 1, 0, 9, 0, 3372354064800000), (10, 1, 8, 1, 0, 26331340537958400), (10, 9, 0, 1, 0, -3372354064800000), (2, 1, 1, 0, 16, -98742527017344000), (2, 1, 1, 8, 8, -17266452811776000), (2, 1, 1, 16, 0, -98742527017344000), (2, 1, 17, 0, 0, 98742527017344000), (2, 9, 9, 0, 0, 18345606112512000), (2, 17, 1, 0, 0, 98742527017344000), (10, 1, 1, 0, 8, 28921308459724800), (10, 1, 1, 8, 0, 28921308459724800), (10, 1, 9, 0, 0, -39281180146790400), (10, 9, 1, 0, 0, -39281180146790400), (18, 1, 1, 0, 0, 138833072139686400), (3, 0, 0, 0, 17, 190794303570124800), (3, 0, 0, 8, 9, -17266452811776000), (3, 0, 0, 16, 1, 214535676186316800), (3, 0, 8, 0, 9, 37554534865612800), (3, 0, 8, 8, 1, -3021629242060800), (3, 0, 16, 0, 1, -227917177115443200), (3, 8, 0, 0, 9, 37554534865612800), (3, 8, 0, 8, 1, -3021629242060800), (3, 8, 8, 0, 1, -42734470709145600), (3, 16, 0, 0, 1, -227917177115443200), (11, 0, 0, 0, 9, -80720666895052800), (11, 0, 0, 8, 1, 41007825427968000), (11, 0, 8, 0, 1, 48777729193267200), (11, 8, 0, 0, 1, 48777729193267200), (19, 0, 0, 0, 1, -9404371368705600), (3, 0, 0, 1, 16, 214535676186316800), (3, 0, 0, 9, 8, -17266452811776000), (3, 0, 0, 17, 0, 190794303570124800), (3, 0, 8, 1, 8, -3021629242060800), (3, 0, 8, 9, 0, 37554534865612800), (3, 0, 16, 1, 0, -227917177115443200), (3, 8, 0, 1, 8, -3021629242060800), (3, 8, 0, 9, 0, 37554534865612800), (3, 8, 8, 1, 0, -42734470709145600), (3, 16, 0, 1, 0, -227917177115443200), (11, 0, 0, 1, 8, 41007825427968000), (11, 0, 0, 9, 0, -80720666895052800), (11, 0, 8, 1, 0, 48777729193267200), (11, 8, 0, 1, 0, 48777729193267200), (19, 0, 0, 1, 0, -9404371368705600), (3, 0, 1, 0, 16, 227917177115443200), (3, 0, 1, 8, 8, 42734470709145600), (3, 0, 1, 16, 0, 227917177115443200), (3, 0, 9, 0, 8, -37554534865612800), (3, 0, 9, 8, 0, -37554534865612800), (3, 0, 17, 0, 0, -190794303570124800), (3, 8, 1, 0, 8, 3021629242060800), (3, 8, 1, 8, 0, 3021629242060800), (3, 8, 9, 0, 0, 17266452811776000), (3, 16, 1, 0, 0, -214535676186316800), (11, 0, 1, 0, 8, -48777729193267200), (11, 0, 1, 8, 0, -48777729193267200), (11, 0, 9, 0, 0, 80720666895052800), (11, 8, 1, 0, 0, -41007825427968000), (19, 0, 1, 0, 0, 9404371368705600), (3, 1, 0, 0, 16, 227917177115443200), (3, 1, 0, 8, 8, 42734470709145600), (3, 1, 0, 16, 0, 227917177115443200), (3, 1, 8, 0, 8, 3021629242060800), (3, 1, 8, 8, 0, 3021629242060800), (3, 1, 16, 0, 0, -214535676186316800), (3, 9, 0, 0, 8, -37554534865612800), (3, 9, 0, 8, 0, -37554534865612800), (3, 9, 8, 0, 0, 17266452811776000), (3, 17, 0, 0, 0, -190794303570124800), (11, 1, 0, 0, 8, -48777729193267200), (11, 1, 0, 8, 0, -48777729193267200), (11, 1, 8, 0, 0, -41007825427968000), (11, 9, 0, 0, 0, 80720666895052800), (19, 1, 0, 0, 0, 9404371368705600), (4, 0, 0, 0, 16, -499000486260326400), (4, 0, 0, 8, 8, -185614367726592000), (4, 0, 0, 16, 0, -499000486260326400), (4, 0, 16, 0, 0, 499000486260326400), (4, 8, 8, 0, 0, 185614367726592000), (4, 16, 0, 0, 0, 499000486260326400), (12, 0, 0, 0, 8, 321156022299033600), (12, 0, 0, 8, 0, 321156022299033600), (12, 0, 8, 0, 0, -321156022299033600), (12, 8, 0, 0, 0, -321156022299033600)]
private def n6L4V_V3_13 : List N6L4Tag := [(24, 0, 0, 1, 9, -1), (24, 0, 0, 9, 1, -1), (24, 1, 9, 0, 0, 1), (24, 9, 1, 0, 0, 1)]
private def n6L4Vc_V3_13 : List N6L4Tag := [(24, 0, 0, 1, 9, -4)]
private def n6L4U_V3_13 : List N6L4Tag := [(0, 1, 1, 1, 17, -2140788636845796), (0, 1, 1, 9, 9, 78778190953728000), (0, 1, 1, 17, 1, -2140788636845796), (0, 1, 17, 1, 1, 2140788636845796), (0, 9, 9, 1, 1, -78778190953728000), (0, 17, 1, 1, 1, 2140788636845796), (8, 1, 1, 1, 9, -25271099059839360), (8, 1, 1, 9, 1, -25271099059839360), (8, 1, 9, 1, 1, 25271099059839360), (8, 9, 1, 1, 1, 25271099059839360), (1, 0, 1, 1, 17, 3211182955268694), (1, 0, 1, 9, 9, -118167286430592000), (1, 0, 1, 17, 1, 3211182955268694), (1, 0, 17, 1, 1, -3211182955268694), (1, 8, 9, 1, 1, 118167286430592000), (1, 16, 1, 1, 1, -3211182955268694), (9, 0, 1, 1, 9, 37906648589759040), (9, 0, 1, 9, 1, 37906648589759040), (9, 0, 9, 1, 1, -37906648589759040), (9, 8, 1, 1, 1, -57247099151387040), (17, 0, 1, 1, 1, 120136741204435200), (1, 1, 0, 1, 17, 3211182955268694), (1, 1, 0, 9, 9, -118167286430592000), (1, 1, 0, 17, 1, 3211182955268694), (1, 1, 16, 1, 1, -3211182955268694), (1, 9, 8, 1, 1, 118167286430592000), (1, 17, 0, 1, 1, -3211182955268694), (9, 1, 0, 1, 9, 37906648589759040), (9, 1, 0, 9, 1, 37906648589759040), (9, 1, 8, 1, 1, -57247099151387040), (9, 9, 0, 1, 1, -37906648589759040), (17, 1, 0, 1, 1, 120136741204435200), (1, 1, 1, 0, 17, 3211182955268694), (1, 1, 1, 8, 9, -118167286430592000), (1, 1, 1, 16, 1, 3211182955268694), (1, 1, 17, 0, 1, -3211182955268694), (1, 9, 9, 0, 1, 118167286430592000), (1, 17, 1, 0, 1, -3211182955268694), (9, 1, 1, 0, 9, 37906648589759040), (9, 1, 1, 8, 1, 57247099151387040), (9, 1, 9, 0, 1, -37906648589759040), (9, 9, 1, 0, 1, -37906648589759040), (17, 1, 1, 0, 1, -120136741204435200), (1, 1, 1, 1, 16, 3211182955268694), (1, 1, 1, 9, 8, -118167286430592000), (1, 1, 1, 17, 0, 3211182955268694), (1, 1, 17, 1, 0, -3211182955268694), (1, 9, 9, 1, 0, 118167286430592000), (1, 17, 1, 1, 0, -3211182955268694), (9, 1, 1, 1, 8, 57247099151387040), (9, 1, 1, 9, 0, 37906648589759040), (9, 1, 9, 1, 0, -37906648589759040), (9, 9, 1, 1, 0, -37906648589759040), (17, 1, 1, 1, 0, -120136741204435200), (2, 0, 0, 1, 17, -5351971592114490), (2, 0, 0, 9, 9, 196945477384320000), (2, 0, 0, 17, 1, -5351971592114490), (2, 0, 16, 1, 1, 5351971592114490), (2, 8, 8, 1, 1, -172664528117760000), (2, 16, 0, 1, 1, 5351971592114490), (10, 0, 0, 1, 9, -17266452811776000), (10, 0, 0, 9, 1, -17266452811776000), (10, 0, 8, 1, 1, 63885875403571200), (10, 8, 0, 1, 1, 63885875403571200), (18, 0, 0, 1, 1, -190021326602713200), (2, 0, 1, 0, 17, -5351971592114490), (2, 0, 1, 8, 9, 196945477384320000), (2, 0, 1, 16, 1, -5351971592114490), (2, 0, 17, 0, 1, 5351971592114490), (2, 8, 9, 0, 1, -196945477384320000), (2, 16, 1, 0, 1, 5351971592114490), (10, 0, 1, 0, 9, -21583066014720000), (10, 0, 1, 8, 1, -138131622494208000), (10, 0, 9, 0, 1, 21583066014720000), (10, 8, 1, 0, 1, 138131622494208000), (2, 0, 1, 1, 16, -5351971592114490), (2, 0, 1, 9, 8, 196945477384320000), (2, 0, 1, 17, 0, -5351971592114490), (2, 0, 17, 1, 0, 5351971592114490), (2, 8, 9, 1, 0, -196945477384320000), (2, 16, 1, 1, 0, 5351971592114490), (10, 0, 1, 1, 8, -138131622494208000), (10, 0, 1, 9, 0, -21583066014720000), (10, 0, 9, 1, 0, 21583066014720000), (10, 8, 1, 1, 0, 138131622494208000), (2, 1, 0, 0, 17, -5351971592114490), (2, 1, 0, 8, 9, 196945477384320000), (2, 1, 0, 16, 1, -5351971592114490), (2, 1, 16, 0, 1, 5351971592114490), (2, 9, 8, 0, 1, -196945477384320000), (2, 17, 0, 0, 1, 5351971592114490), (10, 1, 0, 0, 9, -21583066014720000), (10, 1, 0, 8, 1, -138131622494208000), (10, 1, 8, 0, 1, 138131622494208000), (10, 9, 0, 0, 1, 21583066014720000), (2, 1, 0, 1, 16, -5351971592114490), (2, 1, 0, 9, 8, 196945477384320000), (2, 1, 0, 17, 0, -5351971592114490), (2, 1, 16, 1, 0, 5351971592114490), (2, 9, 8, 1, 0, -196945477384320000), (2, 17, 0, 1, 0, 5351971592114490), (10, 1, 0, 1, 8, -138131622494208000), (10, 1, 0, 9, 0, -21583066014720000), (10, 1, 8, 1, 0, 138131622494208000), (10, 9, 0, 1, 0, 21583066014720000), (2, 1, 1, 0, 16, -5351971592114490), (2, 1, 1, 8, 8, 172664528117760000), (2, 1, 1, 16, 0, -5351971592114490), (2, 1, 17, 0, 0, 5351971592114490), (2, 9, 9, 0, 0, -196945477384320000), (2, 17, 1, 0, 0, 5351971592114490), (10, 1, 1, 0, 8, -63885875403571200), (10, 1, 1, 8, 0, -63885875403571200), (10, 1, 9, 0, 0, 17266452811776000), (10, 9, 1, 0, 0, 17266452811776000), (18, 1, 1, 0, 0, 190021326602713200), (3, 0, 0, 0, 17, -8640392963605200), (3, 0, 0, 8, 9, -582742782397440000), (3, 0, 0, 16, 1, 39415604768893680), (3, 0, 8, 0, 9, 77267376332697600), (3, 0, 8, 8, 1, -31511276381491200), (3, 0, 16, 0, 1, -8921074500307200), (3, 8, 0, 0, 9, 77267376332697600), (3, 8, 0, 8, 1, -31511276381491200), (3, 8, 8, 0, 1, 263313405379584000), (3, 16, 0, 0, 1, -8921074500307200), (11, 0, 0, 0, 9, -50936035794739200), (11, 0, 0, 8, 1, 293961359120486400), (11, 0, 8, 0, 1, -84173957457408000), (11, 8, 0, 0, 1, -84173957457408000), (19, 0, 0, 0, 1, 32374599022080000), (3, 0, 0, 1, 16, 39415604768893680), (3, 0, 0, 9, 8, -582742782397440000), (3, 0, 0, 17, 0, -8640392963605200), (3, 0, 8, 1, 8, -31511276381491200), (3, 0, 8, 9, 0, 77267376332697600), (3, 0, 16, 1, 0, -8921074500307200), (3, 8, 0, 1, 8, -31511276381491200), (3, 8, 0, 9, 0, 77267376332697600), (3, 8, 8, 1, 0, 263313405379584000), (3, 16, 0, 1, 0, -8921074500307200), (11, 0, 0, 1, 8, 293961359120486400), (11, 0, 0, 9, 0, -50936035794739200), (11, 0, 8, 1, 0, -84173957457408000), (11, 8, 0, 1, 0, -84173957457408000), (19, 0, 0, 1, 0, 32374599022080000), (3, 0, 1, 0, 16, 8921074500307200), (3, 0, 1, 8, 8, -263313405379584000), (3, 0, 1, 16, 0, 8921074500307200), (3, 0, 9, 0, 8, -77267376332697600), (3, 0, 9, 8, 0, -77267376332697600), (3, 0, 17, 0, 0, 8640392963605200), (3, 8, 1, 0, 8, 31511276381491200), (3, 8, 1, 8, 0, 31511276381491200), (3, 8, 9, 0, 0, 582742782397440000), (3, 16, 1, 0, 0, -39415604768893680), (11, 0, 1, 0, 8, 84173957457408000), (11, 0, 1, 8, 0, 84173957457408000), (11, 0, 9, 0, 0, 50936035794739200), (11, 8, 1, 0, 0, -293961359120486400), (19, 0, 1, 0, 0, -32374599022080000), (3, 1, 0, 0, 16, 8921074500307200), (3, 1, 0, 8, 8, -263313405379584000), (3, 1, 0, 16, 0, 8921074500307200), (3, 1, 8, 0, 8, 31511276381491200), (3, 1, 8, 8, 0, 31511276381491200), (3, 1, 16, 0, 0, -39415604768893680), (3, 9, 0, 0, 8, -77267376332697600), (3, 9, 0, 8, 0, -77267376332697600), (3, 9, 8, 0, 0, 582742782397440000), (3, 17, 0, 0, 0, 8640392963605200), (11, 1, 0, 0, 8, 84173957457408000), (11, 1, 0, 8, 0, 84173957457408000), (11, 1, 8, 0, 0, -293961359120486400), (11, 9, 0, 0, 0, 50936035794739200), (19, 1, 0, 0, 0, -32374599022080000), (4, 0, 0, 0, 16, -17266452811776000), (4, 0, 0, 8, 8, 803753378388172800), (4, 0, 0, 16, 0, -17266452811776000), (4, 0, 16, 0, 0, 17266452811776000), (4, 8, 8, 0, 0, -803753378388172800), (4, 16, 0, 0, 0, 17266452811776000), (12, 0, 0, 0, 8, -98850442347417600), (12, 0, 0, 8, 0, -98850442347417600), (12, 0, 8, 0, 0, 98850442347417600), (12, 8, 0, 0, 0, 98850442347417600)]
private def n6L4V_V3_14 : List N6L4Tag := [(24, 1, 1, 0, 8, -1), (24, 1, 1, 8, 0, -1), (24, 0, 8, 1, 1, 1), (24, 8, 0, 1, 1, 1)]
private def n6L4Vc_V3_14 : List N6L4Tag := [(24, 1, 1, 0, 8, -4)]
private def n6L4U_V3_14 : List N6L4Tag := [(0, 1, 1, 1, 17, -485618985331200), (0, 1, 1, 9, 9, -52338935085696000), (0, 1, 1, 17, 1, -485618985331200), (0, 1, 17, 1, 1, 485618985331200), (0, 9, 9, 1, 1, 52338935085696000), (0, 17, 1, 1, 1, 485618985331200), (8, 1, 1, 1, 9, -12787833414451200), (8, 1, 1, 9, 1, -12787833414451200), (8, 1, 9, 1, 1, 12787833414451200), (8, 9, 1, 1, 1, 12787833414451200), (1, 0, 1, 1, 17, 728428477996800), (1, 0, 1, 9, 9, 78508402628544000), (1, 0, 1, 17, 1, 728428477996800), (1, 0, 17, 1, 1, -728428477996800), (1, 8, 9, 1, 1, -78508402628544000), (1, 16, 1, 1, 1, -728428477996800), (9, 0, 1, 1, 9, 19181750121676800), (9, 0, 1, 9, 1, 19181750121676800), (9, 0, 9, 1, 1, -19181750121676800), (9, 8, 1, 1, 1, 954176401432800), (17, 0, 1, 1, 1, -37714146271401600), (1, 1, 0, 1, 17, 728428477996800), (1, 1, 0, 9, 9, 78508402628544000), (1, 1, 0, 17, 1, 728428477996800), (1, 1, 16, 1, 1, -728428477996800), (1, 9, 8, 1, 1, -78508402628544000), (1, 17, 0, 1, 1, -728428477996800), (9, 1, 0, 1, 9, 19181750121676800), (9, 1, 0, 9, 1, 19181750121676800), (9, 1, 8, 1, 1, 954176401432800), (9, 9, 0, 1, 1, -19181750121676800), (17, 1, 0, 1, 1, -37714146271401600), (1, 1, 1, 0, 17, 728428477996800), (1, 1, 1, 8, 9, 78508402628544000), (1, 1, 1, 16, 1, 728428477996800), (1, 1, 17, 0, 1, -728428477996800), (1, 9, 9, 0, 1, -78508402628544000), (1, 17, 1, 0, 1, -728428477996800), (9, 1, 1, 0, 9, 19181750121676800), (9, 1, 1, 8, 1, -954176401432800), (9, 1, 9, 0, 1, -19181750121676800), (9, 9, 1, 0, 1, -19181750121676800), (17, 1, 1, 0, 1, 37714146271401600), (1, 1, 1, 1, 16, 728428477996800), (1, 1, 1, 9, 8, 78508402628544000), (1, 1, 1, 17, 0, 728428477996800), (1, 1, 17, 1, 0, -728428477996800), (1, 9, 9, 1, 0, -78508402628544000), (1, 17, 1, 1, 0, -728428477996800), (9, 1, 1, 1, 8, -954176401432800), (9, 1, 1, 9, 0, 19181750121676800), (9, 1, 9, 1, 0, -19181750121676800), (9, 9, 1, 1, 0, -19181750121676800), (17, 1, 1, 1, 0, 37714146271401600), (2, 0, 0, 1, 17, -1214047463328000), (2, 0, 0, 9, 9, -130847337714240000), (2, 0, 0, 17, 1, -1214047463328000), (2, 0, 16, 1, 1, 1214047463328000), (2, 8, 8, 1, 1, 108778652714188800), (2, 16, 0, 1, 1, 1214047463328000), (10, 0, 0, 1, 9, -37981026858163200), (10, 0, 0, 9, 1, -37981026858163200), (10, 0, 8, 1, 1, -1726645281177600), (10, 8, 0, 1, 1, -1726645281177600), (18, 0, 0, 1, 1, 75109069731225600), (2, 0, 1, 0, 17, -1214047463328000), (2, 0, 1, 8, 9, -130847337714240000), (2, 0, 1, 16, 1, -1214047463328000), (2, 0, 17, 0, 1, 1214047463328000), (2, 8, 9, 0, 1, 130847337714240000), (2, 16, 1, 0, 1, 1214047463328000), (10, 0, 1, 0, 9, -40144502787379200), (10, 0, 1, 8, 1, 15971468850892800), (10, 0, 9, 0, 1, 40144502787379200), (10, 8, 1, 0, 1, -15971468850892800), (2, 0, 1, 1, 16, -1214047463328000), (2, 0, 1, 9, 8, -130847337714240000), (2, 0, 1, 17, 0, -1214047463328000), (2, 0, 17, 1, 0, 1214047463328000), (2, 8, 9, 1, 0, 130847337714240000), (2, 16, 1, 1, 0, 1214047463328000), (10, 0, 1, 1, 8, 15971468850892800), (10, 0, 1, 9, 0, -40144502787379200), (10, 0, 9, 1, 0, 40144502787379200), (10, 8, 1, 1, 0, -15971468850892800), (2, 1, 0, 0, 17, -1214047463328000), (2, 1, 0, 8, 9, -130847337714240000), (2, 1, 0, 16, 1, -1214047463328000), (2, 1, 16, 0, 1, 1214047463328000), (2, 9, 8, 0, 1, 130847337714240000), (2, 17, 0, 0, 1, 1214047463328000), (10, 1, 0, 0, 9, -40144502787379200), (10, 1, 0, 8, 1, 15971468850892800), (10, 1, 8, 0, 1, -15971468850892800), (10, 9, 0, 0, 1, 40144502787379200), (2, 1, 0, 1, 16, -1214047463328000), (2, 1, 0, 9, 8, -130847337714240000), (2, 1, 0, 17, 0, -1214047463328000), (2, 1, 16, 1, 0, 1214047463328000), (2, 9, 8, 1, 0, 130847337714240000), (2, 17, 0, 1, 0, 1214047463328000), (10, 1, 0, 1, 8, 15971468850892800), (10, 1, 0, 9, 0, -40144502787379200), (10, 1, 8, 1, 0, -15971468850892800), (10, 9, 0, 1, 0, 40144502787379200), (2, 1, 1, 0, 16, -1214047463328000), (2, 1, 1, 8, 8, -108778652714188800), (2, 1, 1, 16, 0, -1214047463328000), (2, 1, 17, 0, 0, 1214047463328000), (2, 9, 9, 0, 0, 130847337714240000), (2, 17, 1, 0, 0, 1214047463328000), (10, 1, 1, 0, 8, 1726645281177600), (10, 1, 1, 8, 0, 1726645281177600), (10, 1, 9, 0, 0, 37981026858163200), (10, 9, 1, 0, 0, 37981026858163200), (18, 1, 1, 0, 0, -75109069731225600), (3, 0, 0, 0, 17, -21087329967194400), (3, 0, 0, 8, 9, 263313405379584000), (3, 0, 0, 16, 1, 1294983960883200), (3, 0, 8, 0, 9, 2158306601472000), (3, 0, 8, 8, 1, 33669582982963200), (3, 0, 16, 0, 1, -8201565085593600), (3, 8, 0, 0, 9, 2158306601472000), (3, 8, 0, 8, 1, 33669582982963200), (3, 8, 8, 0, 1, -246910275208396800), (3, 16, 0, 0, 1, -8201565085593600), (11, 0, 0, 0, 9, 82447312176230400), (11, 0, 0, 8, 1, -58274278239744000), (11, 0, 8, 0, 1, 863322640588800), (11, 8, 0, 0, 1, 863322640588800), (19, 0, 0, 0, 1, -25899679217664000), (3, 0, 0, 1, 16, 1294983960883200), (3, 0, 0, 9, 8, 263313405379584000), (3, 0, 0, 17, 0, -21087329967194400), (3, 0, 8, 1, 8, 33669582982963200), (3, 0, 8, 9, 0, 2158306601472000), (3, 0, 16, 1, 0, -8201565085593600), (3, 8, 0, 1, 8, 33669582982963200), (3, 8, 0, 9, 0, 2158306601472000), (3, 8, 8, 1, 0, -246910275208396800), (3, 16, 0, 1, 0, -8201565085593600), (11, 0, 0, 1, 8, -58274278239744000), (11, 0, 0, 9, 0, 82447312176230400), (11, 0, 8, 1, 0, 863322640588800), (11, 8, 0, 1, 0, 863322640588800), (19, 0, 0, 1, 0, -25899679217664000), (3, 0, 1, 0, 16, 8201565085593600), (3, 0, 1, 8, 8, 246910275208396800), (3, 0, 1, 16, 0, 8201565085593600), (3, 0, 9, 0, 8, -2158306601472000), (3, 0, 9, 8, 0, -2158306601472000), (3, 0, 17, 0, 0, 21087329967194400), (3, 8, 1, 0, 8, -33669582982963200), (3, 8, 1, 8, 0, -33669582982963200), (3, 8, 9, 0, 0, -263313405379584000), (3, 16, 1, 0, 0, -1294983960883200), (11, 0, 1, 0, 8, -863322640588800), (11, 0, 1, 8, 0, -863322640588800), (11, 0, 9, 0, 0, -82447312176230400), (11, 8, 1, 0, 0, 58274278239744000), (19, 0, 1, 0, 0, 25899679217664000), (3, 1, 0, 0, 16, 8201565085593600), (3, 1, 0, 8, 8, 246910275208396800), (3, 1, 0, 16, 0, 8201565085593600), (3, 1, 8, 0, 8, -33669582982963200), (3, 1, 8, 8, 0, -33669582982963200), (3, 1, 16, 0, 0, -1294983960883200), (3, 9, 0, 0, 8, -2158306601472000), (3, 9, 0, 8, 0, -2158306601472000), (3, 9, 8, 0, 0, -263313405379584000), (3, 17, 0, 0, 0, 21087329967194400), (11, 1, 0, 0, 8, -863322640588800), (11, 1, 0, 8, 0, -863322640588800), (11, 1, 8, 0, 0, 58274278239744000), (11, 9, 0, 0, 0, -82447312176230400), (19, 1, 0, 0, 0, 25899679217664000), (4, 0, 0, 0, 16, -42734470709145600), (4, 0, 0, 8, 8, -582742782397440000), (4, 0, 0, 16, 0, -42734470709145600), (4, 0, 16, 0, 0, 42734470709145600), (4, 8, 8, 0, 0, 582742782397440000), (4, 16, 0, 0, 0, 42734470709145600), (12, 0, 0, 0, 8, 158419704548044800), (12, 0, 0, 8, 0, 158419704548044800), (12, 0, 8, 0, 0, -158419704548044800), (12, 8, 0, 0, 0, -158419704548044800)]
private def n6L4V_V3_15 : List N6L4Tag := [(17, 0, 8, 0, 9, -1), (17, 0, 9, 0, 8, 1), (17, 0, 8, 9, 0, -1), (17, 0, 9, 8, 0, 1), (17, 8, 0, 0, 9, -1), (17, 9, 0, 0, 8, 1), (17, 8, 0, 9, 0, -1), (17, 9, 0, 8, 0, 1)]
private def n6L4Vc_V3_15 : List N6L4Tag := [(17, 0, 8, 0, 9, -8)]
private def n6L4U_V3_15 : List N6L4Tag := [(0, 1, 1, 9, 9, -2602614249509400), (0, 9, 9, 1, 1, 2602614249509400), (8, 1, 1, 1, 9, -34083707013325200), (8, 1, 1, 9, 1, -34083707013325200), (8, 1, 9, 1, 1, 34083707013325200), (8, 9, 1, 1, 1, 34083707013325200), (1, 0, 1, 9, 9, 3903921374264100), (1, 8, 9, 1, 1, -3903921374264100), (9, 0, 1, 1, 9, 51125560519987800), (9, 0, 1, 9, 1, 51125560519987800), (9, 0, 9, 1, 1, -51125560519987800), (9, 8, 1, 1, 1, -18561436772659200), (17, 0, 1, 1, 1, -115685233838899200), (1, 1, 0, 9, 9, 3903921374264100), (1, 9, 8, 1, 1, -3903921374264100), (9, 1, 0, 1, 9, 51125560519987800), (9, 1, 0, 9, 1, 51125560519987800), (9, 1, 8, 1, 1, -18561436772659200), (9, 9, 0, 1, 1, -51125560519987800), (17, 1, 0, 1, 1, -115685233838899200), (1, 1, 1, 8, 9, 3903921374264100), (1, 9, 9, 0, 1, -3903921374264100), (9, 1, 1, 0, 9, 51125560519987800), (9, 1, 1, 8, 1, 18561436772659200), (9, 1, 9, 0, 1, -51125560519987800), (9, 9, 1, 0, 1, -51125560519987800), (17, 1, 1, 0, 1, 115685233838899200), (1, 1, 1, 9, 8, 3903921374264100), (1, 9, 9, 1, 0, -3903921374264100), (9, 1, 1, 1, 8, 18561436772659200), (9, 1, 1, 9, 0, 51125560519987800), (9, 1, 9, 1, 0, -51125560519987800), (9, 9, 1, 1, 0, -51125560519987800), (17, 1, 1, 1, 0, 115685233838899200), (2, 0, 0, 9, 9, -6506535623773500), (2, 8, 8, 1, 1, 3738103984936230), (10, 0, 0, 1, 9, -85900602738585600), (10, 0, 0, 9, 1, -85900602738585600), (10, 0, 8, 1, 1, 31079615061196800), (10, 8, 0, 1, 1, 31079615061196800), (18, 0, 0, 1, 1, 207197433741312000), (2, 0, 1, 8, 9, -6506535623773500), (2, 8, 9, 0, 1, 6506535623773500), (10, 0, 1, 0, 9, -87627248019763200), (10, 0, 1, 8, 1, -38417857506201600), (10, 0, 9, 0, 1, 87627248019763200), (10, 8, 1, 0, 1, 38417857506201600), (2, 0, 1, 9, 8, -6506535623773500), (2, 8, 9, 1, 0, 6506535623773500), (10, 0, 1, 1, 8, -38417857506201600), (10, 0, 1, 9, 0, -87627248019763200), (10, 0, 9, 1, 0, 87627248019763200), (10, 8, 1, 1, 0, 38417857506201600), (2, 1, 0, 8, 9, -6506535623773500), (2, 9, 8, 0, 1, 6506535623773500), (10, 1, 0, 0, 9, -87627248019763200), (10, 1, 0, 8, 1, -38417857506201600), (10, 1, 8, 0, 1, 38417857506201600), (10, 9, 0, 0, 1, 87627248019763200), (2, 1, 0, 9, 8, -6506535623773500), (2, 9, 8, 1, 0, 6506535623773500), (10, 1, 0, 1, 8, -38417857506201600), (10, 1, 0, 9, 0, -87627248019763200), (10, 1, 8, 1, 0, 38417857506201600), (10, 9, 0, 1, 0, 87627248019763200), (2, 1, 1, 8, 8, -3738103984936230), (2, 9, 9, 0, 0, 6506535623773500), (10, 1, 1, 0, 8, -31079615061196800), (10, 1, 1, 8, 0, -31079615061196800), (10, 1, 9, 0, 0, 85900602738585600), (10, 9, 1, 0, 0, 85900602738585600), (18, 1, 1, 0, 0, -207197433741312000), (3, 0, 0, 0, 17, -34812811010930400), (3, 0, 0, 8, 9, -21583066014720000), (3, 0, 0, 16, 1, 5160061960305000), (3, 0, 8, 0, 9, 24779214579634200), (3, 0, 8, 8, 1, 1726645281177600), (3, 0, 16, 0, 1, 3794032399007340), (3, 8, 0, 0, 9, 24779214579634200), (3, 8, 0, 8, 1, 1726645281177600), (3, 8, 8, 0, 1, -40144502787379200), (3, 16, 0, 0, 1, 3794032399007340), (11, 0, 0, 0, 9, 149786478142156800), (11, 0, 0, 8, 1, 55473274080570600), (11, 0, 8, 0, 1, -51799358435328000), (11, 8, 0, 0, 1, -51799358435328000), (19, 0, 0, 0, 1, -108085128337914000), (3, 0, 0, 1, 16, 5160061960305000), (3, 0, 0, 9, 8, -21583066014720000), (3, 0, 0, 17, 0, -34812811010930400), (3, 0, 8, 1, 8, 1726645281177600), (3, 0, 8, 9, 0, 24779214579634200), (3, 0, 16, 1, 0, 3794032399007340), (3, 8, 0, 1, 8, 1726645281177600), (3, 8, 0, 9, 0, 24779214579634200), (3, 8, 8, 1, 0, -40144502787379200), (3, 16, 0, 1, 0, 3794032399007340), (11, 0, 0, 1, 8, 55473274080570600), (11, 0, 0, 9, 0, 149786478142156800), (11, 0, 8, 1, 0, -51799358435328000), (11, 8, 0, 1, 0, -51799358435328000), (19, 0, 0, 1, 0, -108085128337914000), (3, 0, 1, 0, 16, -3794032399007340), (3, 0, 1, 8, 8, 40144502787379200), (3, 0, 1, 16, 0, -3794032399007340), (3, 0, 9, 0, 8, -24779214579634200), (3, 0, 9, 8, 0, -24779214579634200), (3, 0, 17, 0, 0, 34812811010930400), (3, 8, 1, 0, 8, -1726645281177600), (3, 8, 1, 8, 0, -1726645281177600), (3, 8, 9, 0, 0, 21583066014720000), (3, 16, 1, 0, 0, -5160061960305000), (11, 0, 1, 0, 8, 51799358435328000), (11, 0, 1, 8, 0, 51799358435328000), (11, 0, 9, 0, 0, -149786478142156800), (11, 8, 1, 0, 0, -55473274080570600), (19, 0, 1, 0, 0, 108085128337914000), (3, 1, 0, 0, 16, -3794032399007340), (3, 1, 0, 8, 8, 40144502787379200), (3, 1, 0, 16, 0, -3794032399007340), (3, 1, 8, 0, 8, -1726645281177600), (3, 1, 8, 8, 0, -1726645281177600), (3, 1, 16, 0, 0, -5160061960305000), (3, 9, 0, 0, 8, -24779214579634200), (3, 9, 0, 8, 0, -24779214579634200), (3, 9, 8, 0, 0, 21583066014720000), (3, 17, 0, 0, 0, 34812811010930400), (11, 1, 0, 0, 8, 51799358435328000), (11, 1, 0, 8, 0, 51799358435328000), (11, 1, 8, 0, 0, -55473274080570600), (11, 9, 0, 0, 0, -149786478142156800), (19, 1, 0, 0, 0, 108085128337914000), (4, 0, 0, 0, 16, 3372354064800000), (4, 0, 0, 8, 8, -60432584841216000), (4, 0, 0, 16, 0, 3372354064800000), (4, 0, 16, 0, 0, -3372354064800000), (4, 8, 8, 0, 0, 60432584841216000), (4, 16, 0, 0, 0, -3372354064800000), (12, 0, 0, 0, 8, 5179935843532800), (12, 0, 0, 8, 0, 5179935843532800), (12, 0, 8, 0, 0, -5179935843532800), (12, 8, 0, 0, 0, -5179935843532800)]
private def n6L4V_V3_16 : List N6L4Tag := [(17, 0, 8, 1, 8, -1), (17, 1, 8, 0, 8, 1), (17, 0, 8, 8, 1, -1), (17, 1, 8, 8, 0, 1), (17, 8, 0, 1, 8, -1), (17, 8, 1, 0, 8, 1), (17, 8, 0, 8, 1, -1), (17, 8, 1, 8, 0, 1)]
private def n6L4Vc_V3_16 : List N6L4Tag := [(17, 0, 8, 1, 8, -8)]
private def n6L4U_V3_16 : List N6L4Tag := [(0, 1, 1, 1, 17, -2859756246950400), (0, 1, 1, 9, 9, 11366199029997952), (0, 1, 1, 17, 1, -2859756246950400), (0, 1, 17, 1, 1, 2859756246950400), (0, 9, 9, 1, 1, -11366199029997952), (0, 17, 1, 1, 1, 2859756246950400), (8, 1, 1, 1, 9, -28533035330058000), (8, 1, 1, 9, 1, -28533035330058000), (8, 1, 9, 1, 1, 28533035330058000), (8, 9, 1, 1, 1, 28533035330058000), (1, 0, 1, 1, 17, 4289634370425600), (1, 0, 1, 9, 9, -17049298544996928), (1, 0, 1, 17, 1, 4289634370425600), (1, 0, 17, 1, 1, -4289634370425600), (1, 8, 9, 1, 1, 17049298544996928), (1, 16, 1, 1, 1, -4289634370425600), (9, 0, 1, 1, 9, 42799552995087000), (9, 0, 1, 9, 1, 42799552995087000), (9, 0, 9, 1, 1, -42799552995087000), (9, 8, 1, 1, 1, -40144502787379200), (17, 0, 1, 1, 1, -4316613202944000), (1, 1, 0, 1, 17, 4289634370425600), (1, 1, 0, 9, 9, -17049298544996928), (1, 1, 0, 17, 1, 4289634370425600), (1, 1, 16, 1, 1, -4289634370425600), (1, 9, 8, 1, 1, 17049298544996928), (1, 17, 0, 1, 1, -4289634370425600), (9, 1, 0, 1, 9, 42799552995087000), (9, 1, 0, 9, 1, 42799552995087000), (9, 1, 8, 1, 1, -40144502787379200), (9, 9, 0, 1, 1, -42799552995087000), (17, 1, 0, 1, 1, -4316613202944000), (1, 1, 1, 0, 17, 4289634370425600), (1, 1, 1, 8, 9, -17049298544996928), (1, 1, 1, 16, 1, 4289634370425600), (1, 1, 17, 0, 1, -4289634370425600), (1, 9, 9, 0, 1, 17049298544996928), (1, 17, 1, 0, 1, -4289634370425600), (9, 1, 1, 0, 9, 42799552995087000), (9, 1, 1, 8, 1, 40144502787379200), (9, 1, 9, 0, 1, -42799552995087000), (9, 9, 1, 0, 1, -42799552995087000), (17, 1, 1, 0, 1, 4316613202944000), (1, 1, 1, 1, 16, 4289634370425600), (1, 1, 1, 9, 8, -17049298544996928), (1, 1, 1, 17, 0, 4289634370425600), (1, 1, 17, 1, 0, -4289634370425600), (1, 9, 9, 1, 0, 17049298544996928), (1, 17, 1, 1, 0, -4289634370425600), (9, 1, 1, 1, 8, 40144502787379200), (9, 1, 1, 9, 0, 42799552995087000), (9, 1, 9, 1, 0, -42799552995087000), (9, 9, 1, 1, 0, -42799552995087000), (17, 1, 1, 1, 0, 4316613202944000), (2, 0, 0, 1, 17, -7149390617376000), (2, 0, 0, 9, 9, 28415497574994880), (2, 0, 0, 17, 1, -7149390617376000), (2, 0, 16, 1, 1, 7149390617376000), (2, 8, 8, 1, 1, -43553487541021038), (2, 16, 0, 1, 1, 7149390617376000), (10, 0, 0, 1, 9, -57842616919449600), (10, 0, 0, 9, 1, -57842616919449600), (10, 0, 8, 1, 1, 86763925379174400), (10, 8, 0, 1, 1, 86763925379174400), (18, 0, 0, 1, 1, -23309711295897600), (2, 0, 1, 0, 17, -7149390617376000), (2, 0, 1, 8, 9, 28415497574994880), (2, 0, 1, 16, 1, -7149390617376000), (2, 0, 17, 0, 1, 7149390617376000), (2, 8, 9, 0, 1, -28415497574994880), (2, 16, 1, 0, 1, 7149390617376000), (10, 0, 1, 0, 9, -38417857506201600), (10, 0, 1, 8, 1, -83742296137113600), (10, 0, 9, 0, 1, 38417857506201600), (10, 8, 1, 0, 1, 83742296137113600), (2, 0, 1, 1, 16, -7149390617376000), (2, 0, 1, 9, 8, 28415497574994880), (2, 0, 1, 17, 0, -7149390617376000), (2, 0, 17, 1, 0, 7149390617376000), (2, 8, 9, 1, 0, -28415497574994880), (2, 16, 1, 1, 0, 7149390617376000), (10, 0, 1, 1, 8, -83742296137113600), (10, 0, 1, 9, 0, -38417857506201600), (10, 0, 9, 1, 0, 38417857506201600), (10, 8, 1, 1, 0, 83742296137113600), (2, 1, 0, 0, 17, -7149390617376000), (2, 1, 0, 8, 9, 28415497574994880), (2, 1, 0, 16, 1, -7149390617376000), (2, 1, 16, 0, 1, 7149390617376000), (2, 9, 8, 0, 1, -28415497574994880), (2, 17, 0, 0, 1, 7149390617376000), (10, 1, 0, 0, 9, -38417857506201600), (10, 1, 0, 8, 1, -83742296137113600), (10, 1, 8, 0, 1, 83742296137113600), (10, 9, 0, 0, 1, 38417857506201600), (2, 1, 0, 1, 16, -7149390617376000), (2, 1, 0, 9, 8, 28415497574994880), (2, 1, 0, 17, 0, -7149390617376000), (2, 1, 16, 1, 0, 7149390617376000), (2, 9, 8, 1, 0, -28415497574994880), (2, 17, 0, 1, 0, 7149390617376000), (10, 1, 0, 1, 8, -83742296137113600), (10, 1, 0, 9, 0, -38417857506201600), (10, 1, 8, 1, 0, 83742296137113600), (10, 9, 0, 1, 0, 38417857506201600), (2, 1, 1, 0, 16, -7149390617376000), (2, 1, 1, 8, 8, 43553487541021038), (2, 1, 1, 16, 0, -7149390617376000), (2, 1, 17, 0, 0, 7149390617376000), (2, 9, 9, 0, 0, -28415497574994880), (2, 17, 1, 0, 0, 7149390617376000), (10, 1, 1, 0, 8, -86763925379174400), (10, 1, 1, 8, 0, -86763925379174400), (10, 1, 9, 0, 0, 57842616919449600), (10, 9, 1, 0, 0, 57842616919449600), (18, 1, 1, 0, 0, 23309711295897600), (3, 0, 0, 0, 17, -6906581124710400), (3, 0, 0, 8, 9, -138131622494208000), (3, 0, 0, 16, 1, 22421738108478660), (3, 0, 8, 0, 9, 52662681075916800), (3, 0, 8, 8, 1, 2262006488964600), (3, 0, 16, 0, 1, -11223134281541490), (3, 8, 0, 0, 9, 52662681075916800), (3, 8, 0, 8, 1, 2262006488964600), (3, 8, 8, 0, 1, 15971468850892800), (3, 16, 0, 0, 1, -11223134281541490), (11, 0, 0, 0, 9, 31079615061196800), (11, 0, 0, 8, 1, 135109993252147200), (11, 0, 8, 0, 1, -98850442347417600), (11, 8, 0, 0, 1, -98850442347417600), (19, 0, 0, 0, 1, 21583066014720000), (3, 0, 0, 1, 16, 22421738108478660), (3, 0, 0, 9, 8, -138131622494208000), (3, 0, 0, 17, 0, -6906581124710400), (3, 0, 8, 1, 8, 2262006488964600), (3, 0, 8, 9, 0, 52662681075916800), (3, 0, 16, 1, 0, -11223134281541490), (3, 8, 0, 1, 8, 2262006488964600), (3, 8, 0, 9, 0, 52662681075916800), (3, 8, 8, 1, 0, 15971468850892800), (3, 16, 0, 1, 0, -11223134281541490), (11, 0, 0, 1, 8, 135109993252147200), (11, 0, 0, 9, 0, 31079615061196800), (11, 0, 8, 1, 0, -98850442347417600), (11, 8, 0, 1, 0, -98850442347417600), (19, 0, 0, 1, 0, 21583066014720000), (3, 0, 1, 0, 16, 11223134281541490), (3, 0, 1, 8, 8, -15971468850892800), (3, 0, 1, 16, 0, 11223134281541490), (3, 0, 9, 0, 8, -52662681075916800), (3, 0, 9, 8, 0, -52662681075916800), (3, 0, 17, 0, 0, 6906581124710400), (3, 8, 1, 0, 8, -2262006488964600), (3, 8, 1, 8, 0, -2262006488964600), (3, 8, 9, 0, 0, 138131622494208000), (3, 16, 1, 0, 0, -22421738108478660), (11, 0, 1, 0, 8, 98850442347417600), (11, 0, 1, 8, 0, 98850442347417600), (11, 0, 9, 0, 0, -31079615061196800), (11, 8, 1, 0, 0, -135109993252147200), (19, 0, 1, 0, 0, -21583066014720000), (3, 1, 0, 0, 16, 11223134281541490), (3, 1, 0, 8, 8, -15971468850892800), (3, 1, 0, 16, 0, 11223134281541490), (3, 1, 8, 0, 8, -2262006488964600), (3, 1, 8, 8, 0, -2262006488964600), (3, 1, 16, 0, 0, -22421738108478660), (3, 9, 0, 0, 8, -52662681075916800), (3, 9, 0, 8, 0, -52662681075916800), (3, 9, 8, 0, 0, 138131622494208000), (3, 17, 0, 0, 0, 6906581124710400), (11, 1, 0, 0, 8, 98850442347417600), (11, 1, 0, 8, 0, 98850442347417600), (11, 1, 8, 0, 0, -135109993252147200), (11, 9, 0, 0, 0, -31079615061196800), (19, 1, 0, 0, 0, -21583066014720000), (4, 0, 0, 0, 16, -26331340537958400), (4, 0, 0, 8, 8, 99282103667712000), (4, 0, 0, 16, 0, -26331340537958400), (4, 0, 16, 0, 0, 26331340537958400), (4, 8, 8, 0, 0, -99282103667712000), (4, 16, 0, 0, 0, 26331340537958400), (12, 0, 0, 0, 8, -15539807530598400), (12, 0, 0, 8, 0, -15539807530598400), (12, 0, 8, 0, 0, 15539807530598400), (12, 8, 0, 0, 0, 15539807530598400)]
private def n6L4V_V3_17 : List N6L4Tag := [(25, 0, 1, 0, 8, -1), (25, 1, 0, 0, 8, -1), (25, 0, 1, 8, 0, -1), (25, 1, 0, 8, 0, -1), (25, 0, 8, 0, 1, 1), (25, 0, 8, 1, 0, 1), (25, 8, 0, 0, 1, 1), (25, 8, 0, 1, 0, 1)]
private def n6L4Vc_V3_17 : List N6L4Tag := [(25, 0, 1, 0, 8, -8)]
private def n6L4U_V3_17 : List N6L4Tag := [(0, 1, 1, 1, 17, 1915497108806400), (0, 1, 1, 9, 9, 2482052591692800), (0, 1, 1, 17, 1, 1915497108806400), (0, 1, 17, 1, 1, -1915497108806400), (0, 9, 9, 1, 1, -2482052591692800), (0, 17, 1, 1, 1, -1915497108806400), (8, 1, 1, 1, 9, -41223656088115200), (8, 1, 1, 9, 1, -41223656088115200), (8, 1, 9, 1, 1, 41223656088115200), (8, 9, 1, 1, 1, 41223656088115200), (1, 0, 1, 1, 17, -2873245663209600), (1, 0, 1, 9, 9, -3723078887539200), (1, 0, 1, 17, 1, -2873245663209600), (1, 0, 17, 1, 1, 2873245663209600), (1, 8, 9, 1, 1, 3723078887539200), (1, 16, 1, 1, 1, 2873245663209600), (9, 0, 1, 1, 9, 61835484132172800), (9, 0, 1, 9, 1, 61835484132172800), (9, 0, 9, 1, 1, -61835484132172800), (9, 8, 1, 1, 1, -48777729193267200), (17, 0, 1, 1, 1, -74245747090636800), (1, 1, 0, 1, 17, -2873245663209600), (1, 1, 0, 9, 9, -3723078887539200), (1, 1, 0, 17, 1, -2873245663209600), (1, 1, 16, 1, 1, 2873245663209600), (1, 9, 8, 1, 1, 3723078887539200), (1, 17, 0, 1, 1, 2873245663209600), (9, 1, 0, 1, 9, 61835484132172800), (9, 1, 0, 9, 1, 61835484132172800), (9, 1, 8, 1, 1, -48777729193267200), (9, 9, 0, 1, 1, -61835484132172800), (17, 1, 0, 1, 1, -74245747090636800), (1, 1, 1, 0, 17, -2873245663209600), (1, 1, 1, 8, 9, -3723078887539200), (1, 1, 1, 16, 1, -2873245663209600), (1, 1, 17, 0, 1, 2873245663209600), (1, 9, 9, 0, 1, 3723078887539200), (1, 17, 1, 0, 1, 2873245663209600), (9, 1, 1, 0, 9, 61835484132172800), (9, 1, 1, 8, 1, 48777729193267200), (9, 1, 9, 0, 1, -61835484132172800), (9, 9, 1, 0, 1, -61835484132172800), (17, 1, 1, 0, 1, 74245747090636800), (1, 1, 1, 1, 16, -2873245663209600), (1, 1, 1, 9, 8, -3723078887539200), (1, 1, 1, 17, 0, -2873245663209600), (1, 1, 17, 1, 0, 2873245663209600), (1, 9, 9, 1, 0, 3723078887539200), (1, 17, 1, 1, 0, 2873245663209600), (9, 1, 1, 1, 8, 48777729193267200), (9, 1, 1, 9, 0, 61835484132172800), (9, 1, 9, 1, 0, -61835484132172800), (9, 9, 1, 1, 0, -61835484132172800), (17, 1, 1, 1, 0, 74245747090636800), (2, 0, 0, 1, 17, 4788742772016000), (2, 0, 0, 9, 9, 6205131479232000), (2, 0, 0, 17, 1, 4788742772016000), (2, 0, 16, 1, 1, -4788742772016000), (2, 8, 8, 1, 1, -48346067872972800), (2, 16, 0, 1, 1, -4788742772016000), (10, 0, 0, 1, 9, -108346991393894400), (10, 0, 0, 9, 1, -108346991393894400), (10, 0, 8, 1, 1, 164509169311540560), (10, 8, 0, 1, 1, 164509169311540560), (18, 0, 0, 1, 1, 16403130171187200), (2, 0, 1, 0, 17, 4788742772016000), (2, 0, 1, 8, 9, 6205131479232000), (2, 0, 1, 16, 1, 4788742772016000), (2, 0, 17, 0, 1, -4788742772016000), (2, 8, 9, 0, 1, -6205131479232000), (2, 16, 1, 0, 1, -4788742772016000), (10, 0, 1, 0, 9, -51799358435328000), (10, 0, 1, 8, 1, -98850442347417600), (10, 0, 9, 0, 1, 51799358435328000), (10, 8, 1, 0, 1, 98850442347417600), (2, 0, 1, 1, 16, 4788742772016000), (2, 0, 1, 9, 8, 6205131479232000), (2, 0, 1, 17, 0, 4788742772016000), (2, 0, 17, 1, 0, -4788742772016000), (2, 8, 9, 1, 0, -6205131479232000), (2, 16, 1, 1, 0, -4788742772016000), (10, 0, 1, 1, 8, -98850442347417600), (10, 0, 1, 9, 0, -51799358435328000), (10, 0, 9, 1, 0, 51799358435328000), (10, 8, 1, 1, 0, 98850442347417600), (2, 1, 0, 0, 17, 4788742772016000), (2, 1, 0, 8, 9, 6205131479232000), (2, 1, 0, 16, 1, 4788742772016000), (2, 1, 16, 0, 1, -4788742772016000), (2, 9, 8, 0, 1, -6205131479232000), (2, 17, 0, 0, 1, -4788742772016000), (10, 1, 0, 0, 9, -51799358435328000), (10, 1, 0, 8, 1, -98850442347417600), (10, 1, 8, 0, 1, 98850442347417600), (10, 9, 0, 0, 1, 51799358435328000), (2, 1, 0, 1, 16, 4788742772016000), (2, 1, 0, 9, 8, 6205131479232000), (2, 1, 0, 17, 0, 4788742772016000), (2, 1, 16, 1, 0, -4788742772016000), (2, 9, 8, 1, 0, -6205131479232000), (2, 17, 0, 1, 0, -4788742772016000), (10, 1, 0, 1, 8, -98850442347417600), (10, 1, 0, 9, 0, -51799358435328000), (10, 1, 8, 1, 0, 98850442347417600), (10, 9, 0, 1, 0, 51799358435328000), (2, 1, 1, 0, 16, 4788742772016000), (2, 1, 1, 8, 8, 48346067872972800), (2, 1, 1, 16, 0, 4788742772016000), (2, 1, 17, 0, 0, -4788742772016000), (2, 9, 9, 0, 0, -6205131479232000), (2, 17, 1, 0, 0, -4788742772016000), (10, 1, 1, 0, 8, -164509169311540560), (10, 1, 1, 8, 0, -164509169311540560), (10, 1, 9, 0, 0, 108346991393894400), (10, 9, 1, 0, 0, 108346991393894400), (18, 1, 1, 0, 0, -16403130171187200), (3, 0, 0, 0, 17, -32806260342374400), (3, 0, 0, 8, 9, -84173957457408000), (3, 0, 0, 16, 1, -7338242445004800), (3, 0, 8, 0, 9, 67339165965926400), (3, 0, 8, 8, 1, 7769903765299200), (3, 0, 16, 0, 1, 20719743374131200), (3, 8, 0, 0, 9, 67339165965926400), (3, 8, 0, 8, 1, 7769903765299200), (3, 8, 8, 0, 1, 863322640588800), (3, 16, 0, 0, 1, 20719743374131200), (11, 0, 0, 0, 9, 74677408410931200), (11, 0, 0, 8, 1, 146333187579801600), (11, 0, 8, 0, 1, -181297754523648000), (11, 8, 0, 0, 1, -181297754523648000), (19, 0, 0, 0, 1, 57410955599155200), (3, 0, 0, 1, 16, -7338242445004800), (3, 0, 0, 9, 8, -84173957457408000), (3, 0, 0, 17, 0, -32806260342374400), (3, 0, 8, 1, 8, 7769903765299200), (3, 0, 8, 9, 0, 67339165965926400), (3, 0, 16, 1, 0, 20719743374131200), (3, 8, 0, 1, 8, 7769903765299200), (3, 8, 0, 9, 0, 67339165965926400), (3, 8, 8, 1, 0, 863322640588800), (3, 16, 0, 1, 0, 20719743374131200), (11, 0, 0, 1, 8, 146333187579801600), (11, 0, 0, 9, 0, 74677408410931200), (11, 0, 8, 1, 0, -181297754523648000), (11, 8, 0, 1, 0, -181297754523648000), (19, 0, 0, 1, 0, 57410955599155200), (3, 0, 1, 0, 16, -20719743374131200), (3, 0, 1, 8, 8, -863322640588800), (3, 0, 1, 16, 0, -20719743374131200), (3, 0, 9, 0, 8, -67339165965926400), (3, 0, 9, 8, 0, -67339165965926400), (3, 0, 17, 0, 0, 32806260342374400), (3, 8, 1, 0, 8, -7769903765299200), (3, 8, 1, 8, 0, -7769903765299200), (3, 8, 9, 0, 0, 84173957457408000), (3, 16, 1, 0, 0, 7338242445004800), (11, 0, 1, 0, 8, 181297754523648000), (11, 0, 1, 8, 0, 181297754523648000), (11, 0, 9, 0, 0, -74677408410931200), (11, 8, 1, 0, 0, -146333187579801600), (19, 0, 1, 0, 0, -57410955599155200), (3, 1, 0, 0, 16, -20719743374131200), (3, 1, 0, 8, 8, -863322640588800), (3, 1, 0, 16, 0, -20719743374131200), (3, 1, 8, 0, 8, -7769903765299200), (3, 1, 8, 8, 0, -7769903765299200), (3, 1, 16, 0, 0, 7338242445004800), (3, 9, 0, 0, 8, -67339165965926400), (3, 9, 0, 8, 0, -67339165965926400), (3, 9, 8, 0, 0, 84173957457408000), (3, 17, 0, 0, 0, 32806260342374400), (11, 1, 0, 0, 8, 181297754523648000), (11, 1, 0, 8, 0, 181297754523648000), (11, 1, 8, 0, 0, -146333187579801600), (11, 9, 0, 0, 0, -74677408410931200), (19, 1, 0, 0, 0, -57410955599155200), (4, 0, 0, 0, 16, 48777729193267200), (4, 0, 0, 8, 8, 48346067872972800), (4, 0, 0, 16, 0, 48777729193267200), (4, 0, 16, 0, 0, -48777729193267200), (4, 8, 8, 0, 0, -48346067872972800), (4, 16, 0, 0, 0, -48777729193267200), (12, 0, 0, 0, 8, -102735394230067200), (12, 0, 0, 8, 0, -102735394230067200), (12, 0, 8, 0, 0, 102735394230067200), (12, 8, 0, 0, 0, 102735394230067200)]
private def n6L4V_V3_18 : List N6L4Tag := [(24, 0, 2, 0, 8, -1), (24, 2, 0, 0, 8, -1), (24, 0, 2, 8, 0, -1), (24, 2, 0, 8, 0, -1), (24, 0, 8, 0, 2, 1), (24, 0, 8, 2, 0, 1), (24, 8, 0, 0, 2, 1), (24, 8, 0, 2, 0, 1)]
private def n6L4Vc_V3_18 : List N6L4Tag := [(24, 0, 2, 0, 8, -8)]
private def n6L4U_V3_18 : List N6L4Tag := [(0, 1, 1, 1, 17, -18572677952875200), (0, 1, 1, 9, 9, -1875028860028800), (0, 1, 1, 17, 1, -18572677952875200), (0, 1, 17, 1, 1, 18572677952875200), (0, 9, 9, 1, 1, 1875028860028800), (0, 17, 1, 1, 1, 18572677952875200), (8, 1, 1, 1, 9, 2358961668327600), (8, 1, 1, 9, 1, 2358961668327600), (8, 1, 9, 1, 1, -2358961668327600), (8, 9, 1, 1, 1, -2358961668327600), (1, 0, 1, 1, 17, 27859016929312800), (1, 0, 1, 9, 9, 2812543290043200), (1, 0, 1, 17, 1, 27859016929312800), (1, 0, 17, 1, 1, -27859016929312800), (1, 8, 9, 1, 1, -2812543290043200), (1, 16, 1, 1, 1, -27859016929312800), (9, 0, 1, 1, 9, -3538442502491400), (9, 0, 1, 9, 1, -3538442502491400), (9, 0, 9, 1, 1, 3538442502491400), (9, 8, 1, 1, 1, -15085382820366600), (17, 0, 1, 1, 1, 58975727885222400), (1, 1, 0, 1, 17, 27859016929312800), (1, 1, 0, 9, 9, 2812543290043200), (1, 1, 0, 17, 1, 27859016929312800), (1, 1, 16, 1, 1, -27859016929312800), (1, 9, 8, 1, 1, -2812543290043200), (1, 17, 0, 1, 1, -27859016929312800), (9, 1, 0, 1, 9, -3538442502491400), (9, 1, 0, 9, 1, -3538442502491400), (9, 1, 8, 1, 1, -15085382820366600), (9, 9, 0, 1, 1, 3538442502491400), (17, 1, 0, 1, 1, 58975727885222400), (1, 1, 1, 0, 17, 27859016929312800), (1, 1, 1, 8, 9, 2812543290043200), (1, 1, 1, 16, 1, 27859016929312800), (1, 1, 17, 0, 1, -27859016929312800), (1, 9, 9, 0, 1, -2812543290043200), (1, 17, 1, 0, 1, -27859016929312800), (9, 1, 1, 0, 9, -3538442502491400), (9, 1, 1, 8, 1, 15085382820366600), (9, 1, 9, 0, 1, 3538442502491400), (9, 9, 1, 0, 1, 3538442502491400), (17, 1, 1, 0, 1, -58975727885222400), (1, 1, 1, 1, 16, 27859016929312800), (1, 1, 1, 9, 8, 2812543290043200), (1, 1, 1, 17, 0, 27859016929312800), (1, 1, 17, 1, 0, -27859016929312800), (1, 9, 9, 1, 0, -2812543290043200), (1, 17, 1, 1, 0, -27859016929312800), (9, 1, 1, 1, 8, 15085382820366600), (9, 1, 1, 9, 0, -3538442502491400), (9, 1, 9, 1, 0, 3538442502491400), (9, 9, 1, 1, 0, 3538442502491400), (17, 1, 1, 1, 0, -58975727885222400), (2, 0, 0, 1, 17, -46431694882188000), (2, 0, 0, 9, 9, -4687572150072000), (2, 0, 0, 17, 1, -46431694882188000), (2, 0, 16, 1, 1, 46431694882188000), (2, 8, 8, 1, 1, 3779604755599820), (2, 16, 0, 1, 1, 46431694882188000), (10, 0, 0, 1, 9, 17844903622835520), (10, 0, 0, 9, 1, 17844903622835520), (10, 0, 8, 1, 1, -10685390342609220), (10, 8, 0, 1, 1, -10685390342609220), (18, 0, 0, 1, 1, -58682333081584800), (2, 0, 1, 0, 17, -46431694882188000), (2, 0, 1, 8, 9, -4687572150072000), (2, 0, 1, 16, 1, -46431694882188000), (2, 0, 17, 0, 1, 46431694882188000), (2, 8, 9, 0, 1, 4687572150072000), (2, 16, 1, 0, 1, 46431694882188000), (10, 0, 1, 0, 9, 3794032399007340), (10, 0, 1, 8, 1, -11223134281541490), (10, 0, 9, 0, 1, -3794032399007340), (10, 8, 1, 0, 1, 11223134281541490), (2, 0, 1, 1, 16, -46431694882188000), (2, 0, 1, 9, 8, -4687572150072000), (2, 0, 1, 17, 0, -46431694882188000), (2, 0, 17, 1, 0, 46431694882188000), (2, 8, 9, 1, 0, 4687572150072000), (2, 16, 1, 1, 0, 46431694882188000), (10, 0, 1, 1, 8, -11223134281541490), (10, 0, 1, 9, 0, 3794032399007340), (10, 0, 9, 1, 0, -3794032399007340), (10, 8, 1, 1, 0, 11223134281541490), (2, 1, 0, 0, 17, -46431694882188000), (2, 1, 0, 8, 9, -4687572150072000), (2, 1, 0, 16, 1, -46431694882188000), (2, 1, 16, 0, 1, 46431694882188000), (2, 9, 8, 0, 1, 4687572150072000), (2, 17, 0, 0, 1, 46431694882188000), (10, 1, 0, 0, 9, 3794032399007340), (10, 1, 0, 8, 1, -11223134281541490), (10, 1, 8, 0, 1, 11223134281541490), (10, 9, 0, 0, 1, -3794032399007340), (2, 1, 0, 1, 16, -46431694882188000), (2, 1, 0, 9, 8, -4687572150072000), (2, 1, 0, 17, 0, -46431694882188000), (2, 1, 16, 1, 0, 46431694882188000), (2, 9, 8, 1, 0, 4687572150072000), (2, 17, 0, 1, 0, 46431694882188000), (10, 1, 0, 1, 8, -11223134281541490), (10, 1, 0, 9, 0, 3794032399007340), (10, 1, 8, 1, 0, 11223134281541490), (10, 9, 0, 1, 0, -3794032399007340), (2, 1, 1, 0, 16, -46431694882188000), (2, 1, 1, 8, 8, -3779604755599820), (2, 1, 1, 16, 0, -46431694882188000), (2, 1, 17, 0, 0, 46431694882188000), (2, 9, 9, 0, 0, 4687572150072000), (2, 17, 1, 0, 0, 46431694882188000), (10, 1, 1, 0, 8, 10685390342609220), (10, 1, 1, 8, 0, 10685390342609220), (10, 1, 9, 0, 0, -17844903622835520), (10, 9, 1, 0, 0, -17844903622835520), (18, 1, 1, 0, 0, 58682333081584800), (3, 0, 0, 0, 17, 91943861222707200), (3, 0, 0, 8, 9, -8921074500307200), (3, 0, 0, 16, 1, 99713764988006400), (3, 0, 8, 0, 9, 16105237307323020), (3, 0, 8, 8, 1, -3453290562355200), (3, 0, 16, 0, 1, -108346991393894400), (3, 8, 0, 0, 9, 16105237307323020), (3, 8, 0, 8, 1, -3453290562355200), (3, 8, 8, 0, 1, -8201565085593600), (3, 16, 0, 0, 1, -108346991393894400), (11, 0, 0, 0, 9, -38849518826496000), (11, 0, 0, 8, 1, 15509993317770540), (11, 0, 8, 0, 1, 20719743374131200), (11, 8, 0, 0, 1, 20719743374131200), (19, 0, 0, 0, 1, -3884951882649600), (3, 0, 0, 1, 16, 99713764988006400), (3, 0, 0, 9, 8, -8921074500307200), (3, 0, 0, 17, 0, 91943861222707200), (3, 0, 8, 1, 8, -3453290562355200), (3, 0, 8, 9, 0, 16105237307323020), (3, 0, 16, 1, 0, -108346991393894400), (3, 8, 0, 1, 8, -3453290562355200), (3, 8, 0, 9, 0, 16105237307323020), (3, 8, 8, 1, 0, -8201565085593600), (3, 16, 0, 1, 0, -108346991393894400), (11, 0, 0, 1, 8, 15509993317770540), (11, 0, 0, 9, 0, -38849518826496000), (11, 0, 8, 1, 0, 20719743374131200), (11, 8, 0, 1, 0, 20719743374131200), (19, 0, 0, 1, 0, -3884951882649600), (3, 0, 1, 0, 16, 108346991393894400), (3, 0, 1, 8, 8, 8201565085593600), (3, 0, 1, 16, 0, 108346991393894400), (3, 0, 9, 0, 8, -16105237307323020), (3, 0, 9, 8, 0, -16105237307323020), (3, 0, 17, 0, 0, -91943861222707200), (3, 8, 1, 0, 8, 3453290562355200), (3, 8, 1, 8, 0, 3453290562355200), (3, 8, 9, 0, 0, 8921074500307200), (3, 16, 1, 0, 0, -99713764988006400), (11, 0, 1, 0, 8, -20719743374131200), (11, 0, 1, 8, 0, -20719743374131200), (11, 0, 9, 0, 0, 38849518826496000), (11, 8, 1, 0, 0, -15509993317770540), (19, 0, 1, 0, 0, 3884951882649600), (3, 1, 0, 0, 16, 108346991393894400), (3, 1, 0, 8, 8, 8201565085593600), (3, 1, 0, 16, 0, 108346991393894400), (3, 1, 8, 0, 8, 3453290562355200), (3, 1, 8, 8, 0, 3453290562355200), (3, 1, 16, 0, 0, -99713764988006400), (3, 9, 0, 0, 8, -16105237307323020), (3, 9, 0, 8, 0, -16105237307323020), (3, 9, 8, 0, 0, 8921074500307200), (3, 17, 0, 0, 0, -91943861222707200), (11, 1, 0, 0, 8, -20719743374131200), (11, 1, 0, 8, 0, -20719743374131200), (11, 1, 8, 0, 0, -15509993317770540), (11, 9, 0, 0, 0, 38849518826496000), (19, 1, 0, 0, 0, 3884951882649600), (4, 0, 0, 0, 16, -227917177115443200), (4, 0, 0, 8, 8, -66475843325337600), (4, 0, 0, 16, 0, -227917177115443200), (4, 0, 16, 0, 0, 227917177115443200), (4, 8, 8, 0, 0, 66475843325337600), (4, 16, 0, 0, 0, 227917177115443200), (12, 0, 0, 0, 8, 136836638533324800), (12, 0, 0, 8, 0, 136836638533324800), (12, 0, 8, 0, 0, -136836638533324800), (12, 8, 0, 0, 0, -136836638533324800)]
private def n6L4V_V3_19 : List N6L4Tag := [(24, 0, 1, 0, 9, -1), (24, 1, 0, 0, 9, -1), (24, 0, 1, 9, 0, -1), (24, 1, 0, 9, 0, -1), (24, 0, 9, 0, 1, 1), (24, 0, 9, 1, 0, 1), (24, 9, 0, 0, 1, 1), (24, 9, 0, 1, 0, 1)]
private def n6L4Vc_V3_19 : List N6L4Tag := [(24, 0, 1, 0, 9, -8)]
private def n6L4U_V3_19 : List N6L4Tag := [(0, 1, 1, 1, 17, 3223642388797698), (0, 1, 1, 9, 9, -3997738849606404), (0, 1, 1, 17, 1, 3223642388797698), (0, 1, 17, 1, 1, -3223642388797698), (0, 9, 9, 1, 1, 3997738849606404), (0, 17, 1, 1, 1, -3223642388797698), (8, 1, 1, 1, 9, 17916655995396480), (8, 1, 1, 9, 1, 17916655995396480), (8, 1, 9, 1, 1, -17916655995396480), (8, 9, 1, 1, 1, -17916655995396480), (1, 0, 1, 1, 17, -4835463583196547), (1, 0, 1, 9, 9, 5996608274409606), (1, 0, 1, 17, 1, -4835463583196547), (1, 0, 17, 1, 1, 4835463583196547), (1, 8, 9, 1, 1, -5996608274409606), (1, 16, 1, 1, 1, 4835463583196547), (9, 0, 1, 1, 9, -26874983993094720), (9, 0, 1, 9, 1, -26874983993094720), (9, 0, 9, 1, 1, 26874983993094720), (9, 8, 1, 1, 1, 28693792016961120), (17, 0, 1, 1, 1, -9332979859375200), (1, 1, 0, 1, 17, -4835463583196547), (1, 1, 0, 9, 9, 5996608274409606), (1, 1, 0, 17, 1, -4835463583196547), (1, 1, 16, 1, 1, 4835463583196547), (1, 9, 8, 1, 1, -5996608274409606), (1, 17, 0, 1, 1, 4835463583196547), (9, 1, 0, 1, 9, -26874983993094720), (9, 1, 0, 9, 1, -26874983993094720), (9, 1, 8, 1, 1, 28693792016961120), (9, 9, 0, 1, 1, 26874983993094720), (17, 1, 0, 1, 1, -9332979859375200), (1, 1, 1, 0, 17, -4835463583196547), (1, 1, 1, 8, 9, 5996608274409606), (1, 1, 1, 16, 1, -4835463583196547), (1, 1, 17, 0, 1, 4835463583196547), (1, 9, 9, 0, 1, -5996608274409606), (1, 17, 1, 0, 1, 4835463583196547), (9, 1, 1, 0, 9, -26874983993094720), (9, 1, 1, 8, 1, -28693792016961120), (9, 1, 9, 0, 1, 26874983993094720), (9, 9, 1, 0, 1, 26874983993094720), (17, 1, 1, 0, 1, 9332979859375200), (1, 1, 1, 1, 16, -4835463583196547), (1, 1, 1, 9, 8, 5996608274409606), (1, 1, 1, 17, 0, -4835463583196547), (1, 1, 17, 1, 0, 4835463583196547), (1, 9, 9, 1, 0, -5996608274409606), (1, 17, 1, 1, 0, 4835463583196547), (9, 1, 1, 1, 8, -28693792016961120), (9, 1, 1, 9, 0, -26874983993094720), (9, 1, 9, 1, 0, 26874983993094720), (9, 9, 1, 1, 0, 26874983993094720), (17, 1, 1, 1, 0, 9332979859375200), (2, 0, 0, 1, 17, 8059105971994245), (2, 0, 0, 9, 9, -9994347124016010), (2, 0, 0, 17, 1, 8059105971994245), (2, 0, 16, 1, 1, -8059105971994245), (2, 8, 8, 1, 1, 23309711295897600), (2, 16, 0, 1, 1, -8059105971994245), (10, 0, 0, 1, 9, 39712841467084800), (10, 0, 0, 9, 1, 39712841467084800), (10, 0, 8, 1, 1, -62159230122393600), (10, 8, 0, 1, 1, -62159230122393600), (18, 0, 0, 1, 1, 39332209535677800), (2, 0, 1, 0, 17, 8059105971994245), (2, 0, 1, 8, 9, -9994347124016010), (2, 0, 1, 16, 1, 8059105971994245), (2, 0, 17, 0, 1, -8059105971994245), (2, 8, 9, 0, 1, 9994347124016010), (2, 16, 1, 0, 1, -8059105971994245), (10, 0, 1, 0, 9, 24779214579634200), (10, 0, 1, 8, 1, 52662681075916800), (10, 0, 9, 0, 1, -24779214579634200), (10, 8, 1, 0, 1, -52662681075916800), (2, 0, 1, 1, 16, 8059105971994245), (2, 0, 1, 9, 8, -9994347124016010), (2, 0, 1, 17, 0, 8059105971994245), (2, 0, 17, 1, 0, -8059105971994245), (2, 8, 9, 1, 0, 9994347124016010), (2, 16, 1, 1, 0, -8059105971994245), (10, 0, 1, 1, 8, 52662681075916800), (10, 0, 1, 9, 0, 24779214579634200), (10, 0, 9, 1, 0, -24779214579634200), (10, 8, 1, 1, 0, -52662681075916800), (2, 1, 0, 0, 17, 8059105971994245), (2, 1, 0, 8, 9, -9994347124016010), (2, 1, 0, 16, 1, 8059105971994245), (2, 1, 16, 0, 1, -8059105971994245), (2, 9, 8, 0, 1, 9994347124016010), (2, 17, 0, 0, 1, -8059105971994245), (10, 1, 0, 0, 9, 24779214579634200), (10, 1, 0, 8, 1, 52662681075916800), (10, 1, 8, 0, 1, -52662681075916800), (10, 9, 0, 0, 1, -24779214579634200), (2, 1, 0, 1, 16, 8059105971994245), (2, 1, 0, 9, 8, -9994347124016010), (2, 1, 0, 17, 0, 8059105971994245), (2, 1, 16, 1, 0, -8059105971994245), (2, 9, 8, 1, 0, 9994347124016010), (2, 17, 0, 1, 0, -8059105971994245), (10, 1, 0, 1, 8, 52662681075916800), (10, 1, 0, 9, 0, 24779214579634200), (10, 1, 8, 1, 0, -52662681075916800), (10, 9, 0, 1, 0, -24779214579634200), (2, 1, 1, 0, 16, 8059105971994245), (2, 1, 1, 8, 8, -23309711295897600), (2, 1, 1, 16, 0, 8059105971994245), (2, 1, 17, 0, 0, -8059105971994245), (2, 9, 9, 0, 0, 9994347124016010), (2, 17, 1, 0, 0, -8059105971994245), (10, 1, 1, 0, 8, 62159230122393600), (10, 1, 1, 8, 0, 62159230122393600), (10, 1, 9, 0, 0, -39712841467084800), (10, 9, 1, 0, 0, -39712841467084800), (18, 1, 1, 0, 0, -39332209535677800), (3, 0, 0, 0, 17, 184706489759400), (3, 0, 0, 8, 9, 77267376332697600), (3, 0, 0, 16, 1, -24287437390532400), (3, 0, 8, 0, 9, -41871148068556800), (3, 0, 8, 8, 1, -431661320294400), (3, 0, 16, 0, 1, 16105237307323020), (3, 8, 0, 0, 9, -41871148068556800), (3, 8, 0, 8, 1, -431661320294400), (3, 8, 8, 0, 1, 2158306601472000), (3, 16, 0, 0, 1, 16105237307323020), (11, 0, 0, 0, 9, -18993098092953600), (11, 0, 0, 8, 1, -88058909340057600), (11, 0, 8, 0, 1, 67339165965926400), (11, 8, 0, 0, 1, 67339165965926400), (19, 0, 0, 0, 1, -25899679217664000), (3, 0, 0, 1, 16, -24287437390532400), (3, 0, 0, 9, 8, 77267376332697600), (3, 0, 0, 17, 0, 184706489759400), (3, 0, 8, 1, 8, -431661320294400), (3, 0, 8, 9, 0, -41871148068556800), (3, 0, 16, 1, 0, 16105237307323020), (3, 8, 0, 1, 8, -431661320294400), (3, 8, 0, 9, 0, -41871148068556800), (3, 8, 8, 1, 0, 2158306601472000), (3, 16, 0, 1, 0, 16105237307323020), (11, 0, 0, 1, 8, -88058909340057600), (11, 0, 0, 9, 0, -18993098092953600), (11, 0, 8, 1, 0, 67339165965926400), (11, 8, 0, 1, 0, 67339165965926400), (19, 0, 0, 1, 0, -25899679217664000), (3, 0, 1, 0, 16, -16105237307323020), (3, 0, 1, 8, 8, -2158306601472000), (3, 0, 1, 16, 0, -16105237307323020), (3, 0, 9, 0, 8, 41871148068556800), (3, 0, 9, 8, 0, 41871148068556800), (3, 0, 17, 0, 0, -184706489759400), (3, 8, 1, 0, 8, 431661320294400), (3, 8, 1, 8, 0, 431661320294400), (3, 8, 9, 0, 0, -77267376332697600), (3, 16, 1, 0, 0, 24287437390532400), (11, 0, 1, 0, 8, -67339165965926400), (11, 0, 1, 8, 0, -67339165965926400), (11, 0, 9, 0, 0, 18993098092953600), (11, 8, 1, 0, 0, 88058909340057600), (19, 0, 1, 0, 0, 25899679217664000), (3, 1, 0, 0, 16, -16105237307323020), (3, 1, 0, 8, 8, -2158306601472000), (3, 1, 0, 16, 0, -16105237307323020), (3, 1, 8, 0, 8, 431661320294400), (3, 1, 8, 8, 0, 431661320294400), (3, 1, 16, 0, 0, 24287437390532400), (3, 9, 0, 0, 8, 41871148068556800), (3, 9, 0, 8, 0, 41871148068556800), (3, 9, 8, 0, 0, -77267376332697600), (3, 17, 0, 0, 0, -184706489759400), (11, 1, 0, 0, 8, -67339165965926400), (11, 1, 0, 8, 0, -67339165965926400), (11, 1, 8, 0, 0, 88058909340057600), (11, 9, 0, 0, 0, 18993098092953600), (19, 1, 0, 0, 0, 25899679217664000), (4, 0, 0, 0, 16, 37554534865612800), (4, 0, 0, 8, 8, -31079615061196800), (4, 0, 0, 16, 0, 37554534865612800), (4, 0, 16, 0, 0, -37554534865612800), (4, 8, 8, 0, 0, 31079615061196800), (4, 16, 0, 0, 0, -37554534865612800), (12, 0, 0, 0, 8, -5611597163827200), (12, 0, 0, 8, 0, -5611597163827200), (12, 0, 8, 0, 0, 5611597163827200), (12, 8, 0, 0, 0, 5611597163827200)]
private def n6L4V_V3_20 : List N6L4Tag := [(24, 0, 1, 1, 8, -1), (24, 1, 0, 1, 8, -1), (24, 0, 1, 8, 1, -1), (24, 1, 0, 8, 1, -1), (24, 1, 8, 0, 1, 1), (24, 1, 8, 1, 0, 1), (24, 8, 1, 0, 1, 1), (24, 8, 1, 1, 0, 1)]
private def n6L4Vc_V3_20 : List N6L4Tag := [(24, 0, 1, 1, 8, -8)]
private def n6L4U_V3_20 : List N6L4Tag := [(0, 1, 1, 1, 17, -961120908468000), (0, 1, 1, 9, 9, 7969931384382156), (0, 1, 1, 17, 1, -961120908468000), (0, 1, 17, 1, 1, 961120908468000), (0, 9, 9, 1, 1, -7969931384382156), (0, 17, 1, 1, 1, 961120908468000), (8, 1, 1, 1, 9, 2724795484723200), (8, 1, 1, 9, 1, 2724795484723200), (8, 1, 9, 1, 1, -2724795484723200), (8, 9, 1, 1, 1, -2724795484723200), (1, 0, 1, 1, 17, 1441681362702000), (1, 0, 1, 9, 9, -11954897076573234), (1, 0, 1, 17, 1, 1441681362702000), (1, 0, 17, 1, 1, -1441681362702000), (1, 8, 9, 1, 1, 11954897076573234), (1, 16, 1, 1, 1, -1441681362702000), (9, 0, 1, 1, 9, -4087193227084800), (9, 0, 1, 9, 1, -4087193227084800), (9, 0, 9, 1, 1, 4087193227084800), (9, 8, 1, 1, 1, -907063343978400), (17, 0, 1, 1, 1, 3694969260360000), (1, 1, 0, 1, 17, 1441681362702000), (1, 1, 0, 9, 9, -11954897076573234), (1, 1, 0, 17, 1, 1441681362702000), (1, 1, 16, 1, 1, -1441681362702000), (1, 9, 8, 1, 1, 11954897076573234), (1, 17, 0, 1, 1, -1441681362702000), (9, 1, 0, 1, 9, -4087193227084800), (9, 1, 0, 9, 1, -4087193227084800), (9, 1, 8, 1, 1, -907063343978400), (9, 9, 0, 1, 1, 4087193227084800), (17, 1, 0, 1, 1, 3694969260360000), (1, 1, 1, 0, 17, 1441681362702000), (1, 1, 1, 8, 9, -11954897076573234), (1, 1, 1, 16, 1, 1441681362702000), (1, 1, 17, 0, 1, -1441681362702000), (1, 9, 9, 0, 1, 11954897076573234), (1, 17, 1, 0, 1, -1441681362702000), (9, 1, 1, 0, 9, -4087193227084800), (9, 1, 1, 8, 1, 907063343978400), (9, 1, 9, 0, 1, 4087193227084800), (9, 9, 1, 0, 1, 4087193227084800), (17, 1, 1, 0, 1, -3694969260360000), (1, 1, 1, 1, 16, 1441681362702000), (1, 1, 1, 9, 8, -11954897076573234), (1, 1, 1, 17, 0, 1441681362702000), (1, 1, 17, 1, 0, -1441681362702000), (1, 9, 9, 1, 0, 11954897076573234), (1, 17, 1, 1, 0, -1441681362702000), (9, 1, 1, 1, 8, 907063343978400), (9, 1, 1, 9, 0, -4087193227084800), (9, 1, 9, 1, 0, 4087193227084800), (9, 9, 1, 1, 0, 4087193227084800), (17, 1, 1, 1, 0, -3694969260360000), (2, 0, 0, 1, 17, -2402802271170000), (2, 0, 0, 9, 9, 19924828460955390), (2, 0, 0, 17, 1, -2402802271170000), (2, 0, 16, 1, 1, 2402802271170000), (2, 8, 8, 1, 1, -12086516968243200), (2, 16, 0, 1, 1, 2402802271170000), (10, 0, 0, 1, 9, 5611597163827200), (10, 0, 0, 9, 1, 5611597163827200), (10, 0, 8, 1, 1, -7338242445004800), (10, 8, 0, 1, 1, -7338242445004800), (18, 0, 0, 1, 1, 6043258484121600), (2, 0, 1, 0, 17, -2402802271170000), (2, 0, 1, 8, 9, 19924828460955390), (2, 0, 1, 16, 1, -2402802271170000), (2, 0, 17, 0, 1, 2402802271170000), (2, 8, 9, 0, 1, -19924828460955390), (2, 16, 1, 0, 1, 2402802271170000), (10, 0, 1, 0, 9, 1726645281177600), (10, 0, 1, 8, 1, 2262006488964600), (10, 0, 9, 0, 1, -1726645281177600), (10, 8, 1, 0, 1, -2262006488964600), (2, 0, 1, 1, 16, -2402802271170000), (2, 0, 1, 9, 8, 19924828460955390), (2, 0, 1, 17, 0, -2402802271170000), (2, 0, 17, 1, 0, 2402802271170000), (2, 8, 9, 1, 0, -19924828460955390), (2, 16, 1, 1, 0, 2402802271170000), (10, 0, 1, 1, 8, 2262006488964600), (10, 0, 1, 9, 0, 1726645281177600), (10, 0, 9, 1, 0, -1726645281177600), (10, 8, 1, 1, 0, -2262006488964600), (2, 1, 0, 0, 17, -2402802271170000), (2, 1, 0, 8, 9, 19924828460955390), (2, 1, 0, 16, 1, -2402802271170000), (2, 1, 16, 0, 1, 2402802271170000), (2, 9, 8, 0, 1, -19924828460955390), (2, 17, 0, 0, 1, 2402802271170000), (10, 1, 0, 0, 9, 1726645281177600), (10, 1, 0, 8, 1, 2262006488964600), (10, 1, 8, 0, 1, -2262006488964600), (10, 9, 0, 0, 1, -1726645281177600), (2, 1, 0, 1, 16, -2402802271170000), (2, 1, 0, 9, 8, 19924828460955390), (2, 1, 0, 17, 0, -2402802271170000), (2, 1, 16, 1, 0, 2402802271170000), (2, 9, 8, 1, 0, -19924828460955390), (2, 17, 0, 1, 0, 2402802271170000), (10, 1, 0, 1, 8, 2262006488964600), (10, 1, 0, 9, 0, 1726645281177600), (10, 1, 8, 1, 0, -2262006488964600), (10, 9, 0, 1, 0, -1726645281177600), (2, 1, 1, 0, 16, -2402802271170000), (2, 1, 1, 8, 8, 12086516968243200), (2, 1, 1, 16, 0, -2402802271170000), (2, 1, 17, 0, 0, 2402802271170000), (2, 9, 9, 0, 0, -19924828460955390), (2, 17, 1, 0, 0, 2402802271170000), (10, 1, 1, 0, 8, 7338242445004800), (10, 1, 1, 8, 0, 7338242445004800), (10, 1, 9, 0, 0, -5611597163827200), (10, 9, 1, 0, 0, -5611597163827200), (18, 1, 1, 0, 0, -6043258484121600), (3, 0, 0, 0, 17, 4316613202944000), (3, 0, 0, 8, 9, -31511276381491200), (3, 0, 0, 16, 1, 6474919804416000), (3, 0, 8, 0, 9, -431661320294400), (3, 0, 8, 8, 1, -12086516968243200), (3, 0, 16, 0, 1, -3453290562355200), (3, 8, 0, 0, 9, -431661320294400), (3, 8, 0, 8, 1, -12086516968243200), (3, 8, 8, 0, 1, 33669582982963200), (3, 16, 0, 0, 1, -3453290562355200), (11, 0, 0, 0, 9, -6906581124710400), (11, 0, 0, 8, 1, 1294983960883200), (11, 0, 8, 0, 1, 7769903765299200), (11, 8, 0, 0, 1, 7769903765299200), (19, 0, 0, 0, 1, -9496549046476800), (3, 0, 0, 1, 16, 6474919804416000), (3, 0, 0, 9, 8, -31511276381491200), (3, 0, 0, 17, 0, 4316613202944000), (3, 0, 8, 1, 8, -12086516968243200), (3, 0, 8, 9, 0, -431661320294400), (3, 0, 16, 1, 0, -3453290562355200), (3, 8, 0, 1, 8, -12086516968243200), (3, 8, 0, 9, 0, -431661320294400), (3, 8, 8, 1, 0, 33669582982963200), (3, 16, 0, 1, 0, -3453290562355200), (11, 0, 0, 1, 8, 1294983960883200), (11, 0, 0, 9, 0, -6906581124710400), (11, 0, 8, 1, 0, 7769903765299200), (11, 8, 0, 1, 0, 7769903765299200), (19, 0, 0, 1, 0, -9496549046476800), (3, 0, 1, 0, 16, 3453290562355200), (3, 0, 1, 8, 8, -33669582982963200), (3, 0, 1, 16, 0, 3453290562355200), (3, 0, 9, 0, 8, 431661320294400), (3, 0, 9, 8, 0, 431661320294400), (3, 0, 17, 0, 0, -4316613202944000), (3, 8, 1, 0, 8, 12086516968243200), (3, 8, 1, 8, 0, 12086516968243200), (3, 8, 9, 0, 0, 31511276381491200), (3, 16, 1, 0, 0, -6474919804416000), (11, 0, 1, 0, 8, -7769903765299200), (11, 0, 1, 8, 0, -7769903765299200), (11, 0, 9, 0, 0, 6906581124710400), (11, 8, 1, 0, 0, -1294983960883200), (19, 0, 1, 0, 0, 9496549046476800), (3, 1, 0, 0, 16, 3453290562355200), (3, 1, 0, 8, 8, -33669582982963200), (3, 1, 0, 16, 0, 3453290562355200), (3, 1, 8, 0, 8, 12086516968243200), (3, 1, 8, 8, 0, 12086516968243200), (3, 1, 16, 0, 0, -6474919804416000), (3, 9, 0, 0, 8, 431661320294400), (3, 9, 0, 8, 0, 431661320294400), (3, 9, 8, 0, 0, 31511276381491200), (3, 17, 0, 0, 0, -4316613202944000), (11, 1, 0, 0, 8, -7769903765299200), (11, 1, 0, 8, 0, -7769903765299200), (11, 1, 8, 0, 0, -1294983960883200), (11, 9, 0, 0, 0, 6906581124710400), (19, 1, 0, 0, 0, 9496549046476800), (4, 0, 0, 0, 16, -3021629242060800), (4, 0, 0, 8, 8, 75972392371814400), (4, 0, 0, 16, 0, -3021629242060800), (4, 0, 16, 0, 0, 3021629242060800), (4, 8, 8, 0, 0, -75972392371814400), (4, 16, 0, 0, 0, 3021629242060800), (12, 0, 0, 0, 8, -14676484890009600), (12, 0, 0, 8, 0, -14676484890009600), (12, 0, 8, 0, 0, 14676484890009600), (12, 8, 0, 0, 0, 14676484890009600)]
private def n6L4V_V3_21 : List N6L4Tag := [(1, 8, 8, 8, 9, -2), (1, 8, 8, 9, 8, -2), (1, 8, 9, 8, 8, 2), (1, 9, 8, 8, 8, 2), (9, 0, 8, 8, 9, 3), (9, 0, 8, 9, 8, 3), (9, 0, 9, 8, 8, -3), (9, 8, 0, 8, 9, 3), (9, 8, 0, 9, 8, 3), (9, 9, 0, 8, 8, -3), (9, 8, 8, 0, 9, 3), (9, 8, 9, 0, 8, -3), (9, 9, 8, 0, 8, -3), (9, 8, 8, 9, 0, 3), (9, 8, 9, 8, 0, -3), (9, 9, 8, 8, 0, -3)]
private def n6L4Vc_V3_21 : List N6L4Tag := [(1, 8, 8, 8, 9, -8), (9, 0, 8, 8, 9, 24), (9, 0, 9, 8, 8, -12)]
private def n6L4U_V3_21 : List N6L4Tag := [(8, 1, 1, 1, 9, -8777517775622400), (8, 1, 1, 9, 1, -8777517775622400), (8, 1, 9, 1, 1, 8777517775622400), (8, 9, 1, 1, 1, 8777517775622400), (9, 0, 1, 1, 9, 13166276663433600), (9, 0, 1, 9, 1, 13166276663433600), (9, 0, 9, 1, 1, -13166276663433600), (9, 8, 1, 1, 1, -6639385680041296), (17, 0, 1, 1, 1, -21767108762877744), (9, 1, 0, 1, 9, 13166276663433600), (9, 1, 0, 9, 1, 13166276663433600), (9, 1, 8, 1, 1, -6639385680041296), (9, 9, 0, 1, 1, -13166276663433600), (17, 1, 0, 1, 1, -21767108762877744), (9, 1, 1, 0, 9, 13166276663433600), (9, 1, 1, 8, 1, 6639385680041296), (9, 1, 9, 0, 1, -13166276663433600), (9, 9, 1, 0, 1, -13166276663433600), (17, 1, 1, 0, 1, 21767108762877744), (9, 1, 1, 1, 8, 6639385680041296), (9, 1, 1, 9, 0, 13166276663433600), (9, 1, 9, 1, 0, -13166276663433600), (9, 9, 1, 1, 0, -13166276663433600), (17, 1, 1, 1, 0, 21767108762877744), (2, 8, 8, 1, 1, -3248247531969384), (10, 0, 0, 1, 9, -20592269439277200), (10, 0, 0, 9, 1, -20592269439277200), (10, 0, 8, 1, 1, 16079157259771200), (10, 8, 0, 1, 1, 16079157259771200), (18, 0, 0, 1, 1, 31727107041638400), (10, 0, 1, 0, 9, -17041853506662600), (10, 0, 1, 8, 1, -14266517665029000), (10, 0, 9, 0, 1, 17041853506662600), (10, 8, 1, 0, 1, 14266517665029000), (10, 0, 1, 1, 8, -14266517665029000), (10, 0, 1, 9, 0, -17041853506662600), (10, 0, 9, 1, 0, 17041853506662600), (10, 8, 1, 1, 0, 14266517665029000), (10, 1, 0, 0, 9, -17041853506662600), (10, 1, 0, 8, 1, -14266517665029000), (10, 1, 8, 0, 1, 14266517665029000), (10, 9, 0, 0, 1, 17041853506662600), (10, 1, 0, 1, 8, -14266517665029000), (10, 1, 0, 9, 0, -17041853506662600), (10, 1, 8, 1, 0, 14266517665029000), (10, 9, 0, 1, 0, 17041853506662600), (2, 1, 1, 8, 8, 3248247531969384), (10, 1, 1, 0, 8, -16079157259771200), (10, 1, 1, 8, 0, -16079157259771200), (10, 1, 9, 0, 0, 20592269439277200), (10, 9, 1, 0, 0, 20592269439277200), (18, 1, 1, 0, 0, -31727107041638400), (3, 0, 0, 0, 17, -7061709411691200), (3, 0, 0, 8, 9, -12635549529919680), (3, 0, 0, 16, 1, 924025013755200), (3, 0, 8, 0, 9, 8958327997698240), (3, 0, 8, 8, 1, 1362397742361600), (3, 0, 16, 0, 1, 1179480834163800), (3, 8, 0, 0, 9, 8958327997698240), (3, 8, 0, 8, 1, 1362397742361600), (3, 8, 8, 0, 1, -6393916707225600), (3, 16, 0, 0, 1, 1179480834163800), (11, 0, 0, 0, 9, 27592600958193600), (11, 0, 0, 8, 1, 21358227475317600), (11, 0, 8, 0, 1, -20611828044057600), (11, 8, 0, 0, 1, -20611828044057600), (19, 0, 0, 0, 1, -12949839608832000), (3, 0, 0, 1, 16, 924025013755200), (3, 0, 0, 9, 8, -12635549529919680), (3, 0, 0, 17, 0, -7061709411691200), (3, 0, 8, 1, 8, 1362397742361600), (3, 0, 8, 9, 0, 8958327997698240), (3, 0, 16, 1, 0, 1179480834163800), (3, 8, 0, 1, 8, 1362397742361600), (3, 8, 0, 9, 0, 8958327997698240), (3, 8, 8, 1, 0, -6393916707225600), (3, 16, 0, 1, 0, 1179480834163800), (11, 0, 0, 1, 8, 21358227475317600), (11, 0, 0, 9, 0, 27592600958193600), (11, 0, 8, 1, 0, -20611828044057600), (11, 8, 0, 1, 0, -20611828044057600), (19, 0, 0, 1, 0, -12949839608832000), (3, 0, 1, 0, 16, -1179480834163800), (3, 0, 1, 8, 8, 6393916707225600), (3, 0, 1, 16, 0, -1179480834163800), (3, 0, 9, 0, 8, -8958327997698240), (3, 0, 9, 8, 0, -8958327997698240), (3, 0, 17, 0, 0, 7061709411691200), (3, 8, 1, 0, 8, -1362397742361600), (3, 8, 1, 8, 0, -1362397742361600), (3, 8, 9, 0, 0, 12635549529919680), (3, 16, 1, 0, 0, -924025013755200), (11, 0, 1, 0, 8, 20611828044057600), (11, 0, 1, 8, 0, 20611828044057600), (11, 0, 9, 0, 0, -27592600958193600), (11, 8, 1, 0, 0, -21358227475317600), (19, 0, 1, 0, 0, 12949839608832000), (3, 1, 0, 0, 16, -1179480834163800), (3, 1, 0, 8, 8, 6393916707225600), (3, 1, 0, 16, 0, -1179480834163800), (3, 1, 8, 0, 8, -1362397742361600), (3, 1, 8, 8, 0, -1362397742361600), (3, 1, 16, 0, 0, -924025013755200), (3, 9, 0, 0, 8, -8958327997698240), (3, 9, 0, 8, 0, -8958327997698240), (3, 9, 8, 0, 0, 12635549529919680), (3, 17, 0, 0, 0, 7061709411691200), (11, 1, 0, 0, 8, 20611828044057600), (11, 1, 0, 8, 0, 20611828044057600), (11, 1, 8, 0, 0, -21358227475317600), (11, 9, 0, 0, 0, -27592600958193600), (19, 1, 0, 0, 0, 12949839608832000), (4, 0, 0, 0, 16, 1731141753264000), (4, 0, 0, 8, 8, -4594640609193600), (4, 0, 0, 16, 0, 1731141753264000), (4, 0, 16, 0, 0, -1731141753264000), (4, 8, 8, 0, 0, 4594640609193600), (4, 16, 0, 0, 0, -1731141753264000), (12, 0, 0, 0, 8, -3992867212723200), (12, 0, 0, 8, 0, -3992867212723200), (12, 0, 8, 0, 0, 3992867212723200), (12, 8, 0, 0, 0, 3992867212723200)]
private def n6L4V_V3_22 : List N6L4Tag := [(0, 8, 8, 9, 9, -2), (0, 9, 9, 8, 8, 2), (8, 0, 8, 9, 9, 3), (8, 1, 9, 8, 8, -3), (8, 8, 0, 9, 9, 3), (8, 9, 1, 8, 8, -3), (8, 8, 8, 1, 9, 3), (8, 9, 9, 0, 8, -3), (8, 8, 8, 9, 1, 3), (8, 9, 9, 8, 0, -3), (16, 0, 0, 9, 9, -5), (16, 0, 8, 1, 9, -5), (16, 1, 9, 0, 8, 5), (16, 0, 8, 9, 1, -5), (16, 1, 9, 8, 0, 5), (16, 8, 0, 1, 9, -5), (16, 9, 1, 0, 8, 5), (16, 8, 0, 9, 1, -5), (16, 9, 1, 8, 0, 5), (16, 9, 9, 0, 0, 5)]
private def n6L4Vc_V3_22 : List N6L4Tag := [(0, 8, 8, 9, 9, -4), (8, 0, 8, 9, 9, 12), (8, 1, 9, 8, 8, -12), (16, 0, 0, 9, 9, -10), (16, 0, 8, 1, 9, -40)]
private def n6L4U_V3_22 : List N6L4Tag := [(0, 1, 1, 9, 9, -6906581124710400), (0, 9, 9, 1, 1, 6906581124710400), (1, 0, 1, 9, 9, 10359871687065600), (1, 8, 9, 1, 1, -10359871687065600), (9, 8, 1, 1, 1, 2032809646022400), (17, 0, 1, 1, 1, -6113030734006560), (1, 1, 0, 9, 9, 10359871687065600), (1, 9, 8, 1, 1, -10359871687065600), (9, 1, 8, 1, 1, 2032809646022400), (17, 1, 0, 1, 1, -6113030734006560), (1, 1, 1, 8, 9, 10359871687065600), (1, 9, 9, 0, 1, -10359871687065600), (9, 1, 1, 8, 1, -2032809646022400), (17, 1, 1, 0, 1, 6113030734006560), (1, 1, 1, 9, 8, 10359871687065600), (1, 9, 9, 1, 0, -10359871687065600), (9, 1, 1, 1, 8, -2032809646022400), (17, 1, 1, 1, 0, 6113030734006560), (2, 0, 0, 9, 9, -17266452811776000), (2, 8, 8, 1, 1, 13251473612329344), (10, 0, 0, 1, 9, -2643925586803200), (10, 0, 0, 9, 1, -2643925586803200), (10, 0, 8, 1, 1, -154911629301352), (10, 8, 0, 1, 1, -154911629301352), (18, 0, 0, 1, 1, 7375226567575104), (2, 0, 1, 8, 9, -17266452811776000), (2, 8, 9, 0, 1, 17266452811776000), (10, 0, 1, 0, 9, -1301307124754700), (10, 0, 1, 8, 1, 5683099514998976), (10, 0, 9, 0, 1, 1301307124754700), (10, 8, 1, 0, 1, -5683099514998976), (2, 0, 1, 9, 8, -17266452811776000), (2, 8, 9, 1, 0, 17266452811776000), (10, 0, 1, 1, 8, 5683099514998976), (10, 0, 1, 9, 0, -1301307124754700), (10, 0, 9, 1, 0, 1301307124754700), (10, 8, 1, 1, 0, -5683099514998976), (2, 1, 0, 8, 9, -17266452811776000), (2, 9, 8, 0, 1, 17266452811776000), (10, 1, 0, 0, 9, -1301307124754700), (10, 1, 0, 8, 1, 5683099514998976), (10, 1, 8, 0, 1, -5683099514998976), (10, 9, 0, 0, 1, 1301307124754700), (2, 1, 0, 9, 8, -17266452811776000), (2, 9, 8, 1, 0, 17266452811776000), (10, 1, 0, 1, 8, 5683099514998976), (10, 1, 0, 9, 0, -1301307124754700), (10, 1, 8, 1, 0, -5683099514998976), (10, 9, 0, 1, 0, 1301307124754700), (2, 1, 1, 8, 8, -13251473612329344), (2, 9, 9, 0, 0, 17266452811776000), (10, 1, 1, 0, 8, 154911629301352), (10, 1, 1, 8, 0, 154911629301352), (10, 1, 9, 0, 0, 2643925586803200), (10, 9, 1, 0, 0, 2643925586803200), (18, 1, 1, 0, 0, -7375226567575104), (3, 0, 0, 0, 17, -377703655257600), (3, 0, 0, 8, 9, 39389095476864000), (3, 0, 0, 16, 1, -953252082316800), (3, 0, 8, 0, 9, -1998869424803202), (3, 0, 8, 8, 1, 3984965692191078), (3, 0, 16, 0, 1, -937514430014400), (3, 8, 0, 0, 9, -1998869424803202), (3, 8, 0, 8, 1, 3984965692191078), (3, 8, 8, 0, 1, -26169467542848000), (3, 16, 0, 0, 1, -937514430014400), (11, 0, 0, 0, 9, 7122411784857600), (11, 0, 0, 8, 1, -13759204584384000), (11, 0, 8, 0, 1, 1241026295846400), (11, 8, 0, 0, 1, 1241026295846400), (19, 0, 0, 0, 1, 377703655257600), (3, 0, 0, 1, 16, -953252082316800), (3, 0, 0, 9, 8, 39389095476864000), (3, 0, 0, 17, 0, -377703655257600), (3, 0, 8, 1, 8, 3984965692191078), (3, 0, 8, 9, 0, -1998869424803202), (3, 0, 16, 1, 0, -937514430014400), (3, 8, 0, 1, 8, 3984965692191078), (3, 8, 0, 9, 0, -1998869424803202), (3, 8, 8, 1, 0, -26169467542848000), (3, 16, 0, 1, 0, -937514430014400), (11, 0, 0, 1, 8, -13759204584384000), (11, 0, 0, 9, 0, 7122411784857600), (11, 0, 8, 1, 0, 1241026295846400), (11, 8, 0, 1, 0, 1241026295846400), (19, 0, 0, 1, 0, 377703655257600), (3, 0, 1, 0, 16, 937514430014400), (3, 0, 1, 8, 8, 26169467542848000), (3, 0, 1, 16, 0, 937514430014400), (3, 0, 9, 0, 8, 1998869424803202), (3, 0, 9, 8, 0, 1998869424803202), (3, 0, 17, 0, 0, 377703655257600), (3, 8, 1, 0, 8, -3984965692191078), (3, 8, 1, 8, 0, -3984965692191078), (3, 8, 9, 0, 0, -39389095476864000), (3, 16, 1, 0, 0, 953252082316800), (11, 0, 1, 0, 8, -1241026295846400), (11, 0, 1, 8, 0, -1241026295846400), (11, 0, 9, 0, 0, -7122411784857600), (11, 8, 1, 0, 0, 13759204584384000), (19, 0, 1, 0, 0, -377703655257600), (3, 1, 0, 0, 16, 937514430014400), (3, 1, 0, 8, 8, 26169467542848000), (3, 1, 0, 16, 0, 937514430014400), (3, 1, 8, 0, 8, -3984965692191078), (3, 1, 8, 8, 0, -3984965692191078), (3, 1, 16, 0, 0, 953252082316800), (3, 9, 0, 0, 8, 1998869424803202), (3, 9, 0, 8, 0, 1998869424803202), (3, 9, 8, 0, 0, -39389095476864000), (3, 17, 0, 0, 0, 377703655257600), (11, 1, 0, 0, 8, -1241026295846400), (11, 1, 0, 8, 0, -1241026295846400), (11, 1, 8, 0, 0, 13759204584384000), (11, 9, 0, 0, 0, -7122411784857600), (19, 1, 0, 0, 0, -377703655257600), (4, 0, 0, 0, 16, -3669121222502400), (4, 0, 0, 8, 8, -69713303227545600), (4, 0, 0, 16, 0, -3669121222502400), (4, 0, 16, 0, 0, 3669121222502400), (4, 8, 8, 0, 0, 69713303227545600), (4, 16, 0, 0, 0, 3669121222502400), (12, 0, 0, 0, 8, 13867119914457600), (12, 0, 0, 8, 0, 13867119914457600), (12, 0, 8, 0, 0, -13867119914457600), (12, 8, 0, 0, 0, -13867119914457600)]
private def n6L4V_V3_23 : List N6L4Tag := [(0, 8, 8, 8, 10, -2), (0, 8, 8, 10, 8, -2), (0, 8, 10, 8, 8, 2), (0, 10, 8, 8, 8, 2), (8, 0, 8, 8, 10, 3), (8, 0, 8, 10, 8, 3), (8, 0, 10, 8, 8, -3), (8, 2, 8, 8, 8, -3), (8, 8, 0, 8, 10, 3), (8, 8, 0, 10, 8, 3), (8, 8, 2, 8, 8, -3), (8, 10, 0, 8, 8, -3), (8, 8, 8, 0, 10, 3), (8, 8, 8, 2, 8, 3), (8, 8, 10, 0, 8, -3), (8, 10, 8, 0, 8, -3), (8, 8, 8, 8, 2, 3), (8, 8, 8, 10, 0, 3), (8, 8, 10, 8, 0, -3), (8, 10, 8, 8, 0, -3), (16, 0, 0, 8, 10, -5), (16, 0, 0, 10, 8, -5), (16, 0, 2, 8, 8, 5), (16, 2, 0, 8, 8, 5), (16, 0, 8, 0, 10, -5), (16, 0, 8, 2, 8, -5), (16, 0, 10, 0, 8, 5), (16, 2, 8, 0, 8, 5), (16, 0, 8, 8, 2, -5), (16, 0, 8, 10, 0, -5), (16, 0, 10, 8, 0, 5), (16, 2, 8, 8, 0, 5), (16, 8, 0, 0, 10, -5), (16, 8, 0, 2, 8, -5), (16, 8, 2, 0, 8, 5), (16, 10, 0, 0, 8, 5), (16, 8, 0, 8, 2, -5), (16, 8, 0, 10, 0, -5), (16, 8, 2, 8, 0, 5), (16, 10, 0, 8, 0, 5), (16, 8, 8, 0, 2, -5), (16, 8, 8, 2, 0, -5), (16, 8, 10, 0, 0, 5), (16, 10, 8, 0, 0, 5)]
private def n6L4Vc_V3_23 : List N6L4Tag := [(0, 8, 8, 8, 10, -8), (8, 0, 8, 8, 10, 24), (8, 0, 10, 8, 8, -12), (8, 2, 8, 8, 8, -12), (16, 0, 0, 8, 10, -20), (16, 0, 2, 8, 8, 20), (16, 0, 8, 0, 10, -40), (16, 0, 8, 2, 8, -40)]
private def n6L4U_V3_23 : List N6L4Tag := [(0, 1, 1, 1, 17, -1726645281177600), (0, 1, 1, 17, 1, -1726645281177600), (0, 1, 17, 1, 1, 1726645281177600), (0, 17, 1, 1, 1, 1726645281177600), (1, 0, 1, 1, 17, 2589967921766400), (1, 0, 1, 17, 1, 2589967921766400), (1, 0, 17, 1, 1, -2589967921766400), (1, 16, 1, 1, 1, -2589967921766400), (9, 8, 1, 1, 1, -1645708783622400), (17, 0, 1, 1, 1, 4073803710278400), (1, 1, 0, 1, 17, 2589967921766400), (1, 1, 0, 17, 1, 2589967921766400), (1, 1, 16, 1, 1, -2589967921766400), (1, 17, 0, 1, 1, -2589967921766400), (9, 1, 8, 1, 1, -1645708783622400), (17, 1, 0, 1, 1, 4073803710278400), (1, 1, 1, 0, 17, 2589967921766400), (1, 1, 1, 16, 1, 2589967921766400), (1, 1, 17, 0, 1, -2589967921766400), (1, 17, 1, 0, 1, -2589967921766400), (9, 1, 1, 8, 1, 1645708783622400), (17, 1, 1, 0, 1, -4073803710278400), (1, 1, 1, 1, 16, 2589967921766400), (1, 1, 1, 17, 0, 2589967921766400), (1, 1, 17, 1, 0, -2589967921766400), (1, 17, 1, 1, 0, -2589967921766400), (9, 1, 1, 1, 8, 1645708783622400), (17, 1, 1, 1, 0, -4073803710278400), (2, 0, 0, 1, 17, -4316613202944000), (2, 0, 0, 17, 1, -4316613202944000), (2, 0, 16, 1, 1, 4316613202944000), (2, 16, 0, 1, 1, 4316613202944000), (10, 0, 0, 1, 9, 1173579214550400), (10, 0, 0, 9, 1, 1173579214550400), (10, 0, 8, 1, 1, -283277741443200), (10, 8, 0, 1, 1, -283277741443200), (18, 0, 0, 1, 1, -3267811088791200), (2, 0, 1, 0, 17, -4316613202944000), (2, 0, 1, 16, 1, -4316613202944000), (2, 0, 17, 0, 1, 4316613202944000), (2, 16, 1, 0, 1, 4316613202944000), (10, 0, 1, 8, 1, -1429878123475200), (10, 8, 1, 0, 1, 1429878123475200), (2, 0, 1, 1, 16, -4316613202944000), (2, 0, 1, 17, 0, -4316613202944000), (2, 0, 17, 1, 0, 4316613202944000), (2, 16, 1, 1, 0, 4316613202944000), (10, 0, 1, 1, 8, -1429878123475200), (10, 8, 1, 1, 0, 1429878123475200), (2, 1, 0, 0, 17, -4316613202944000), (2, 1, 0, 16, 1, -4316613202944000), (2, 1, 16, 0, 1, 4316613202944000), (2, 17, 0, 0, 1, 4316613202944000), (10, 1, 0, 8, 1, -1429878123475200), (10, 1, 8, 0, 1, 1429878123475200), (2, 1, 0, 1, 16, -4316613202944000), (2, 1, 0, 17, 0, -4316613202944000), (2, 1, 16, 1, 0, 4316613202944000), (2, 17, 0, 1, 0, 4316613202944000), (10, 1, 0, 1, 8, -1429878123475200), (10, 1, 8, 1, 0, 1429878123475200), (2, 1, 1, 0, 16, -4316613202944000), (2, 1, 1, 16, 0, -4316613202944000), (2, 1, 17, 0, 0, 4316613202944000), (2, 17, 1, 0, 0, 4316613202944000), (10, 1, 1, 0, 8, 283277741443200), (10, 1, 1, 8, 0, 283277741443200), (10, 1, 9, 0, 0, -1173579214550400), (10, 9, 1, 0, 0, -1173579214550400), (18, 1, 1, 0, 0, 3267811088791200), (3, 0, 0, 0, 17, 8156600364729600), (3, 0, 0, 8, 9, -1070394318422898), (3, 0, 0, 16, 1, 8813085289344000), (3, 0, 8, 0, 9, 1611821194398849), (3, 0, 8, 8, 1, -480560454234000), (3, 0, 16, 0, 1, -9286338976437600), (3, 8, 0, 0, 9, 1611821194398849), (3, 8, 0, 8, 1, -480560454234000), (3, 8, 8, 0, 1, -242809492665600), (3, 16, 0, 0, 1, -9286338976437600), (11, 0, 0, 0, 9, -3208232833646400), (11, 0, 0, 8, 1, 1807581778732800), (11, 0, 8, 0, 1, 957748554403200), (11, 8, 0, 0, 1, 957748554403200), (19, 0, 0, 0, 1, -818357919724800), (3, 0, 0, 1, 16, 8813085289344000), (3, 0, 0, 9, 8, -1070394318422898), (3, 0, 0, 17, 0, 8156600364729600), (3, 0, 8, 1, 8, -480560454234000), (3, 0, 8, 9, 0, 1611821194398849), (3, 0, 16, 1, 0, -9286338976437600), (3, 8, 0, 1, 8, -480560454234000), (3, 8, 0, 9, 0, 1611821194398849), (3, 8, 8, 1, 0, -242809492665600), (3, 16, 0, 1, 0, -9286338976437600), (11, 0, 0, 1, 8, 1807581778732800), (11, 0, 0, 9, 0, -3208232833646400), (11, 0, 8, 1, 0, 957748554403200), (11, 8, 0, 1, 0, 957748554403200), (19, 0, 0, 1, 0, -818357919724800), (3, 0, 1, 0, 16, 9286338976437600), (3, 0, 1, 8, 8, 242809492665600), (3, 0, 1, 16, 0, 9286338976437600), (3, 0, 9, 0, 8, -1611821194398849), (3, 0, 9, 8, 0, -1611821194398849), (3, 0, 17, 0, 0, -8156600364729600), (3, 8, 1, 0, 8, 480560454234000), (3, 8, 1, 8, 0, 480560454234000), (3, 8, 9, 0, 0, 1070394318422898), (3, 16, 1, 0, 0, -8813085289344000), (11, 0, 1, 0, 8, -957748554403200), (11, 0, 1, 8, 0, -957748554403200), (11, 0, 9, 0, 0, 3208232833646400), (11, 8, 1, 0, 0, -1807581778732800), (19, 0, 1, 0, 0, 818357919724800), (3, 1, 0, 0, 16, 9286338976437600), (3, 1, 0, 8, 8, 242809492665600), (3, 1, 0, 16, 0, 9286338976437600), (3, 1, 8, 0, 8, 480560454234000), (3, 1, 8, 8, 0, 480560454234000), (3, 1, 16, 0, 0, -8813085289344000), (3, 9, 0, 0, 8, -1611821194398849), (3, 9, 0, 8, 0, -1611821194398849), (3, 9, 8, 0, 0, 1070394318422898), (3, 17, 0, 0, 0, -8156600364729600), (11, 1, 0, 0, 8, -957748554403200), (11, 1, 0, 8, 0, -957748554403200), (11, 1, 8, 0, 0, -1807581778732800), (11, 9, 0, 0, 0, 3208232833646400), (19, 1, 0, 0, 0, 818357919724800), (4, 0, 0, 0, 16, -19748505403468800), (4, 0, 0, 8, 8, -5018062848422400), (4, 0, 0, 16, 0, -19748505403468800), (4, 0, 16, 0, 0, 19748505403468800), (4, 8, 8, 0, 0, 5018062848422400), (4, 16, 0, 0, 0, 19748505403468800), (12, 0, 0, 0, 8, 11088300165062400), (12, 0, 0, 8, 0, 11088300165062400), (12, 0, 8, 0, 0, -11088300165062400), (12, 8, 0, 0, 0, -11088300165062400)]
private def n6L4V_V3_24 : List N6L4Tag := [(26, 0, 0, 0, 8, -1), (26, 0, 0, 8, 0, -1), (26, 0, 8, 0, 0, 1), (26, 8, 0, 0, 0, 1)]
private def n6L4Vc_V3_24 : List N6L4Tag := [(26, 0, 0, 0, 8, -4)]
private def n6L4U_V3_24 : List N6L4Tag := [(0, 1, 1, 1, 17, -1636715839449600), (0, 1, 1, 9, 9, 755407310515200), (0, 1, 1, 17, 1, -1636715839449600), (0, 1, 17, 1, 1, 1636715839449600), (0, 9, 9, 1, 1, -755407310515200), (0, 17, 1, 1, 1, 1636715839449600), (8, 1, 1, 1, 9, -25899679217664000), (8, 1, 1, 9, 1, -25899679217664000), (8, 1, 9, 1, 1, 25899679217664000), (8, 9, 1, 1, 1, 25899679217664000), (1, 0, 1, 1, 17, 2455073759174400), (1, 0, 1, 9, 9, -1133110965772800), (1, 0, 1, 17, 1, 2455073759174400), (1, 0, 17, 1, 1, -2455073759174400), (1, 8, 9, 1, 1, 1133110965772800), (1, 16, 1, 1, 1, -2455073759174400), (9, 0, 1, 1, 9, 38849518826496000), (9, 0, 1, 9, 1, 38849518826496000), (9, 0, 9, 1, 1, -38849518826496000), (9, 8, 1, 1, 1, 12949839608832000), (17, 0, 1, 1, 1, -195974239413657600), (1, 1, 0, 1, 17, 2455073759174400), (1, 1, 0, 9, 9, -1133110965772800), (1, 1, 0, 17, 1, 2455073759174400), (1, 1, 16, 1, 1, -2455073759174400), (1, 9, 8, 1, 1, 1133110965772800), (1, 17, 0, 1, 1, -2455073759174400), (9, 1, 0, 1, 9, 38849518826496000), (9, 1, 0, 9, 1, 38849518826496000), (9, 1, 8, 1, 1, 12949839608832000), (9, 9, 0, 1, 1, -38849518826496000), (17, 1, 0, 1, 1, -195974239413657600), (1, 1, 1, 0, 17, 2455073759174400), (1, 1, 1, 8, 9, -1133110965772800), (1, 1, 1, 16, 1, 2455073759174400), (1, 1, 17, 0, 1, -2455073759174400), (1, 9, 9, 0, 1, 1133110965772800), (1, 17, 1, 0, 1, -2455073759174400), (9, 1, 1, 0, 9, 38849518826496000), (9, 1, 1, 8, 1, -12949839608832000), (9, 1, 9, 0, 1, -38849518826496000), (9, 9, 1, 0, 1, -38849518826496000), (17, 1, 1, 0, 1, 195974239413657600), (1, 1, 1, 1, 16, 2455073759174400), (1, 1, 1, 9, 8, -1133110965772800), (1, 1, 1, 17, 0, 2455073759174400), (1, 1, 17, 1, 0, -2455073759174400), (1, 9, 9, 1, 0, 1133110965772800), (1, 17, 1, 1, 0, -2455073759174400), (9, 1, 1, 1, 8, -12949839608832000), (9, 1, 1, 9, 0, 38849518826496000), (9, 1, 9, 1, 0, -38849518826496000), (9, 9, 1, 1, 0, -38849518826496000), (17, 1, 1, 1, 0, 195974239413657600), (2, 0, 0, 1, 17, -4091789598624000), (2, 0, 0, 9, 9, 1888518276288000), (2, 0, 0, 17, 1, -4091789598624000), (2, 0, 16, 1, 1, 4091789598624000), (2, 8, 8, 1, 1, 32806260342374400), (2, 16, 0, 1, 1, 4091789598624000), (10, 0, 0, 1, 9, -62590891442688000), (10, 0, 0, 9, 1, -62590891442688000), (10, 0, 8, 1, 1, -84605618777702400), (10, 8, 0, 1, 1, -84605618777702400), (18, 0, 0, 1, 1, 439431224059699200), (2, 0, 1, 0, 17, -4091789598624000), (2, 0, 1, 8, 9, 1888518276288000), (2, 0, 1, 16, 1, -4091789598624000), (2, 0, 17, 0, 1, 4091789598624000), (2, 8, 9, 0, 1, -1888518276288000), (2, 16, 1, 0, 1, 4091789598624000), (10, 0, 1, 0, 9, -108085128337914000), (10, 0, 1, 8, 1, 21583066014720000), (10, 0, 9, 0, 1, 108085128337914000), (10, 8, 1, 0, 1, -21583066014720000), (2, 0, 1, 1, 16, -4091789598624000), (2, 0, 1, 9, 8, 1888518276288000), (2, 0, 1, 17, 0, -4091789598624000), (2, 0, 17, 1, 0, 4091789598624000), (2, 8, 9, 1, 0, -1888518276288000), (2, 16, 1, 1, 0, 4091789598624000), (10, 0, 1, 1, 8, 21583066014720000), (10, 0, 1, 9, 0, -108085128337914000), (10, 0, 9, 1, 0, 108085128337914000), (10, 8, 1, 1, 0, -21583066014720000), (2, 1, 0, 0, 17, -4091789598624000), (2, 1, 0, 8, 9, 1888518276288000), (2, 1, 0, 16, 1, -4091789598624000), (2, 1, 16, 0, 1, 4091789598624000), (2, 9, 8, 0, 1, -1888518276288000), (2, 17, 0, 0, 1, 4091789598624000), (10, 1, 0, 0, 9, -108085128337914000), (10, 1, 0, 8, 1, 21583066014720000), (10, 1, 8, 0, 1, -21583066014720000), (10, 9, 0, 0, 1, 108085128337914000), (2, 1, 0, 1, 16, -4091789598624000), (2, 1, 0, 9, 8, 1888518276288000), (2, 1, 0, 17, 0, -4091789598624000), (2, 1, 16, 1, 0, 4091789598624000), (2, 9, 8, 1, 0, -1888518276288000), (2, 17, 0, 1, 0, 4091789598624000), (10, 1, 0, 1, 8, 21583066014720000), (10, 1, 0, 9, 0, -108085128337914000), (10, 1, 8, 1, 0, -21583066014720000), (10, 9, 0, 1, 0, 108085128337914000), (2, 1, 1, 0, 16, -4091789598624000), (2, 1, 1, 8, 8, -32806260342374400), (2, 1, 1, 16, 0, -4091789598624000), (2, 1, 17, 0, 0, 4091789598624000), (2, 9, 9, 0, 0, -1888518276288000), (2, 17, 1, 0, 0, 4091789598624000), (10, 1, 1, 0, 8, 84605618777702400), (10, 1, 1, 8, 0, 84605618777702400), (10, 1, 9, 0, 0, 62590891442688000), (10, 9, 1, 0, 0, 62590891442688000), (18, 1, 1, 0, 0, -439431224059699200), (3, 0, 0, 0, 17, -26763001858252800), (3, 0, 0, 8, 9, 32374599022080000), (3, 0, 0, 16, 1, 5179935843532800), (3, 0, 8, 0, 9, -25899679217664000), (3, 0, 8, 8, 1, -9496549046476800), (3, 0, 16, 0, 1, -3884951882649600), (3, 8, 0, 0, 9, -25899679217664000), (3, 8, 0, 8, 1, -9496549046476800), (3, 8, 8, 0, 1, -25899679217664000), (3, 16, 0, 0, 1, -3884951882649600), (11, 0, 0, 0, 9, 211082385623961600), (11, 0, 0, 8, 1, -43166132029440000), (11, 0, 8, 0, 1, 57410955599155200), (11, 8, 0, 0, 1, 57410955599155200), (19, 0, 0, 0, 1, -274104938386944000), (3, 0, 0, 1, 16, 5179935843532800), (3, 0, 0, 9, 8, 32374599022080000), (3, 0, 0, 17, 0, -26763001858252800), (3, 0, 8, 1, 8, -9496549046476800), (3, 0, 8, 9, 0, -25899679217664000), (3, 0, 16, 1, 0, -3884951882649600), (3, 8, 0, 1, 8, -9496549046476800), (3, 8, 0, 9, 0, -25899679217664000), (3, 8, 8, 1, 0, -25899679217664000), (3, 16, 0, 1, 0, -3884951882649600), (11, 0, 0, 1, 8, -43166132029440000), (11, 0, 0, 9, 0, 211082385623961600), (11, 0, 8, 1, 0, 57410955599155200), (11, 8, 0, 1, 0, 57410955599155200), (19, 0, 0, 1, 0, -274104938386944000), (3, 0, 1, 0, 16, 3884951882649600), (3, 0, 1, 8, 8, 25899679217664000), (3, 0, 1, 16, 0, 3884951882649600), (3, 0, 9, 0, 8, 25899679217664000), (3, 0, 9, 8, 0, 25899679217664000), (3, 0, 17, 0, 0, 26763001858252800), (3, 8, 1, 0, 8, 9496549046476800), (3, 8, 1, 8, 0, 9496549046476800), (3, 8, 9, 0, 0, -32374599022080000), (3, 16, 1, 0, 0, -5179935843532800), (11, 0, 1, 0, 8, -57410955599155200), (11, 0, 1, 8, 0, -57410955599155200), (11, 0, 9, 0, 0, -211082385623961600), (11, 8, 1, 0, 0, 43166132029440000), (19, 0, 1, 0, 0, 274104938386944000), (3, 1, 0, 0, 16, 3884951882649600), (3, 1, 0, 8, 8, 25899679217664000), (3, 1, 0, 16, 0, 3884951882649600), (3, 1, 8, 0, 8, 9496549046476800), (3, 1, 8, 8, 0, 9496549046476800), (3, 1, 16, 0, 0, -5179935843532800), (3, 9, 0, 0, 8, 25899679217664000), (3, 9, 0, 8, 0, 25899679217664000), (3, 9, 8, 0, 0, -32374599022080000), (3, 17, 0, 0, 0, 26763001858252800), (11, 1, 0, 0, 8, -57410955599155200), (11, 1, 0, 8, 0, -57410955599155200), (11, 1, 8, 0, 0, 43166132029440000), (11, 9, 0, 0, 0, -211082385623961600), (19, 1, 0, 0, 0, 274104938386944000), (4, 0, 0, 0, 16, -9404371368705600), (4, 0, 0, 8, 8, -68202488606515200), (4, 0, 0, 16, 0, -9404371368705600), (4, 0, 16, 0, 0, 9404371368705600), (4, 8, 8, 0, 0, 68202488606515200), (4, 16, 0, 0, 0, 9404371368705600), (12, 0, 0, 0, 8, 39712841467084800), (12, 0, 0, 8, 0, 39712841467084800), (12, 0, 8, 0, 0, -39712841467084800), (12, 8, 0, 0, 0, -39712841467084800)]
private def n6L4Vs_V3 : List (List N6L4Tag) := [n6L4V_V3_0, n6L4V_V3_1, n6L4V_V3_2, n6L4V_V3_3, n6L4V_V3_4, n6L4V_V3_5, n6L4V_V3_6, n6L4V_V3_7, n6L4V_V3_8, n6L4V_V3_9, n6L4V_V3_10, n6L4V_V3_11, n6L4V_V3_12, n6L4V_V3_13, n6L4V_V3_14, n6L4V_V3_15, n6L4V_V3_16, n6L4V_V3_17, n6L4V_V3_18, n6L4V_V3_19, n6L4V_V3_20, n6L4V_V3_21, n6L4V_V3_22, n6L4V_V3_23, n6L4V_V3_24]
private def n6L4Vcs_V3 : List (List N6L4Tag) := [n6L4Vc_V3_0, n6L4Vc_V3_1, n6L4Vc_V3_2, n6L4Vc_V3_3, n6L4Vc_V3_4, n6L4Vc_V3_5, n6L4Vc_V3_6, n6L4Vc_V3_7, n6L4Vc_V3_8, n6L4Vc_V3_9, n6L4Vc_V3_10, n6L4Vc_V3_11, n6L4Vc_V3_12, n6L4Vc_V3_13, n6L4Vc_V3_14, n6L4Vc_V3_15, n6L4Vc_V3_16, n6L4Vc_V3_17, n6L4Vc_V3_18, n6L4Vc_V3_19, n6L4Vc_V3_20, n6L4Vc_V3_21, n6L4Vc_V3_22, n6L4Vc_V3_23, n6L4Vc_V3_24]
private def n6L4Us_V3 : List (List N6L4Tag) := [n6L4U_V3_0, n6L4U_V3_1, n6L4U_V3_2, n6L4U_V3_3, n6L4U_V3_4, n6L4U_V3_5, n6L4U_V3_6, n6L4U_V3_7, n6L4U_V3_8, n6L4U_V3_9, n6L4U_V3_10, n6L4U_V3_11, n6L4U_V3_12, n6L4U_V3_13, n6L4U_V3_14, n6L4U_V3_15, n6L4U_V3_16, n6L4U_V3_17, n6L4U_V3_18, n6L4U_V3_19, n6L4U_V3_20, n6L4U_V3_21, n6L4U_V3_22, n6L4U_V3_23, n6L4U_V3_24]
private def n6L4G_V3 : List (List ℤ) := [
  [911668708461772800, 60432584841216000, -233229487388940000, -492093905135616000, 17266452811776000, -183887722445414400, -37986196185907200, 442021191981465600, -92375522543001600, -89785554621235200, -91512199902412800, -57930298125134400, 138833072139686400, 190021326602713200, -75109069731225600, -207197433741312000, 23309711295897600, -16403130171187200, 58682333081584800, -39332209535677800, -6043258484121600, -31727107041638400, -7375226567575104, 3267811088791200, -439431224059699200],
  [60432584841216000, 73930281650052576, -291803052519014400, -19856420733542400, 17719903670503272, 8633226405888000, -43286701645181624, 25899679217664000, -86332264058880000, 80289005574758400, -1888518276288000, -4245309583522840, -17266452811776000, 172664528117760000, -108778652714188800, -3738103984936230, 43553487541021038, 48346067872972800, -3779604755599820, -23309711295897600, 12086516968243200, 3248247531969384, -13251473612329344, 0, -32806260342374400],
  [-233229487388940000, -291803052519014400, 1541894236091596800, 123958742477875200, -25036356577075200, 56115971638272000, 33669582982963200, -163167979071283200, 264176728020172800, -397128414670848000, -18993098092953600, -32806260342374400, 185614367726592000, -803753378388172800, 582742782397440000, 60432584841216000, -99282103667712000, -48346067872972800, 66475843325337600, 31079615061196800, -75972392371814400, 4594640609193600, 69713303227545600, 5018062848422400, 68202488606515200],
  [-492093905135616000, -19856420733542400, 123958742477875200, 314681102494617600, -3884951882649600, 135109993252147200, -43166132029440000, -262881744059289600, 31079615061196800, 126476766846259200, 69173726577177600, 58732918392556800, -139642437115238400, -120136741204435200, 37714146271401600, 115685233838899200, 4316613202944000, 74245747090636800, -58975727885222400, 9332979859375200, -3694969260360000, 21767108762877744, 6113030734006560, -4073803710278400, 195974239413657600],
  [17266452811776000, 17719903670503272, -25036356577075200, -3884951882649600, 26763001858252800, 27626324498841600, -44029454670028800, -11223194327654400, -64317536723865600, -6043258484121600, -4107527250926400, -21395900364123600, 33669582982963200, 57247099151387040, -954176401432800, 18561436772659200, 40144502787379200, 48777729193267200, 15085382820366600, -28693792016961120, 907063343978400, 6639385680041296, -2032809646022400, 1645708783622400, -12949839608832000],
  [-183887722445414400, 8633226405888000, 56115971638272000, 135109993252147200, 27626324498841600, 116980217799782400, -87627248019763200, -157556381907456000, -81152328215347200, 47914406552678400, 45324438630912000, 8201565085593600, -39281180146790400, 17266452811776000, 37981026858163200, 85900602738585600, 57842616919449600, 108346991393894400, -17844903622835520, -39712841467084800, -5611597163827200, 20592269439277200, 2643925586803200, -1173579214550400, 62590891442688000],
  [-37986196185907200, -43286701645181624, 33669582982963200, -43166132029440000, -44029454670028800, -87627248019763200, 160578011149516800, 39712841467084800, 126908428166553600, -90217215941529600, -17698114132070400, -190549205973000, 28921308459724800, -63885875403571200, 1726645281177600, -31079615061196800, -86763925379174400, -164509169311540560, 10685390342609220, 62159230122393600, 7338242445004800, -16079157259771200, 154911629301352, 283277741443200, 84605618777702400],
  [442021191981465600, 25899679217664000, -163167979071283200, -262881744059289600, -11223194327654400, -157556381907456000, 39712841467084800, 307342860049612800, 33669582982963200, -37986196185907200, -84605618777702400, -29352969780019200, 80720666895052800, 50936035794739200, -82447312176230400, -149786478142156800, -31079615061196800, -74677408410931200, 38849518826496000, 18993098092953600, 6906581124710400, -27592600958193600, -7122411784857600, 3208232833646400, -211082385623961600],
  [-92375522543001600, -86332264058880000, 264176728020172800, 31079615061196800, -64317536723865600, -81152328215347200, 126908428166553600, 33669582982963200, 243888645966336000, -25899679217664000, -16403130171187200, 38785044622567080, -41007825427968000, -293961359120486400, 58274278239744000, -55473274080570600, -135109993252147200, -146333187579801600, -15509993317770540, 88058909340057600, -1294983960883200, -21358227475317600, 13759204584384000, -1807581778732800, 43166132029440000],
  [-89785554621235200, 80289005574758400, -397128414670848000, 126476766846259200, -6043258484121600, 47914406552678400, -90217215941529600, -37986196185907200, -25899679217664000, 337127491149926400, 94965490464768000, 125613444205670400, -321156022299033600, 98850442347417600, -158419704548044800, -5179935843532800, 15539807530598400, 102735394230067200, -136836638533324800, 5611597163827200, 14676484890009600, 3992867212723200, -13867119914457600, -11088300165062400, -39712841467084800],
  [-91512199902412800, -1888518276288000, -18993098092953600, 69173726577177600, -4107527250926400, 45324438630912000, -17698114132070400, -84605618777702400, -16403130171187200, 94965490464768000, 101785295115672000, 80720666895052800, -190794303570124800, 8640392963605200, 21087329967194400, 34812811010930400, 6906581124710400, 32806260342374400, -91943861222707200, -184706489759400, -4316613202944000, 7061709411691200, 377703655257600, -8156600364729600, 26763001858252800],
  [-57930298125134400, -4245309583522840, -32806260342374400, 58732918392556800, -21395900364123600, 8201565085593600, -190549205973000, -29352969780019200, 38785044622567080, 125613444205670400, 80720666895052800, 102303732909772800, -214535676186316800, -39415604768893680, -1294983960883200, -5160061960305000, -22421738108478660, 7338242445004800, -99713764988006400, 24287437390532400, -6474919804416000, -924025013755200, 953252082316800, -8813085289344000, -5179935843532800],
  [138833072139686400, -17266452811776000, 185614367726592000, -139642437115238400, 33669582982963200, -39281180146790400, 28921308459724800, 80720666895052800, -41007825427968000, -321156022299033600, -190794303570124800, -214535676186316800, 499000486260326400, 17266452811776000, 42734470709145600, -3372354064800000, 26331340537958400, -48777729193267200, 227917177115443200, -37554534865612800, 3021629242060800, -1731141753264000, 3669121222502400, 19748505403468800, 9404371368705600],
  [190021326602713200, 172664528117760000, -803753378388172800, -120136741204435200, 57247099151387040, 17266452811776000, -63885875403571200, 50936035794739200, -293961359120486400, 98850442347417600, 8640392963605200, -39415604768893680, 17266452811776000, 582742782397440000, -263313405379584000, 21583066014720000, 138131622494208000, 84173957457408000, 8921074500307200, -77267376332697600, 31511276381491200, 12635549529919680, -39389095476864000, 1070394318422898, -32374599022080000],
  [-75109069731225600, -108778652714188800, 582742782397440000, 37714146271401600, -954176401432800, 37981026858163200, 1726645281177600, -82447312176230400, 58274278239744000, -158419704548044800, 21087329967194400, -1294983960883200, 42734470709145600, -263313405379584000, 246910275208396800, 40144502787379200, -15971468850892800, -863322640588800, 8201565085593600, -2158306601472000, -33669582982963200, 6393916707225600, 26169467542848000, 242809492665600, 25899679217664000],
  [-207197433741312000, -3738103984936230, 60432584841216000, 115685233838899200, 18561436772659200, 85900602738585600, -31079615061196800, -149786478142156800, -55473274080570600, -5179935843532800, 34812811010930400, -5160061960305000, -3372354064800000, 21583066014720000, 40144502787379200, 87627248019763200, 38417857506201600, 51799358435328000, -3794032399007340, -24779214579634200, -1726645281177600, 17041853506662600, 1301307124754700, 0, 108085128337914000],
  [23309711295897600, 43553487541021038, -99282103667712000, 4316613202944000, 40144502787379200, 57842616919449600, -86763925379174400, -31079615061196800, -135109993252147200, 15539807530598400, 6906581124710400, -22421738108478660, 26331340537958400, 138131622494208000, -15971468850892800, 38417857506201600, 83742296137113600, 98850442347417600, 11223134281541490, -52662681075916800, -2262006488964600, 14266517665029000, -5683099514998976, 1429878123475200, -21583066014720000],
  [-16403130171187200, 48346067872972800, -48346067872972800, 74245747090636800, 48777729193267200, 108346991393894400, -164509169311540560, -74677408410931200, -146333187579801600, 102735394230067200, 32806260342374400, 7338242445004800, -48777729193267200, 84173957457408000, -863322640588800, 51799358435328000, 98850442347417600, 181297754523648000, -20719743374131200, -67339165965926400, -7769903765299200, 20611828044057600, -1241026295846400, -957748554403200, -57410955599155200],
  [58682333081584800, -3779604755599820, 66475843325337600, -58975727885222400, 15085382820366600, -17844903622835520, 10685390342609220, 38849518826496000, -15509993317770540, -136836638533324800, -91943861222707200, -99713764988006400, 227917177115443200, 8921074500307200, 8201565085593600, -3794032399007340, 11223134281541490, -20719743374131200, 108346991393894400, -16105237307323020, 3453290562355200, -1179480834163800, 937514430014400, 9286338976437600, 3884951882649600],
  [-39332209535677800, -23309711295897600, 31079615061196800, 9332979859375200, -28693792016961120, -39712841467084800, 62159230122393600, 18993098092953600, 88058909340057600, 5611597163827200, -184706489759400, 24287437390532400, -37554534865612800, -77267376332697600, -2158306601472000, -24779214579634200, -52662681075916800, -67339165965926400, -16105237307323020, 41871148068556800, 431661320294400, -8958327997698240, 1998869424803202, -1611821194398849, 25899679217664000],
  [-6043258484121600, 12086516968243200, -75972392371814400, -3694969260360000, 907063343978400, -5611597163827200, 7338242445004800, 6906581124710400, -1294983960883200, 14676484890009600, -4316613202944000, -6474919804416000, 3021629242060800, 31511276381491200, -33669582982963200, -1726645281177600, -2262006488964600, -7769903765299200, 3453290562355200, 431661320294400, 12086516968243200, -1362397742361600, -3984965692191078, 480560454234000, 9496549046476800],
  [-31727107041638400, 3248247531969384, 4594640609193600, 21767108762877744, 6639385680041296, 20592269439277200, -16079157259771200, -27592600958193600, -21358227475317600, 3992867212723200, 7061709411691200, -924025013755200, -1731141753264000, 12635549529919680, 6393916707225600, 17041853506662600, 14266517665029000, 20611828044057600, -1179480834163800, -8958327997698240, -1362397742361600, 4388758887811200, 0, 0, 12949839608832000],
  [-7375226567575104, -13251473612329344, 69713303227545600, 6113030734006560, -2032809646022400, 2643925586803200, 154911629301352, -7122411784857600, 13759204584384000, -13867119914457600, 377703655257600, 953252082316800, 3669121222502400, -39389095476864000, 26169467542848000, 1301307124754700, -5683099514998976, -1241026295846400, 937514430014400, 1998869424803202, -3984965692191078, 0, 3453290562355200, 0, -377703655257600],
  [3267811088791200, 0, 5018062848422400, -4073803710278400, 1645708783622400, -1173579214550400, 283277741443200, 3208232833646400, -1807581778732800, -11088300165062400, -8156600364729600, -8813085289344000, 19748505403468800, 1070394318422898, 242809492665600, 0, 1429878123475200, -957748554403200, 9286338976437600, -1611821194398849, 480560454234000, 0, 0, 863322640588800, 818357919724800],
  [-439431224059699200, -32806260342374400, 68202488606515200, 195974239413657600, -12949839608832000, 62590891442688000, 84605618777702400, -211082385623961600, 43166132029440000, -39712841467084800, 26763001858252800, -5179935843532800, 9404371368705600, -32374599022080000, 25899679217664000, 108085128337914000, -21583066014720000, -57410955599155200, 3884951882649600, 25899679217664000, 9496549046476800, 12949839608832000, -377703655257600, 818357919724800, 274104938386944000]
]
private def n6L4Sqs_V3_rest_c0 : List (ℤ × List ℤ) := [
  (421544258100, [46960, 3120, -12064, -25456, 896, -9512, -1968, 22864, -4776, -4648, -4736, -3000, 7184, 9832, -3888, -10720, 1208, -848, 3032, -2032, -312, -1642, -381, 169, -22728]),
  (105386064525, [0, 25344, -105920, 4944, 6352, 8000, -15632, -1344, -30736, 33072, 1616, -144, -10160, 61344, -39792, 3856, 16096, 18960, -2944, -7936, 4784, 2056, -4892, -83, -1360]),
  (421544258100, [0, 0, 28032, 4456, 4216, 8328, -12696, -5576, -8208, -5168, -2160, -4272, 9576, -7464, 11240, 4264, 7128, 13352, 4280, -5680, -2192, 1634, 1255, 429, -5160]),
  (105386064525, [0, 0, 0, 18784, -2848, 8320, -16816, -6400, 6064, 36464, 11760, 18240, -39744, -17936, -1744, -3328, -2240, 16144, -17344, 1280, -2784, 272, 1190, -1577, -16576]),
  (105386064525, [0, 0, 0, 0, 11312, 11904, -13728, -9392, -22704, -5408, 3248, -6384, 8080, 18224, 5552, 9968, 13856, 15664, 2896, -10752, 768, 2700, -450, 371, 336]),
  (421544258100, [0, 0, 0, 0, 0, 7296, -2568, -10256, -7912, -1448, 6272, 1152, -3840, 7936, 3888, 5576, 3256, 3528, -2304, -3192, -600, 1110, 136, -339, 2056]),
  (421544258100, [0, 0, 0, 0, 0, 0, 6112, -3296, 312, -5512, 528, -560, 2784, 2712, 896, 1176, -1392, -4432, 960, 688, -424, -44, 42, -15, 4384]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 12912, 3456, 2752, -5056, -784, 2192, -5424, -2832, -4496, -16, 960, 1984, 1440, 960, -528, -266, 345, -3872]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 7744, 3688, -1728, -1328, 1056, -7696, -3032, -1560, -4120, -1464, 1528, 888, 2224, -824, 159, 105, -1456]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 20720, 19952, 19200, -45520, -2592, 6048, -960, -288, 3376, -22160, 1760, -464, -104, 8, -1847, -5936]),
  (1686177032400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2808, 1632, -3584, 544, 884, 356, 120, -104, -1800, 4, 24, 53, -28, -156, 196]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4384, -3480, 1136, 1200, -368, 728, 152, -1688, 544, -1440, 142, 85, -186, -464]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9664, 16, -1120, -144, -272, 352, 2880, -784, -144, 8, 130, 231, -128]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3928, -56, 928, 416, -248, -88, -216, -136, 88, -125, 6, 736]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3264, 304, 272, 8, -144, -240, -168, 84, 61, -24, 344])
]
private def n6L4Sqs_V3_rest_c1 : List (ℤ × List ℤ) := [
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4160, 464, 1392, -560, -1344, 848, 188, -134, 9, 1648]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4144, 848, 1088, -32, -1360, 224, -86, -7, -608]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2152, -152, -328, -192, 124, 16, 45, -920]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1752, -144, 280, 12, 5, 59, 160]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4032, -2416, 32, 192, -107, 464]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4096, -124, -218, 29, 176]),
  (421544258100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 436, 17, -18, 536]),
  (1686177032400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, -13, -156]),
  (105386064525, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 461, 384]),
  (4124550894245510400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (120325593032064000, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (11448786698496000, [1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (7823861430336000, [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (28057985819136000, [2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2077370103916800, [2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c2 : List (ℤ × List ℤ) := [
  (30054419425497600, [2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10197998691955200, [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (24092097438931200, [2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (35045503441401600, [2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (22014727335014400, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (33264900495187200, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (23687414951155200, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (24832239019257600, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (27032790183436800, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19964336063616000, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (22041706167532800, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (5018062848422400, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (35045503441401600, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (25641428125017600, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (6016279651603200, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c3 : List (ℤ × List ℤ) := [
  (2001492137458800, [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (628956868353156, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (23817250582650, [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (30243271253126400, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (37338704205465600, [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (28867350794688000, [0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (580541330417664, [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8228543918112000, [0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (7172294992282112, [0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19910378398579200, [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14919294382675200, [0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1537793453548800, [0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10575702347212800, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8466260664538880, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3507248227392000, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c4 : List (ℤ × List ℤ) := [
  (16645939663852800, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2428094926656000, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13844023681474560, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (9555130798246656, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (9334676051366400, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (2543053101935360, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (161872995110400, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (4667338025683200, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (698239671492048, [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (146654325959316, [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (18337175227350, [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (34451969125996800, [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (4514457974745600, [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2104348936435200, [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10197998691955200, [0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c5 : List (ℤ × List ℤ) := [
  (1241026295846400, [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (39389095476864000, [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (64965028704307200, [0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31079615061196800, [0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14406696564825600, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (11762770978022400, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (17752071797107200, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (45378396295948800, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20881616369241600, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (11169236662617600, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (39874714462195200, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (22500346320345600, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (26277382872921600, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (12626093618611200, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (39389095476864000, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c6 : List (ℤ × List ℤ) := [
  (493308139346400, [0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (746133336837000, [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (65128587876450, [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (24604695256780800, [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (45540269291059200, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (620513147923200, [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (39011391821606400, [0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2293200764064000, [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3210481069689600, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (71682758001388800, [0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (51718421937772800, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (57815638086931200, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (78616317958617600, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (49506157671264000, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (30265937954380800, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c7 : List (ℤ × List ℤ) := [
  (3399332897318400, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (41574380910854400, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10575702347212800, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (27221642011065600, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (22274260342387200, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (4314457137312000, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (2372666195525136, [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (885675819436380, [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (70714049296275, [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (1834560611251200, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (32077831864377600, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3507248227392000, [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (43274047359513600, [0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8579268740851200, [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4505465030572800, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c8 : List (ℤ × List ℤ) := [
  (2643925586803200, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2482052591692800, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14433675397344000, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (358367905405440, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10483529268844800, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14541590727417600, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18318627279993600, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19020076925472000, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (8417395745740800, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (5893745727905280, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (11244554869766400, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (377127316305376, [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (33968339038200, [0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (68500941941250, [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (29056202622316800, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
]
private def n6L4Sqs_V3_rest_c9 : List (ℤ × List ℤ) := [
  (6879602292192000, [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13732225751865600, [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (22527325152864000, [0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (46808274419424000, [0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (33399794657779200, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (39308158979308800, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (51826337267846400, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (45702142286169600, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2244783535276800, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (21232341191980800, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (47914406552678400, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31646170544083200, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (1416515539998720, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (863322640588800, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (12437241790982400, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c10 : List (ℤ × List ℤ) := [
  (1705468194343200, [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (134894162592000, [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (15597137549700, [0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (10467787017139200, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (37473598368057600, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (40009608624787200, [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16052405348448000, [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19154971088064000, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (6243580455033600, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14406696564825600, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31727107041638400, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12922860776313600, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16322193673632000, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8417395745740800, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (42416366877058560, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c11 : List (ℤ × List ℤ) := [
  (855695128753920, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (22365452157753600, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (25521975562406400, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (2007312475425600, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (371712297578944, [0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (201076611113700, [0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (34398011460960000, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (5314830006124800, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14892315550156800, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (38282963343609600, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (48076279547788800, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (38175048013536000, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (60351648343660800, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (57869595751968000, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10710596509804800, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c12 : List (ℤ × List ℤ) := [
  (65828351344896000, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (45432353960985600, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (43705708679808000, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (23903245611302400, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (2320179596582400, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (3800643031029600, [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (165666893433300, [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (40749278283000, [0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (11654855647948800, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (23930224443820800, [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16807812658963200, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (33503328337163520, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (7661988435225600, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (68202488606515200, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (21448171852128000, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c13 : List (ℤ × List ℤ) := [
  (6421620771763200, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (37608492530649600, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1348941625920000, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (13283870074152960, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (18372584945030400, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (19047055757990400, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (3319409485803600, [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (939622151304900, [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (198441959500575, [0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (25899679217664000, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (72006503991609600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16888749156518400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (62752764437798400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (76431032524627200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14865336717638400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c14 : List (ℤ × List ℤ) := [
  (27086747848473600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4991084015904000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (83931147964742400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (33156985165113600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (12626093618611200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (30081398258016000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (1126366257643200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (193488814467900, [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (9590131871775, [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (19478717078284800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (21529108349683200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (62078293624838400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16673231153779200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4397549700499200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18345606112512000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c15 : List (ℤ × List ℤ) := [
  (4640359193164800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (42842386039219200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (29299012114982400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (8561439181209600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (7985734425446400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (2342099898003600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (263886705570600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (35761004562150, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (9901231534252800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (18696330935251200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (21884642697304320, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13516395091718400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (32015057492947200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (34003356256343040, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (45216523300838400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c16 : List (ℤ × List ℤ) := [
  (45432353960985600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (8208611233804800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (18129775452364800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (1864911797834400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (572316587747100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (2353622107725, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (40063566289824000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (78319550800915200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (25899679217664000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31781064706675200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (15404913368006400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (76161244199443200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (77806952983065600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (7176369449894400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (36907042885171200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c17 : List (ℤ × List ℤ) := [
  (1059481235358000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (326275255769400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (6533936000550, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (1978447718016000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (9739358539142400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (6609813967008000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (62752764437798400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2805798581913600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
  (29421202855833600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (26115509877811200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (20881616369241600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (1587329511043920, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (1558449122195700, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (309756034469028, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (2347158429100800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
]
private def n6L4Sqs_V3_rest_c18 : List (ℤ × List ℤ) := [
  (3723078887539200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (9901231534252800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (31619191711564800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (16349172506150400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (15135125042822400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (30270250085644800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (1087771922185200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (146697401818800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (43629830713350, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (13705246919347200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (30782847903494400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (28408710641875200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (2214664037832960, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (2589967921766400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (11277151992691200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c19 : List (ℤ × List ℤ) := [
  (2463976125559200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -1, 0, 0, 0]),
  (459061697070900, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (94215141685350, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (11336262581280000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (18399563777548800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]),
  (18041309400226560, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]),
  (22581282817900800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0]),
  (11358088490246400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0]),
  (339500327905200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -1, 0, 0, 0]),
  (488723357516128, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, -1, 0, 0]),
  (73559473038450, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, -1, 0]),
  (31133572726233600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]),
  (33399794657779200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]),
  (4208697872870400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
  (20422976216428800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c20 : List (ℤ × List ℤ) := [
  (1927300348033200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -1, 0, 0, 0]),
  (636110285472900, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0]),
  (8641657291050, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, -1, 0]),
  (23633457286118400, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]),
  (4971471872014080, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0]),
  (13462437426681600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0]),
  (79250320522800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0]),
  (158500641045600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, -1, 0, 0]),
  (304811627294475, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 1, 0]),
  (36205593239692800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1]),
  (17994881289772800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]),
  (1231227695429760, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0]),
  (209349505806756, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 1, 0, 0]),
  (105662725101339, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 1, 0]),
  (19020076925472000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1])
]
private def n6L4Sqs_V3_rest_c21 : List (ℤ × List ℤ) := [
  (499014533446800, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -1, 0, 0, 0]),
  (472019616142284, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, -1, 0, 0]),
  (97165951492050, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, -1, 0]),
  (21933790837459200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]),
  (188008739112600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0]),
  (58278493682325, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1, 0]),
  (1893576807385200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -4]),
  (31721205422025, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0]),
  (236486328794100, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8]),
  (10608863828850, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -16]),
  (1847943978631640064, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (2861463941708080128, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (1871901052762675200, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (243595442281384704, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (650975648697382400, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c22 : List (ℤ × List ℤ) := [
  (516208912120903680, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (386513877485409792, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (237530634436166400, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (359982770292088320, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (180299537720467200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (373323794653017600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (347229491348112640, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (122115188922451200, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (140692868641047552, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (521345964080793600, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (559044546526318080, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (400906220338141952, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (285835088374314240, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (474508842680823040, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
  (637622629700627712, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])
]
private def n6L4Sqs_V3_rest_c23 : List (ℤ × List ℤ) := [
  (558586061694791424, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (20689232458566560, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
  (6228013612040836, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (2014011057236283, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])
]
private def n6L4Sqs_V3_rest : List (ℤ × List ℤ) := n6L4Sqs_V3_rest_c0 ++ n6L4Sqs_V3_rest_c1 ++ n6L4Sqs_V3_rest_c2 ++ n6L4Sqs_V3_rest_c3 ++ n6L4Sqs_V3_rest_c4 ++ n6L4Sqs_V3_rest_c5 ++ n6L4Sqs_V3_rest_c6 ++ n6L4Sqs_V3_rest_c7 ++ n6L4Sqs_V3_rest_c8 ++ n6L4Sqs_V3_rest_c9 ++ n6L4Sqs_V3_rest_c10 ++ n6L4Sqs_V3_rest_c11 ++ n6L4Sqs_V3_rest_c12 ++ n6L4Sqs_V3_rest_c13 ++ n6L4Sqs_V3_rest_c14 ++ n6L4Sqs_V3_rest_c15 ++ n6L4Sqs_V3_rest_c16 ++ n6L4Sqs_V3_rest_c17 ++ n6L4Sqs_V3_rest_c18 ++ n6L4Sqs_V3_rest_c19 ++ n6L4Sqs_V3_rest_c20 ++ n6L4Sqs_V3_rest_c21 ++ n6L4Sqs_V3_rest_c22 ++ n6L4Sqs_V3_rest_c23
private def n6L4Sqs_V3 : List (ℤ × List ℤ) := n6L4Sqs_V3_rest ++ [(n6L4WtUniq, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

private def n6L4V_V3p_0 : List N6L4Tag := [(17, 0, 8, 0, 9, -1), (17, 0, 9, 0, 8, 1), (17, 0, 8, 9, 0, 1), (17, 0, 9, 8, 0, -1), (17, 8, 0, 0, 9, 1), (17, 9, 0, 0, 8, -1), (17, 8, 0, 9, 0, -1), (17, 9, 0, 8, 0, 1)]
private def n6L4Vc_V3p_0 : List N6L4Tag := [(17, 0, 8, 0, 9, -8)]
private def n6L4U_V3p_0 : List N6L4Tag := [(10, 0, 1, 0, 9, -34101244303257600), (10, 0, 1, 8, 1, -863322640588800), (10, 0, 9, 0, 1, 34101244303257600), (10, 8, 1, 0, 1, 863322640588800), (10, 0, 1, 1, 8, 863322640588800), (10, 0, 1, 9, 0, 34101244303257600), (10, 0, 9, 1, 0, -34101244303257600), (10, 8, 1, 1, 0, -863322640588800), (10, 1, 0, 0, 9, 34101244303257600), (10, 1, 0, 8, 1, 863322640588800), (10, 1, 8, 0, 1, -863322640588800), (10, 9, 0, 0, 1, -34101244303257600), (10, 1, 0, 1, 8, -863322640588800), (10, 1, 0, 9, 0, -34101244303257600), (10, 1, 8, 1, 0, 863322640588800), (10, 9, 0, 1, 0, 34101244303257600), (3, 0, 8, 0, 9, 20012425408857000), (3, 0, 8, 8, 1, 7338242445004800), (3, 0, 16, 0, 1, 1607635724286060), (3, 8, 0, 0, 9, -20012425408857000), (3, 8, 0, 8, 1, -7338242445004800), (3, 16, 0, 0, 1, -1607635724286060), (11, 0, 8, 0, 1, -31942937701785600), (11, 8, 0, 0, 1, 31942937701785600), (3, 0, 8, 1, 8, -7338242445004800), (3, 0, 8, 9, 0, -20012425408857000), (3, 0, 16, 1, 0, -1607635724286060), (3, 8, 0, 1, 8, 7338242445004800), (3, 8, 0, 9, 0, 20012425408857000), (3, 16, 0, 1, 0, 1607635724286060), (11, 0, 8, 1, 0, 31942937701785600), (11, 8, 0, 1, 0, -31942937701785600), (3, 0, 1, 0, 16, -1607635724286060), (3, 0, 1, 16, 0, 1607635724286060), (3, 0, 9, 0, 8, -20012425408857000), (3, 0, 9, 8, 0, 20012425408857000), (3, 8, 1, 0, 8, -7338242445004800), (3, 8, 1, 8, 0, 7338242445004800), (11, 0, 1, 0, 8, 31942937701785600), (11, 0, 1, 8, 0, -31942937701785600), (3, 1, 0, 0, 16, 1607635724286060), (3, 1, 0, 16, 0, -1607635724286060), (3, 1, 8, 0, 8, 7338242445004800), (3, 1, 8, 8, 0, -7338242445004800), (3, 9, 0, 0, 8, 20012425408857000), (3, 9, 0, 8, 0, -20012425408857000), (11, 1, 0, 0, 8, -31942937701785600), (11, 1, 0, 8, 0, 31942937701785600)]
private def n6L4V_V3p_1 : List N6L4Tag := [(17, 0, 8, 1, 8, -1), (17, 1, 8, 0, 8, 1), (17, 0, 8, 8, 1, 1), (17, 1, 8, 8, 0, -1), (17, 8, 0, 1, 8, 1), (17, 8, 1, 0, 8, -1), (17, 8, 0, 8, 1, -1), (17, 8, 1, 8, 0, 1)]
private def n6L4Vc_V3p_1 : List N6L4Tag := [(17, 0, 8, 1, 8, -8)]
private def n6L4U_V3p_1 : List N6L4Tag := [(10, 0, 1, 0, 9, -863322640588800), (10, 0, 1, 8, 1, -5179935843532800), (10, 0, 9, 0, 1, 863322640588800), (10, 8, 1, 0, 1, 5179935843532800), (10, 0, 1, 1, 8, 5179935843532800), (10, 0, 1, 9, 0, 863322640588800), (10, 0, 9, 1, 0, -863322640588800), (10, 8, 1, 1, 0, -5179935843532800), (10, 1, 0, 0, 9, 863322640588800), (10, 1, 0, 8, 1, 5179935843532800), (10, 1, 8, 0, 1, -5179935843532800), (10, 9, 0, 0, 1, -863322640588800), (10, 1, 0, 1, 8, -5179935843532800), (10, 1, 0, 9, 0, -863322640588800), (10, 1, 8, 1, 0, 5179935843532800), (10, 9, 0, 1, 0, 863322640588800), (3, 0, 8, 0, 9, -6906581124710400), (3, 0, 8, 8, 1, 2158306601472000), (3, 0, 16, 0, 1, 794891537029170), (3, 8, 0, 0, 9, 6906581124710400), (3, 8, 0, 8, 1, -2158306601472000), (3, 16, 0, 0, 1, -794891537029170), (11, 0, 8, 0, 1, 2589967921766400), (11, 8, 0, 0, 1, -2589967921766400), (3, 0, 8, 1, 8, -2158306601472000), (3, 0, 8, 9, 0, 6906581124710400), (3, 0, 16, 1, 0, -794891537029170), (3, 8, 0, 1, 8, 2158306601472000), (3, 8, 0, 9, 0, -6906581124710400), (3, 16, 0, 1, 0, 794891537029170), (11, 0, 8, 1, 0, -2589967921766400), (11, 8, 0, 1, 0, 2589967921766400), (3, 0, 1, 0, 16, -794891537029170), (3, 0, 1, 16, 0, 794891537029170), (3, 0, 9, 0, 8, 6906581124710400), (3, 0, 9, 8, 0, -6906581124710400), (3, 8, 1, 0, 8, -2158306601472000), (3, 8, 1, 8, 0, 2158306601472000), (11, 0, 1, 0, 8, -2589967921766400), (11, 0, 1, 8, 0, 2589967921766400), (3, 1, 0, 0, 16, 794891537029170), (3, 1, 0, 16, 0, -794891537029170), (3, 1, 8, 0, 8, 2158306601472000), (3, 1, 8, 8, 0, -2158306601472000), (3, 9, 0, 0, 8, -6906581124710400), (3, 9, 0, 8, 0, 6906581124710400), (11, 1, 0, 0, 8, 2589967921766400), (11, 1, 0, 8, 0, -2589967921766400)]
private def n6L4V_V3p_2 : List N6L4Tag := [(25, 0, 1, 0, 8, -1), (25, 1, 0, 0, 8, 1), (25, 0, 1, 8, 0, 1), (25, 1, 0, 8, 0, -1), (25, 0, 8, 0, 1, 1), (25, 0, 8, 1, 0, -1), (25, 8, 0, 0, 1, -1), (25, 8, 0, 1, 0, 1)]
private def n6L4Vc_V3p_2 : List N6L4Tag := [(25, 0, 1, 0, 8, -8)]
private def n6L4U_V3p_2 : List N6L4Tag := [(10, 0, 1, 0, 9, -31942937701785600), (10, 0, 1, 8, 1, 2589967921766400), (10, 0, 9, 0, 1, 31942937701785600), (10, 8, 1, 0, 1, -2589967921766400), (10, 0, 1, 1, 8, -2589967921766400), (10, 0, 1, 9, 0, 31942937701785600), (10, 0, 9, 1, 0, -31942937701785600), (10, 8, 1, 1, 0, 2589967921766400), (10, 1, 0, 0, 9, 31942937701785600), (10, 1, 0, 8, 1, -2589967921766400), (10, 1, 8, 0, 1, 2589967921766400), (10, 9, 0, 0, 1, -31942937701785600), (10, 1, 0, 1, 8, 2589967921766400), (10, 1, 0, 9, 0, -31942937701785600), (10, 1, 8, 1, 0, -2589967921766400), (10, 9, 0, 1, 0, 31942937701785600), (3, 0, 8, 0, 9, 28057985819136000), (3, 0, 8, 8, 1, 5611597163827200), (3, 0, 16, 0, 1, 431661320294400), (3, 8, 0, 0, 9, -28057985819136000), (3, 8, 0, 8, 1, -5611597163827200), (3, 16, 0, 0, 1, -431661320294400), (11, 0, 8, 0, 1, -37986196185907200), (11, 8, 0, 0, 1, 37986196185907200), (3, 0, 8, 1, 8, -5611597163827200), (3, 0, 8, 9, 0, -28057985819136000), (3, 0, 16, 1, 0, -431661320294400), (3, 8, 0, 1, 8, 5611597163827200), (3, 8, 0, 9, 0, 28057985819136000), (3, 16, 0, 1, 0, 431661320294400), (11, 0, 8, 1, 0, 37986196185907200), (11, 8, 0, 1, 0, -37986196185907200), (3, 0, 1, 0, 16, -431661320294400), (3, 0, 1, 16, 0, 431661320294400), (3, 0, 9, 0, 8, -28057985819136000), (3, 0, 9, 8, 0, 28057985819136000), (3, 8, 1, 0, 8, -5611597163827200), (3, 8, 1, 8, 0, 5611597163827200), (11, 0, 1, 0, 8, 37986196185907200), (11, 0, 1, 8, 0, -37986196185907200), (3, 1, 0, 0, 16, 431661320294400), (3, 1, 0, 16, 0, -431661320294400), (3, 1, 8, 0, 8, 5611597163827200), (3, 1, 8, 8, 0, -5611597163827200), (3, 9, 0, 0, 8, 28057985819136000), (3, 9, 0, 8, 0, -28057985819136000), (11, 1, 0, 0, 8, -37986196185907200), (11, 1, 0, 8, 0, 37986196185907200)]
private def n6L4V_V3p_3 : List N6L4Tag := [(24, 0, 2, 0, 8, -1), (24, 2, 0, 0, 8, 1), (24, 0, 2, 8, 0, 1), (24, 2, 0, 8, 0, -1), (24, 0, 8, 0, 2, 1), (24, 0, 8, 2, 0, -1), (24, 8, 0, 0, 2, -1), (24, 8, 0, 2, 0, 1)]
private def n6L4Vc_V3p_3 : List N6L4Tag := [(24, 0, 2, 0, 8, -8)]
private def n6L4U_V3p_3 : List N6L4Tag := [(10, 0, 1, 0, 9, 1607635724286060), (10, 0, 1, 8, 1, 794891537029170), (10, 0, 9, 0, 1, -1607635724286060), (10, 8, 1, 0, 1, -794891537029170), (10, 0, 1, 1, 8, -794891537029170), (10, 0, 1, 9, 0, -1607635724286060), (10, 0, 9, 1, 0, 1607635724286060), (10, 8, 1, 1, 0, 794891537029170), (10, 1, 0, 0, 9, -1607635724286060), (10, 1, 0, 8, 1, -794891537029170), (10, 1, 8, 0, 1, 794891537029170), (10, 9, 0, 0, 1, 1607635724286060), (10, 1, 0, 1, 8, 794891537029170), (10, 1, 0, 9, 0, 1607635724286060), (10, 1, 8, 1, 0, -794891537029170), (10, 9, 0, 1, 0, -1607635724286060), (3, 0, 8, 0, 9, 1221523756629180), (3, 0, 8, 8, 1, -863322640588800), (3, 0, 16, 0, 1, -2589967921766400), (3, 8, 0, 0, 9, -1221523756629180), (3, 8, 0, 8, 1, 863322640588800), (3, 16, 0, 0, 1, 2589967921766400), (11, 0, 8, 0, 1, 431661320294400), (11, 8, 0, 0, 1, -431661320294400), (3, 0, 8, 1, 8, 863322640588800), (3, 0, 8, 9, 0, -1221523756629180), (3, 0, 16, 1, 0, 2589967921766400), (3, 8, 0, 1, 8, -863322640588800), (3, 8, 0, 9, 0, 1221523756629180), (3, 16, 0, 1, 0, -2589967921766400), (11, 0, 8, 1, 0, -431661320294400), (11, 8, 0, 1, 0, 431661320294400), (3, 0, 1, 0, 16, 2589967921766400), (3, 0, 1, 16, 0, -2589967921766400), (3, 0, 9, 0, 8, -1221523756629180), (3, 0, 9, 8, 0, 1221523756629180), (3, 8, 1, 0, 8, 863322640588800), (3, 8, 1, 8, 0, -863322640588800), (11, 0, 1, 0, 8, -431661320294400), (11, 0, 1, 8, 0, 431661320294400), (3, 1, 0, 0, 16, -2589967921766400), (3, 1, 0, 16, 0, 2589967921766400), (3, 1, 8, 0, 8, -863322640588800), (3, 1, 8, 8, 0, 863322640588800), (3, 9, 0, 0, 8, 1221523756629180), (3, 9, 0, 8, 0, -1221523756629180), (11, 1, 0, 0, 8, 431661320294400), (11, 1, 0, 8, 0, -431661320294400)]
private def n6L4V_V3p_4 : List N6L4Tag := [(24, 0, 1, 0, 9, -1), (24, 1, 0, 0, 9, 1), (24, 0, 1, 9, 0, 1), (24, 1, 0, 9, 0, -1), (24, 0, 9, 0, 1, 1), (24, 0, 9, 1, 0, -1), (24, 9, 0, 0, 1, -1), (24, 9, 0, 1, 0, 1)]
private def n6L4Vc_V3p_4 : List N6L4Tag := [(24, 0, 1, 0, 9, -8)]
private def n6L4U_V3p_4 : List N6L4Tag := [(10, 0, 1, 0, 9, 20012425408857000), (10, 0, 1, 8, 1, -6906581124710400), (10, 0, 9, 0, 1, -20012425408857000), (10, 8, 1, 0, 1, 6906581124710400), (10, 0, 1, 1, 8, 6906581124710400), (10, 0, 1, 9, 0, -20012425408857000), (10, 0, 9, 1, 0, 20012425408857000), (10, 8, 1, 1, 0, -6906581124710400), (10, 1, 0, 0, 9, -20012425408857000), (10, 1, 0, 8, 1, 6906581124710400), (10, 1, 8, 0, 1, -6906581124710400), (10, 9, 0, 0, 1, 20012425408857000), (10, 1, 0, 1, 8, -6906581124710400), (10, 1, 0, 9, 0, 20012425408857000), (10, 1, 8, 1, 0, 6906581124710400), (10, 9, 0, 1, 0, -20012425408857000), (3, 0, 8, 0, 9, -31511276381491200), (3, 0, 8, 8, 1, -431661320294400), (3, 0, 16, 0, 1, 1221523756629180), (3, 8, 0, 0, 9, 31511276381491200), (3, 8, 0, 8, 1, 431661320294400), (3, 16, 0, 0, 1, -1221523756629180), (11, 0, 8, 0, 1, 28057985819136000), (11, 8, 0, 0, 1, -28057985819136000), (3, 0, 8, 1, 8, 431661320294400), (3, 0, 8, 9, 0, 31511276381491200), (3, 0, 16, 1, 0, -1221523756629180), (3, 8, 0, 1, 8, -431661320294400), (3, 8, 0, 9, 0, -31511276381491200), (3, 16, 0, 1, 0, 1221523756629180), (11, 0, 8, 1, 0, -28057985819136000), (11, 8, 0, 1, 0, 28057985819136000), (3, 0, 1, 0, 16, -1221523756629180), (3, 0, 1, 16, 0, 1221523756629180), (3, 0, 9, 0, 8, 31511276381491200), (3, 0, 9, 8, 0, -31511276381491200), (3, 8, 1, 0, 8, 431661320294400), (3, 8, 1, 8, 0, -431661320294400), (11, 0, 1, 0, 8, -28057985819136000), (11, 0, 1, 8, 0, 28057985819136000), (3, 1, 0, 0, 16, 1221523756629180), (3, 1, 0, 16, 0, -1221523756629180), (3, 1, 8, 0, 8, -431661320294400), (3, 1, 8, 8, 0, 431661320294400), (3, 9, 0, 0, 8, -31511276381491200), (3, 9, 0, 8, 0, 31511276381491200), (11, 1, 0, 0, 8, 28057985819136000), (11, 1, 0, 8, 0, -28057985819136000)]
private def n6L4V_V3p_5 : List N6L4Tag := [(24, 0, 1, 1, 8, -1), (24, 1, 0, 1, 8, 1), (24, 0, 1, 8, 1, 1), (24, 1, 0, 8, 1, -1), (24, 1, 8, 0, 1, 1), (24, 1, 8, 1, 0, -1), (24, 8, 1, 0, 1, -1), (24, 8, 1, 1, 0, 1)]
private def n6L4Vc_V3p_5 : List N6L4Tag := [(24, 0, 1, 1, 8, -8)]
private def n6L4U_V3p_5 : List N6L4Tag := [(10, 0, 1, 0, 9, 7338242445004800), (10, 0, 1, 8, 1, 2158306601472000), (10, 0, 9, 0, 1, -7338242445004800), (10, 8, 1, 0, 1, -2158306601472000), (10, 0, 1, 1, 8, -2158306601472000), (10, 0, 1, 9, 0, -7338242445004800), (10, 0, 9, 1, 0, 7338242445004800), (10, 8, 1, 1, 0, 2158306601472000), (10, 1, 0, 0, 9, -7338242445004800), (10, 1, 0, 8, 1, -2158306601472000), (10, 1, 8, 0, 1, 2158306601472000), (10, 9, 0, 0, 1, 7338242445004800), (10, 1, 0, 1, 8, 2158306601472000), (10, 1, 0, 9, 0, 7338242445004800), (10, 1, 8, 1, 0, -2158306601472000), (10, 9, 0, 1, 0, -7338242445004800), (3, 0, 8, 0, 9, -431661320294400), (3, 0, 8, 8, 1, -4748274523238400), (3, 0, 16, 0, 1, -863322640588800), (3, 8, 0, 0, 9, 431661320294400), (3, 8, 0, 8, 1, 4748274523238400), (3, 16, 0, 0, 1, 863322640588800), (11, 0, 8, 0, 1, 5611597163827200), (11, 8, 0, 0, 1, -5611597163827200), (3, 0, 8, 1, 8, 4748274523238400), (3, 0, 8, 9, 0, 431661320294400), (3, 0, 16, 1, 0, 863322640588800), (3, 8, 0, 1, 8, -4748274523238400), (3, 8, 0, 9, 0, -431661320294400), (3, 16, 0, 1, 0, -863322640588800), (11, 0, 8, 1, 0, -5611597163827200), (11, 8, 0, 1, 0, 5611597163827200), (3, 0, 1, 0, 16, 863322640588800), (3, 0, 1, 16, 0, -863322640588800), (3, 0, 9, 0, 8, 431661320294400), (3, 0, 9, 8, 0, -431661320294400), (3, 8, 1, 0, 8, 4748274523238400), (3, 8, 1, 8, 0, -4748274523238400), (11, 0, 1, 0, 8, -5611597163827200), (11, 0, 1, 8, 0, 5611597163827200), (3, 1, 0, 0, 16, -863322640588800), (3, 1, 0, 16, 0, 863322640588800), (3, 1, 8, 0, 8, -4748274523238400), (3, 1, 8, 8, 0, 4748274523238400), (3, 9, 0, 0, 8, -431661320294400), (3, 9, 0, 8, 0, 431661320294400), (11, 1, 0, 0, 8, 5611597163827200), (11, 1, 0, 8, 0, -5611597163827200)]
private def n6L4Vs_V3p : List (List N6L4Tag) := [n6L4V_V3p_0, n6L4V_V3p_1, n6L4V_V3p_2, n6L4V_V3p_3, n6L4V_V3p_4, n6L4V_V3p_5]
private def n6L4Vcs_V3p : List (List N6L4Tag) := [n6L4Vc_V3p_0, n6L4Vc_V3p_1, n6L4Vc_V3p_2, n6L4Vc_V3p_3, n6L4Vc_V3p_4, n6L4Vc_V3p_5]
private def n6L4Us_V3p : List (List N6L4Tag) := [n6L4U_V3p_0, n6L4U_V3p_1, n6L4U_V3p_2, n6L4U_V3p_3, n6L4U_V3p_4, n6L4U_V3p_5]
private def n6L4G_V3p : List (List ℤ) := [
  [34101244303257600, 863322640588800, 31942937701785600, -1607635724286060, -20012425408857000, -7338242445004800],
  [863322640588800, 5179935843532800, -2589967921766400, -794891537029170, 6906581124710400, -2158306601472000],
  [31942937701785600, -2589967921766400, 37986196185907200, -431661320294400, -28057985819136000, -5611597163827200],
  [-1607635724286060, -794891537029170, -431661320294400, 2589967921766400, -1221523756629180, 863322640588800],
  [-20012425408857000, 6906581124710400, -28057985819136000, -1221523756629180, 31511276381491200, 431661320294400],
  [-7338242445004800, -2158306601472000, -5611597163827200, 863322640588800, 431661320294400, 4748274523238400]
]
private def n6L4Sqs_V3p : List (ℤ × List ℤ) := [
  (1686177032400, [140, 4, 135, -7, -85, -31]),
  (1686177032400, [0, 49, -41, -9, 89, -24]),
  (1686177032400, [0, 0, 44, 7, -34, -2]),
  (1686177032400, [0, 0, 0, 27, -10, 4]),
  (107915330073600, [0, 0, 0, 0, 5, -1]),
  (971237970662400, [0, 0, 0, 0, 0, 1]),
  (80936497555200, [1, -1, 0, 0, 0, 0]),
  (74191789425600, [1, 0, 1, 0, 0, 0]),
  (44817767465940, [1, 0, 0, 1, 0, 0]),
  (53081276703000, [1, 0, 0, 0, 1, 0]),
  (20234124388800, [1, 0, 0, 0, 0, -1]),
  (112973861170800, [0, 1, -1, 0, 0, 0]),
  (4074508833570, [0, 1, 0, -1, 0, 0]),
  (126463277430000, [0, 1, 0, 0, 1, 0]),
  (33723540648000, [0, 1, 0, 0, 0, 1]),
  (20234124388800, [0, 0, 1, 1, 0, 0]),
  (33723540648000, [0, 0, 1, 0, -1, 0]),
  (65760904263600, [0, 0, 1, 0, 0, -1]),
  (17593355495580, [0, 0, 0, 1, -1, 0]),
  (25292655486000, [0, 0, 0, 1, 0, -1]),
  (82622674587600, [0, 0, 0, 0, 1, 1]),
  (778913012679060, [1, 0, 0, 0, 0, 0]),
  (746274270584430, [0, 1, 0, 0, 0, 0]),
  (849833224329600, [0, 0, 1, 0, 0, 0]),
  (946906764677310, [0, 0, 0, 1, 0, 0]),
  (843233319362220, [0, 0, 0, 0, 1, 0]),
  (816109683681600, [0, 0, 0, 0, 0, 1])
]

/-! ### Part 4: Pure-Kernel Verification Theorems (`rfl`, pure kernel reduction) -/

private def n6L4DiffTree : N6L4MTree :=
  let t := n6L4SeedTree
  let t := n6L4AddMulRows 1 n6L4Vcs_triv n6L4Us_triv t
  let t := n6L4AddMulRows 3 n6L4Vcs_V2 n6L4Us_V2 t
  let t := n6L4AddMulRows 3 n6L4Vcs_V3 n6L4Us_V3 t
  let t := n6L4AddMulRows 3 n6L4Vcs_V3p n6L4Us_V3p t
  let t := n6L4AddMul3 (-(2 * n6L4Dtot)) n6L4PolyS2c n6L4PolyP6 n6L4PolyP6b t
  n6L4AddKeyVals n6L4PremOrbs t

private def n6L4CycTree : N6L4MTree :=
  let t0 := n6L4PremOrbs.foldl (fun acc (k, c) =>
    let ks := k - 27 * 16777216
    let k5 := n6L4CanonS5Conj (ks / 16777216) ((ks / 262144) % 64) ((ks / 4096) % 64)
                ((ks / 64) % 64) (ks % 64)
    n6L4TreeAdd k5 (5 * c) acc) n6L4SeedS5
  let t1 := n6L4TreeAdd (n6L4CanonS5Conj 27 0 0 0 0) (-(3000 * n6L4Dtot)) t0
  let t2 := n6L4TreeAdd (n6L4CanonS5Conj 18 9 0 0 0) (-(16000 * n6L4Dtot)) t1
  n6L4TreeAdd (n6L4CanonS5Conj 9 9 9 0 0) (-(6000 * n6L4Dtot)) t2

private theorem n6L4Seed_isZero : n6L4TreeIsZero n6L4SeedTree = true := rfl
private theorem n6L4RawB42_isZero : n6L4TreeIsZero n6L4RawSeedB42 = true := rfl
private theorem n6L4RawConj_isZero : n6L4TreeIsZero n6L4RawSeedConj = true := rfl
private theorem n6L4SeedS5_isZero : n6L4TreeIsZero n6L4SeedS5 = true := rfl

private theorem n6L4Valid_P6 : n6L4ValidTags 4 0 n6L4PolyP6 = true := rfl
private theorem n6L4Valid_P6b : n6L4ValidTags 0 4 n6L4PolyP6b = true := rfl
private theorem n6L4Valid_S2c : n6L4ValidTags 2 2 n6L4PolyS2c = true := rfl
private theorem n6L4Valid_S2 : n6L4ValidTags 7 7 n6L4PolyS2 = true := rfl
private theorem n6L4Valid_S2c7 : n6L4ValidTags 7 7 n6L4PolyS2c = true := rfl
set_option maxRecDepth 20000 in
private theorem n6L4S2_comp :
    n6L4CheckCompress .leaf n6L4GroupTriv [n6L4PolyS2] [n6L4PolyS2c] = true := rfl
set_option maxRecDepth 20000 in
private theorem n6L4P6_equiv :
    n6L4CheckEquiv .leaf n6L4GroupTriv [n6L4PolyP6] = true := rfl
set_option maxRecDepth 20000 in
private theorem n6L4P6b_equiv :
    n6L4CheckEquiv .leaf n6L4GroupTriv [n6L4PolyP6b] = true := rfl

private theorem n6L4Valid_V_triv : n6L4Vs_triv.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_V_V2 : n6L4Vs_V2.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_V_V3 : n6L4Vs_V3.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_V_V3p : n6L4Vs_V3p.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_Vc_triv : n6L4Vcs_triv.all (n6L4ValidTags 4 2) = true := rfl
private theorem n6L4Valid_Vc_V2 : n6L4Vcs_V2.all (n6L4ValidTags 4 2) = true := rfl
private theorem n6L4Valid_Vc_V3 : n6L4Vcs_V3.all (n6L4ValidTags 4 2) = true := rfl
private theorem n6L4Valid_Vc_V3p : n6L4Vcs_V3p.all (n6L4ValidTags 4 2) = true := rfl
private theorem n6L4Valid_Vc7_triv : n6L4Vcs_triv.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_Vc7_V2 : n6L4Vcs_V2.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_Vc7_V3 : n6L4Vcs_V3.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_Vc7_V3p : n6L4Vcs_V3p.all (n6L4ValidTags 7 7) = true := rfl
set_option maxRecDepth 8000 in
private theorem n6L4Valid_U_triv : n6L4Us_triv.all (n6L4ValidTags 2 4) = true := rfl
set_option maxRecDepth 8000 in
private theorem n6L4Valid_U_V2 : n6L4Us_V2.all (n6L4ValidTags 2 4) = true := rfl
set_option maxRecDepth 8000 in
private theorem n6L4Valid_U_V3 : n6L4Us_V3.all (n6L4ValidTags 2 4) = true := rfl
private theorem n6L4Valid_U_V3p : n6L4Us_V3p.all (n6L4ValidTags 2 4) = true := rfl
set_option maxRecDepth 8000 in
private theorem n6L4Valid_U7_triv : n6L4Us_triv.all (n6L4ValidTags 7 7) = true := rfl
set_option maxRecDepth 8000 in
private theorem n6L4Valid_U7_V2 : n6L4Us_V2.all (n6L4ValidTags 7 7) = true := rfl
set_option maxRecDepth 8000 in
private theorem n6L4Valid_U7_V3 : n6L4Us_V3.all (n6L4ValidTags 7 7) = true := rfl
private theorem n6L4Valid_U7_V3p : n6L4Us_V3p.all (n6L4ValidTags 7 7) = true := rfl

private theorem n6L4Prem_nonPole :
    n6L4PremOrbs.all (fun p =>
      let t0 := p.1 / 16777216
      decide (3 ≤ t0 / 8 ∧ 3 ≤ t0 % 8 ∧ t0 < 64)) = true := rfl

private theorem n6L4Chi_triv : n6L4GroupTriv.all (fun p => p.2 == 1 || p.2 == -1) = true := rfl
private theorem n6L4Chi_V2 : n6L4Group_V2.all (fun p => p.2 == 1 || p.2 == -1) = true := rfl
private theorem n6L4Chi_V3 : n6L4Group_V3.all (fun p => p.2 == 1 || p.2 == -1) = true := rfl
private theorem n6L4Chi_V3p : n6L4Group_V3p.all (fun p => p.2 == 1 || p.2 == -1) = true := rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckEquiv_triv : n6L4CheckEquiv .leaf n6L4GroupTriv n6L4Vs_triv = true := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckEquiv_V2 : n6L4CheckEquiv .leaf n6L4Group_V2 n6L4Vs_V2 = true := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckEquiv_V3 : n6L4CheckEquiv .leaf n6L4Group_V3 n6L4Vs_V3 = true := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckEquiv_V3p : n6L4CheckEquiv .leaf n6L4Group_V3p n6L4Vs_V3p = true := rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckComp_triv : n6L4CheckCompress .leaf n6L4GroupTriv n6L4Vs_triv n6L4Vcs_triv = true := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckComp_V2 : n6L4CheckCompress .leaf n6L4Group_V2 n6L4Vs_V2 n6L4Vcs_V2 = true := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckComp_V3 : n6L4CheckCompress .leaf n6L4Group_V3 n6L4Vs_V3 n6L4Vcs_V3 = true := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckComp_V3p : n6L4CheckCompress .leaf n6L4Group_V3p n6L4Vs_V3p n6L4Vcs_V3p = true := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckU_triv : n6L4CheckU n6L4RawSeedConj n6L4Vs_triv n6L4Us_triv n6L4G_triv = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckU_V2 : n6L4CheckU n6L4RawSeedConj n6L4Vs_V2 n6L4Us_V2 n6L4G_V2 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckU_V3 : n6L4CheckU n6L4RawSeedConj n6L4Vs_V3 n6L4Us_V3 n6L4G_V3 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4CheckU_V3p : n6L4CheckU n6L4RawSeedConj n6L4Vs_V3p n6L4Us_V3p n6L4G_V3p = true := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem n6L4DenseGram_triv :
    n6L4DenseGram n6L4Vs_triv.length n6L4Sqs_triv = n6L4ScaleMat n6L4M_triv n6L4G_triv := rfl
set_option maxRecDepth 20000 in
private theorem n6L4DenseGram_V2 :
    n6L4DenseGram n6L4Vs_V2.length n6L4Sqs_V2 = n6L4ScaleMat n6L4M_V2 n6L4G_V2 := rfl
set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem n6L4DenseGram_V3 :
    n6L4DenseGram n6L4Vs_V3.length n6L4Sqs_V3 = n6L4ScaleMat n6L4M_V3 n6L4G_V3 := rfl
private theorem n6L4DenseGram_V3p :
    n6L4DenseGram n6L4Vs_V3p.length n6L4Sqs_V3p = n6L4ScaleMat n6L4M_V3p n6L4G_V3p := rfl

set_option maxRecDepth 4000 in
private theorem n6L4Lens_triv : n6L4Sqs_triv.all (fun p => p.2.length == n6L4Vs_triv.length) = true := rfl
private theorem n6L4Lens_V2 : n6L4Sqs_V2.all (fun p => p.2.length == n6L4Vs_V2.length) = true := rfl
set_option maxRecDepth 4000 in
private theorem n6L4Lens_V3 : n6L4Sqs_V3.all (fun p => p.2.length == n6L4Vs_V3.length) = true := rfl
private theorem n6L4Lens_V3p : n6L4Sqs_V3p.all (fun p => p.2.length == n6L4Vs_V3p.length) = true := rfl

set_option maxRecDepth 4000 in
private theorem n6L4Pos_triv : n6L4Sqs_triv.all (fun p => decide (0 ≤ p.1)) = true := rfl
private theorem n6L4Pos_V2 : n6L4Sqs_V2.all (fun p => decide (0 ≤ p.1)) = true := rfl
set_option maxRecDepth 4000 in
private theorem n6L4Pos_V3_rest : n6L4Sqs_V3_rest.all (fun p => decide (0 ≤ p.1)) = true := rfl
private theorem n6L4Pos_V3p : n6L4Sqs_V3p.all (fun p => decide (0 ≤ p.1)) = true := rfl

private theorem n6L4CycTree_isZero : n6L4TreeIsZero n6L4CycTree = true := rfl

set_option maxRecDepth 250000 in
set_option maxHeartbeats 4000000 in
private theorem n6L4DiffTree_isZero : n6L4TreeIsZero n6L4DiffTree = true := rfl

/-! ### Part 5: Block SOS Definitions, Exact SOS Identity `G6_exact_sos`, and Global Theorems -/

private noncomputable def n6L4BlockRawRest (a b c d e : ℂ) : ℝ :=
  (1 / (n6L4Dtot * n6L4M_triv : ℝ)) *
    (n6L4Sqs_triv.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e n6L4Vs_triv u).sum +
  (3 / (n6L4Dtot * n6L4M_V2 : ℝ)) *
    (n6L4Sqs_V2.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e n6L4Vs_V2 u).sum +
  (3 / (n6L4Dtot * n6L4M_V3 : ℝ)) *
    (n6L4Sqs_V3_rest.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e n6L4Vs_V3 u).sum +
  (3 / (n6L4Dtot * n6L4M_V3p : ℝ)) *
    (n6L4Sqs_V3p.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e n6L4Vs_V3p u).sum

private noncomputable def n6L4BlockRawUniq (a b c d e : ℂ) : ℝ :=
  (3 * (n6L4WtUniq : ℝ) / (n6L4Dtot * n6L4M_V3 : ℝ)) *
    ‖((b + c) - (d + e)) * a ^ 3 * starRingEnd ℂ a ^ 2‖ ^ 2

private noncomputable def n6L4BlockRaw (a b c d e : ℂ) : ℝ :=
  n6L4BlockRawRest a b c d e + n6L4BlockRawUniq a b c d e

/-- One complete `S_4`-averaged positive SOS block (divided by `‖a‖^6`), splitting out the
    final `V3` uniqueness square. -/
noncomputable def G6SosBlockRest (a b c d e : ℂ) : ℝ :=
  (1 / (24 * ‖a‖ ^ 6)) * ∑ σ : Equiv.Perm (Fin 4),
    let g : Fin 4 → ℂ := ![b, c, d, e]
    n6L4BlockRawRest a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))

/-- The explicit `S_4`-averaged `V3` uniqueness square of one block (divided by `‖a‖^6`). -/
noncomputable def G6SosBlockUniq (a b c d e : ℂ) : ℝ :=
  (1 / (24 * ‖a‖ ^ 6)) * ∑ σ : Equiv.Perm (Fin 4),
    let g : Fin 4 → ℂ := ![b, c, d, e]
    n6L4BlockRawUniq a (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3))

/-- One complete `S_4`-symmetric positive SOS block for `S * G_6`. -/
noncomputable def G6SosBlock (a b c d e : ℂ) : ℝ :=
  G6SosBlockRest a b c d e + G6SosBlockUniq a b c d e

private lemma n6L4List_nonneg_of_pos {α : Type*} (xs : List (ℤ × α)) (f : α → ℝ)
    (hpos : xs.all (fun p => decide (0 ≤ p.1)) = true) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (xs.map fun (wt, x) => (wt : ℝ) * f x).sum := by
  apply List.sum_nonneg
  intro y hy; rw [List.mem_map] at hy
  obtain ⟨⟨wt, x⟩, hmem, rfl⟩ := hy
  have hwt : (0 : ℝ) ≤ (wt : ℝ) := by
    have := (List.all_eq_true.mp hpos) (wt, x) hmem
    simp only [decide_eq_true_eq] at this
    exact_mod_cast this
  exact mul_nonneg hwt (hf x)

private lemma n6L4BlockRawRest_nonneg (a b c d e : ℂ) : 0 ≤ n6L4BlockRawRest a b c d e := by
  unfold n6L4BlockRawRest
  have hD : (0 : ℝ) < (n6L4Dtot : ℝ) := by unfold n6L4Dtot; norm_num
  have hM1 : (0 : ℝ) < (n6L4M_triv : ℝ) := by unfold n6L4M_triv; norm_num
  have hM2 : (0 : ℝ) < (n6L4M_V2 : ℝ) := by unfold n6L4M_V2; norm_num
  have hM3 : (0 : ℝ) < (n6L4M_V3 : ℝ) := by unfold n6L4M_V3; norm_num
  have hM4 : (0 : ℝ) < (n6L4M_V3p : ℝ) := by unfold n6L4M_V3p; norm_num
  have h1 := n6L4List_nonneg_of_pos n6L4Sqs_triv (n6L4EvalDenseSqR a b c d e n6L4Vs_triv)
    n6L4Pos_triv (n6L4EvalDenseSqR_nonneg a b c d e n6L4Vs_triv)
  have h2 := n6L4List_nonneg_of_pos n6L4Sqs_V2 (n6L4EvalDenseSqR a b c d e n6L4Vs_V2)
    n6L4Pos_V2 (n6L4EvalDenseSqR_nonneg a b c d e n6L4Vs_V2)
  have h3 := n6L4List_nonneg_of_pos n6L4Sqs_V3_rest (n6L4EvalDenseSqR a b c d e n6L4Vs_V3)
    n6L4Pos_V3_rest (n6L4EvalDenseSqR_nonneg a b c d e n6L4Vs_V3)
  have h4 := n6L4List_nonneg_of_pos n6L4Sqs_V3p (n6L4EvalDenseSqR a b c d e n6L4Vs_V3p)
    n6L4Pos_V3p (n6L4EvalDenseSqR_nonneg a b c d e n6L4Vs_V3p)
  positivity

private lemma n6L4BlockRawUniq_nonneg (a b c d e : ℂ) : 0 ≤ n6L4BlockRawUniq a b c d e := by
  unfold n6L4BlockRawUniq
  have hD : (0 : ℝ) < (n6L4Dtot : ℝ) := by unfold n6L4Dtot; norm_num
  have hM3 : (0 : ℝ) < (n6L4M_V3 : ℝ) := by unfold n6L4M_V3; norm_num
  have hW : (0 : ℝ) < (n6L4WtUniq : ℝ) := by unfold n6L4WtUniq; norm_num
  positivity

lemma G6SosBlockRest_nonneg (a b c d e : ℂ) : 0 ≤ G6SosBlockRest a b c d e :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => n6L4BlockRawRest_nonneg _ _ _ _ _)

lemma G6SosBlockUniq_nonneg (a b c d e : ℂ) : 0 ≤ G6SosBlockUniq a b c d e :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => n6L4BlockRawUniq_nonneg _ _ _ _ _)

lemma G6SosBlock_nonneg (a b c d e : ℂ) : 0 ≤ G6SosBlock a b c d e :=
  add_nonneg (G6SosBlockRest_nonneg _ _ _ _ _) (G6SosBlockUniq_nonneg _ _ _ _ _)

private lemma n6L4EvalV3Last (a b c d e : ℂ) :
    n6L4EvalList a b c d e n6L4V_V3_24 = ((b + c) - (d + e)) * a ^ 3 * starRingEnd ℂ a ^ 2 := by
  unfold n6L4V_V3_24 n6L4EvalList n6L4Eval5 n6L4EvalTag
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg]
  norm_num; ring

private lemma n6L4EvalDenseSqR_V3_uniq (a b c d e : ℂ) :
    n6L4EvalDenseSqR a b c d e n6L4Vs_V3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] =
      ‖((b + c) - (d + e)) * a ^ 3 * starRingEnd ℂ a ^ 2‖ ^ 2 := by
  unfold n6L4EvalDenseSqR n6L4Vs_V3
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul, add_zero]
  rw [n6L4EvalV3Last]

private lemma n6L4_ofReal_list_sum {α : Type*} (xs : List α) (f : α → ℝ) :
    (((xs.map f).sum : ℝ) : ℂ) = (xs.map fun x => (f x : ℂ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma n6L4BlockRaw_cast (a b c d e : ℂ) :
    ((n6L4Dtot : ℂ) * (n6L4BlockRaw a b c d e : ℂ)) =
      1 * n6L4EvalGram a b c d e n6L4Vs_triv n6L4G_triv +
      3 * n6L4EvalGram a b c d e n6L4Vs_V2 n6L4G_V2 +
      3 * n6L4EvalGram a b c d e n6L4Vs_V3 n6L4G_V3 +
      3 * n6L4EvalGram a b c d e n6L4Vs_V3p n6L4G_V3p := by
  have hblk : ∀ (M : ℤ) (vs : List (List N6L4Tag)) (sqs : List (ℤ × List ℤ)) (gMat : List (List ℤ)),
      (M : ℂ) ≠ 0 →
      n6L4DenseGram vs.length sqs = n6L4ScaleMat M gMat →
      sqs.all (fun p => p.2.length == vs.length) = true →
      (1 / (M : ℂ)) * (((sqs.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e vs u).sum : ℝ) : ℂ) =
        n6L4EvalGram a b c d e vs gMat := by
    intro M vs sqs gMat hM hdg hlens
    rw [n6L4_ofReal_list_sum]
    have hmap : (sqs.map fun (wt, u) => (((wt : ℝ) * n6L4EvalDenseSqR a b c d e vs u : ℝ) : ℂ)) =
        (sqs.map fun (wt, u) => (wt : ℂ) * (n6L4EvalDenseSqR a b c d e vs u : ℂ)) := by
      apply List.map_congr_left; intro p _; simp
    rw [hmap, ← n6L4EvalGram_denseGram a b c d e vs sqs hlens, hdg, n6L4EvalGram_scaleMat]
    field_simp [hM]
  have h1 := hblk n6L4M_triv n6L4Vs_triv n6L4Sqs_triv n6L4G_triv
    (by unfold n6L4M_triv; norm_num) n6L4DenseGram_triv n6L4Lens_triv
  have h2 := hblk n6L4M_V2 n6L4Vs_V2 n6L4Sqs_V2 n6L4G_V2
    (by unfold n6L4M_V2; norm_num) n6L4DenseGram_V2 n6L4Lens_V2
  have h3 := hblk n6L4M_V3 n6L4Vs_V3 n6L4Sqs_V3 n6L4G_V3
    (by unfold n6L4M_V3; norm_num) n6L4DenseGram_V3 n6L4Lens_V3
  have h4 := hblk n6L4M_V3p n6L4Vs_V3p n6L4Sqs_V3p n6L4G_V3p
    (by unfold n6L4M_V3p; norm_num) n6L4DenseGram_V3p n6L4Lens_V3p
  have hv3_split : (n6L4Sqs_V3.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e n6L4Vs_V3 u).sum =
      (n6L4Sqs_V3_rest.map fun (wt, u) => (wt : ℝ) * n6L4EvalDenseSqR a b c d e n6L4Vs_V3 u).sum +
      (n6L4WtUniq : ℝ) * ‖((b + c) - (d + e)) * a ^ 3 * starRingEnd ℂ a ^ 2‖ ^ 2 := by
    unfold n6L4Sqs_V3
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [n6L4EvalDenseSqR_V3_uniq]
  have hD : (n6L4Dtot : ℂ) ≠ 0 := by unfold n6L4Dtot; norm_num
  have hM1 : (n6L4M_triv : ℂ) ≠ 0 := by unfold n6L4M_triv; norm_num
  have hM2 : (n6L4M_V2 : ℂ) ≠ 0 := by unfold n6L4M_V2; norm_num
  have hM3 : (n6L4M_V3 : ℂ) ≠ 0 := by unfold n6L4M_V3; norm_num
  have hM4 : (n6L4M_V3p : ℂ) ≠ 0 := by unfold n6L4M_V3p; norm_num
  rw [← h1, ← h2, ← h3, ← h4, hv3_split]
  unfold n6L4BlockRaw n6L4BlockRawRest n6L4BlockRawUniq
  push_cast
  field_simp [hD, hM1, hM2, hM3, hM4]
  ring

private lemma n6L4Block_avg_rows_eq_gram (grp : List (Equiv.Perm (Fin 4) × ℤ)) (hgrp : grp.length ≠ 0)
    (hchi : grp.all (fun p => p.2 == 1 || p.2 == -1) = true)
    (vs vcs us : List (List N6L4Tag)) (gMat : List (List ℤ))
    (hlen1 : vs.length = vcs.length) (hlen2 : vs.length = us.length) (hlen3 : vs.length = gMat.length)
    (hv : vs.all (n6L4ValidTags 7 7) = true) (hvc : vcs.all (n6L4ValidTags 7 7) = true)
    (hu : us.all (n6L4ValidTags 7 7) = true)
    (heq : n6L4CheckEquiv .leaf grp vs = true)
    (hcomp : n6L4CheckCompress .leaf grp vs vcs = true)
    (hcu : n6L4CheckU n6L4RawSeedConj vs us gMat = true)
    (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e =>
      ((vcs.zip us).map fun (vc, u) => n6L4EvalList a b c d e vc * n6L4EvalList a b c d e u).sum) a b c d e =
    n6L4AvgS4Conj (fun a b c d e => n6L4EvalGram a b c d e vs gMat) a b c d e := by
  have heq_s := n6L4_checkEquiv_sound .leaf rfl grp vs hv heq
  have hcomp_s := n6L4_checkCompress_sound .leaf rfl grp vs vcs hv hvc hcomp
  have hcu_s := n6L4_checkU_sound n6L4RawSeedConj n6L4RawConj_isZero vs us gMat hv hu hcu
  -- For every (u, row) ∈ us.zip gMat, u is grp-equivariant!
  have hu_eq : ∀ pair ∈ us.zip gMat, ∀ p ∈ grp, ∀ a' b' c' d' e' : ℂ,
      let g : Fin 4 → ℂ := ![b', c', d', e']
      n6L4EvalList a' (g (p.1 0)) (g (p.1 1)) (g (p.1 2)) (g (p.1 3)) pair.1 =
        (p.2 : ℂ) * n6L4EvalList a' b' c' d' e' pair.1 := by
    intro pair hmem p hp a' b' c' d' e'
    dsimp only
    rw [hcu_s pair hmem a' _ _ _ _, hcu_s pair hmem a' b' c' d' e', n6L4List_mul_sum, List.map_map]
    congr 1; apply List.map_congr_left
    intro q hq; rcases q with ⟨vj, g⟩
    have hvj : vj ∈ vs := (List.of_mem_zip hq).1
    simp only [Function.comp_apply, heq_s vj hvj p hp a' b' c' d' e', map_mul, map_intCast]; ring
  rw [n6L4AvgS4Conj_list_sum]
  unfold n6L4EvalGram
  rw [n6L4AvgS4Conj_list_sum]
  -- Prove term-by-term equality by simultaneous induction on (vs, vcs, us, gMat)!
  have hrec : ∀ (vs' vcs' us' : List (List N6L4Tag)) (gm' : List (List ℤ)),
      vs'.length = vcs'.length → vs'.length = us'.length → vs'.length = gm'.length →
      (∀ pair ∈ vs'.zip vcs', pair ∈ vs.zip vcs) →
      (∀ pair ∈ us'.zip gm', pair ∈ us.zip gMat) →
      ((vcs'.zip us').map fun (vc, u) =>
        n6L4AvgS4Conj (fun a b c d e => n6L4EvalList a b c d e vc * n6L4EvalList a b c d e u) a b c d e).sum =
      ((vs'.zip gm').map fun (vi, row) =>
        n6L4AvgS4Conj (fun a b c d e =>
          ((vs.zip row).map fun (vj, g) =>
            (g : ℂ) * (n6L4EvalList a b c d e vi * starRingEnd ℂ (n6L4EvalList a b c d e vj))).sum) a b c d e).sum := by
    intro vs'; induction vs' with
    | nil =>
      intro vcs' us' gm' h1 h2 h3 _ _
      cases vcs' <;> cases us' <;> cases gm' <;> simp at h1 h2 h3 ⊢
    | cons vi vs' ih =>
      intro vcs' us' gm' h1 h2 h3 hsub1 hsub2
      cases vcs' with
      | nil => simp at h1
      | cons vc vcs' =>
        cases us' with
        | nil => simp at h2
        | cons u us' =>
          cases gm' with
          | nil => simp at h3
          | cons row gm' =>
            simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
            rw [ih vcs' us' gm' h1 h2 h3
                (fun p hp => hsub1 p (List.mem_cons_of_mem _ hp))
                (fun p hp => hsub2 p (List.mem_cons_of_mem _ hp))]
            congr 1
            have hm1 : (vi, vc) ∈ vs.zip vcs := hsub1 (vi, vc) List.mem_cons_self
            have hm2 : (u, row) ∈ us.zip gMat := hsub2 (u, row) List.mem_cons_self
            rw [n6L4_avgS4Conj_compress grp hgrp hchi
                (fun a b c d e => n6L4EvalList a b c d e vi)
                (fun a b c d e => n6L4EvalList a b c d e vc)
                (fun a b c d e => n6L4EvalList a b c d e u)
                (hu_eq (u, row) hm2) (hcomp_s (vi, vc) hm1) a b c d e]
            apply congrArg (fun F => n6L4AvgS4Conj F a b c d e); funext a' b' c' d' e'
            rw [hcu_s (u, row) hm2 a' b' c' d' e', n6L4List_mul_sum, List.map_map]
            congr 1; apply List.map_congr_left
            intro q _; rcases q with ⟨vj, g⟩; simp only [Function.comp_apply]; ring
  exact hrec vs vcs us gMat hlen1 hlen2 hlen3 (fun _ h => h) (fun _ h => h)

private lemma n6L4EvalList_S2 (a b c d e : ℂ) :
    n6L4EvalList a b c d e n6L4PolyS2 =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) ^ 2 : ℝ) := by
  unfold n6L4PolyS2 n6L4EvalList n6L4Eval5 n6L4EvalTag
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_ofNat]
  push_cast
  simp only [n6L4_ofReal_norm_sq]
  norm_num; ring

private lemma n6L4EvalList_P6 (a b c d e : ℂ) :
    n6L4EvalList a b c d e n6L4PolyP6 = n6L4P6 a b c d e := by
  unfold n6L4PolyP6 n6L4P6 n6L4EvalList n6L4Eval5 n6L4EvalTag
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_ofNat, Int.cast_neg]
  norm_num; ring

private lemma n6L4EvalList_P6b (a b c d e : ℂ) :
    n6L4EvalList a b c d e n6L4PolyP6b = starRingEnd ℂ (n6L4P6 a b c d e) := by
  have h : n6L4PolyP6b = n6L4PolyP6.map n6L4ConjTag := rfl
  rw [h, n6L4EvalList_conj a b c d e n6L4PolyP6 (by decide), n6L4EvalList_P6]

private lemma n6L4S2P6_term (a b c d e : ℂ) :
    n6L4AvgS4Conj (fun a b c d e =>
      n6L4EvalList a b c d e n6L4PolyS2c * n6L4EvalList a b c d e n6L4PolyP6 *
        n6L4EvalList a b c d e n6L4PolyP6b) a b c d e =
    (((‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) ^ 2 * ‖n6L4P6 a b c d e‖ ^ 2 : ℝ) : ℂ) := by
  have hp6_eq := n6L4_checkEquiv_sound .leaf rfl n6L4GroupTriv [n6L4PolyP6]
    (by decide) n6L4P6_equiv n6L4PolyP6 List.mem_cons_self
  have hp6b_eq := n6L4_checkEquiv_sound .leaf rfl n6L4GroupTriv [n6L4PolyP6b]
    (by decide) n6L4P6b_equiv n6L4PolyP6b List.mem_cons_self
  have hs2_comp := n6L4_checkCompress_sound .leaf rfl n6L4GroupTriv
    [n6L4PolyS2] [n6L4PolyS2c] (by simp [n6L4Valid_S2]) (by simp [n6L4Valid_S2c7]) n6L4S2_comp
    (n6L4PolyS2, n6L4PolyS2c) List.mem_cons_self
  have hprod_eq : ∀ p ∈ n6L4GroupTriv, ∀ a' b' c' d' e' : ℂ,
      let g : Fin 4 → ℂ := ![b', c', d', e']
      n6L4EvalList a' (g (p.1 0)) (g (p.1 1)) (g (p.1 2)) (g (p.1 3)) n6L4PolyP6 *
        n6L4EvalList a' (g (p.1 0)) (g (p.1 1)) (g (p.1 2)) (g (p.1 3)) n6L4PolyP6b =
      (p.2 : ℂ) * (n6L4EvalList a' b' c' d' e' n6L4PolyP6 * n6L4EvalList a' b' c' d' e' n6L4PolyP6b) := by
    intro p hp a' b' c' d' e'
    have h1 : p.2 = 1 := by
      have : n6L4GroupTriv.all (fun q => q.2 == 1) = true := rfl
      exact beq_iff_eq.mp ((List.all_eq_true.mp this) p hp)
    dsimp only
    rw [hp6_eq p hp a' b' c' d' e', hp6b_eq p hp a' b' c' d' e', h1]
    simp
  have hassoc : (fun a b c d e =>
      n6L4EvalList a b c d e n6L4PolyS2c * n6L4EvalList a b c d e n6L4PolyP6 *
        n6L4EvalList a b c d e n6L4PolyP6b) =
      (fun a b c d e =>
      n6L4EvalList a b c d e n6L4PolyS2c *
        (n6L4EvalList a b c d e n6L4PolyP6 * n6L4EvalList a b c d e n6L4PolyP6b)) := by
    funext a' b' c' d' e'; ring
  rw [hassoc, n6L4_avgS4Conj_compress n6L4GroupTriv (by decide) n6L4Chi_triv
      (fun a b c d e => n6L4EvalList a b c d e n6L4PolyS2)
      (fun a b c d e => n6L4EvalList a b c d e n6L4PolyS2c)
      (fun a b c d e => n6L4EvalList a b c d e n6L4PolyP6 * n6L4EvalList a b c d e n6L4PolyP6b)
      hprod_eq hs2_comp a b c d e]
  have hfn : (fun a' b' c' d' e' : ℂ =>
      n6L4EvalList a' b' c' d' e' n6L4PolyS2 *
        (n6L4EvalList a' b' c' d' e' n6L4PolyP6 * n6L4EvalList a' b' c' d' e' n6L4PolyP6b)) =
      (fun a' b' c' d' e' : ℂ =>
        (((‖a'‖ ^ 2 + ‖b'‖ ^ 2 + ‖c'‖ ^ 2 + ‖d'‖ ^ 2 + ‖e'‖ ^ 2) ^ 2 * ‖n6L4P6 a' b' c' d' e'‖ ^ 2 : ℝ) : ℂ)) := by
    funext a' b' c' d' e'
    rw [n6L4EvalList_S2, n6L4EvalList_P6, n6L4EvalList_P6b, ← n6L4_ofReal_norm_sq]
    push_cast; ring
  rw [hfn, n6L4AvgS4Conj_of_real]
  apply n6L4AvgS4_of_inv
  intro σ
  have hS : ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 0)‖ ^ 2 + ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 1)‖ ^ 2 +
      ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 2)‖ ^ 2 + ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 3)‖ ^ 2 =
      ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2 := by
    have hsum := Equiv.sum_comp σ (fun i : Fin 4 => ‖(![b, c, d, e] : Fin 4 → ℂ) i‖ ^ 2)
    simpa [Fin.sum_univ_four] using hsum
  have hP : n6L4P6 a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
      ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) = n6L4P6 a b c d e := by
    have hp1 := Equiv.sum_comp σ (fun i : Fin 4 => (![b, c, d, e] : Fin 4 → ℂ) i)
    have hp2 := Equiv.sum_comp σ (fun i : Fin 4 => (![b, c, d, e] : Fin 4 → ℂ) i ^ 2)
    have hp3 := Equiv.sum_comp σ (fun i : Fin 4 => (![b, c, d, e] : Fin 4 → ℂ) i ^ 3)
    have hp4 := Equiv.prod_comp σ (fun i : Fin 4 => (![b, c, d, e] : Fin 4 → ℂ) i)
    simp [Fin.sum_univ_four, Fin.prod_univ_four] at hp1 hp2 hp3 hp4
    have hpoly : ∀ x0 x1 x2 x3 : ℂ, n6L4P6 a x0 x1 x2 x3 =
        30 * a ^ 4 - 10 * a ^ 3 * (x0 + x1 + x2 + x3) +
        (5 / 2 : ℂ) * a ^ 2 * ((x0 + x1 + x2 + x3) ^ 2 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) -
        (1 / 2 : ℂ) * a * ((x0 + x1 + x2 + x3) ^ 3 - 3 * (x0 + x1 + x2 + x3) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) +
          2 * (x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3)) + 2 * (x0 * x1 * x2 * x3) := by
      intro x0 x1 x2 x3; unfold n6L4P6; ring
    rw [hpoly, hpoly, hp1, hp2, hp3, hp4]
  dsimp only
  rw [hP]
  have hS' : ‖a‖ ^ 2 + ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 0)‖ ^ 2 +
      ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 1)‖ ^ 2 + ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 2)‖ ^ 2 +
      ‖(![b, c, d, e] : Fin 4 → ℂ) (σ 3)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2 := by
    linarith
  rw [hS']

private noncomputable def n6L4PremVal (a b c d e : ℂ) : ℂ :=
  (n6L4PremOrbs.map fun (k, coeff) => (coeff : ℂ) * n6L4EvalKeyS4 a b c d e (k - 27 * 16777216)).sum

private lemma n6L4PremVal_mul_pow6_gen (a b c d e : ℂ) (ls : List (ℕ × ℤ))
    (hnp_all : ls.all (fun p => let t0 := p.1 / 16777216; decide (3 ≤ t0 / 8 ∧ 3 ≤ t0 % 8 ∧ t0 < 64)) = true) :
    ((‖a‖ ^ 6 : ℝ) : ℂ) * (ls.map fun (k, coeff) => (coeff : ℂ) * n6L4EvalKeyS4 a b c d e (k - 27 * 16777216)).sum =
      (ls.map fun (k, coeff) => (coeff : ℂ) * n6L4EvalKeyS4 a b c d e k).sum := by
  rw [n6L4List_mul_sum, List.map_map]
  apply congrArg List.sum; apply List.map_congr_left
  intro p hp
  rcases p with ⟨k, coeff⟩
  have hnp := (List.all_eq_true.mp hnp_all) (k, coeff) hp
  simp only [decide_eq_true_eq] at hnp
  simp only [Function.comp_apply]
  have hkey : ((‖a‖ ^ 6 : ℝ) : ℂ) * n6L4EvalKeyS4 a b c d e (k - 27 * 16777216) =
      n6L4EvalKeyS4 a b c d e k := by
    have ha6 : ((‖a‖ ^ 6 : ℝ) : ℂ) = n6L4EvalTag a 27 := by
      unfold n6L4EvalTag
      have h1 : ((‖a‖ ^ 6 : ℝ) : ℂ) = (((‖a‖ : ℂ) ^ 2) ^ 3) := by push_cast; ring
      rw [h1, n6L4_ofReal_norm_sq]; norm_num; ring
    have hmul : ∀ a' b' c' d' e' : ℂ,
        ((‖a'‖ ^ 6 : ℝ) : ℂ) * n6L4EvalKeyRaw a' b' c' d' e' (k - 27 * 16777216) =
          n6L4EvalKeyRaw a' b' c' d' e' k := by
      intro a' b' c' d' e'
      unfold n6L4EvalKeyRaw n6L4Eval5
      have hk1 : (k - 27 * 16777216) / 16777216 + 27 = k / 16777216 := by omega
      have hk2 : ((k - 27 * 16777216) / 262144) % 64 = (k / 262144) % 64 := by omega
      have hk3 : ((k - 27 * 16777216) / 4096) % 64 = (k / 4096) % 64 := by omega
      have hk4 : ((k - 27 * 16777216) / 64) % 64 = (k / 64) % 64 := by omega
      have hk5 : (k - 27 * 16777216) % 64 = k % 64 := by omega
      have hmod : ((k - 27 * 16777216) / 16777216) % 8 + 27 % 8 < 8 := by omega
      have ha6' : ((‖a'‖ ^ 6 : ℝ) : ℂ) = n6L4EvalTag a' 27 := by
        unfold n6L4EvalTag
        have h1 : ((‖a'‖ ^ 6 : ℝ) : ℂ) = (((‖a'‖ : ℂ) ^ 2) ^ 3) := by push_cast; ring
        rw [h1, n6L4_ofReal_norm_sq]; norm_num; ring
      rw [hk2, hk3, hk4, hk5, ha6', ← hk1, n6L4EvalTag_add a' _ 27 hmod]; ring
    unfold n6L4EvalKeyS4 n6L4AvgS4Conj n6L4AvgS4
    have hconj_a6 : starRingEnd ℂ ((‖a‖ ^ 6 : ℝ) : ℂ) = ((‖a‖ ^ 6 : ℝ) : ℂ) := Complex.conj_ofReal _
    have hS1 : ((‖a‖ ^ 6 : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin 4),
        n6L4EvalKeyRaw a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
          ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) (k - 27 * 16777216) =
        ∑ σ : Equiv.Perm (Fin 4),
        n6L4EvalKeyRaw a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
          ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; exact hmul a _ _ _ _
    have hS2 := congrArg (starRingEnd ℂ) hS1
    rw [map_mul, hconj_a6] at hS2
    simp only [map_mul, map_div₀, map_one, map_ofNat]
    linear_combination (1 / 48 : ℂ) * hS1 + (1 / 48 : ℂ) * hS2
  rw [← hkey]; ring

private lemma n6L4PremVal_mul_pow6 (a b c d e : ℂ) :
    ((‖a‖ ^ 6 : ℝ) : ℂ) * n6L4PremVal a b c d e =
      (n6L4PremOrbs.map fun (k, coeff) => (coeff : ℂ) * n6L4EvalKeyS4 a b c d e k).sum :=
  n6L4PremVal_mul_pow6_gen a b c d e n6L4PremOrbs n6L4Prem_nonPole

private lemma n6L4SingleBlock_eq (a b c d e : ℂ) (ha : a ≠ 0) :
    (n6L4Dtot : ℂ) * (2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) ^ 2 * ‖n6L4P6 a b c d e‖ ^ 2 : ℝ) -
      (‖a‖ ^ 6 : ℝ) * (G6SosBlock a b c d e : ℂ)) =
    ((‖a‖ ^ 6 : ℝ) : ℂ) * n6L4PremVal a b c d e := by
  have hz := n6L4EvalTree_eq_zero_of_isZero (n6L4EvalKeyS4 a b c d e) n6L4DiffTree n6L4DiffTree_isZero
  unfold n6L4DiffTree at hz
  rw [n6L4EvalTree_addKeyVals, n6L4EvalTree_addMul3 a b c d e _ _ _ _ _ n6L4Valid_S2c n6L4Valid_P6 n6L4Valid_P6b,
      n6L4EvalTree_addMulRows a b c d e 3 _ _ _ n6L4Valid_Vc_V3p n6L4Valid_U_V3p,
      n6L4EvalTree_addMulRows a b c d e 3 _ _ _ n6L4Valid_Vc_V3 n6L4Valid_U_V3,
      n6L4EvalTree_addMulRows a b c d e 3 _ _ _ n6L4Valid_Vc_V2 n6L4Valid_U_V2,
      n6L4EvalTree_addMulRows a b c d e 1 _ _ _ n6L4Valid_Vc_triv n6L4Valid_U_triv,
      n6L4EvalTree_eq_zero_of_isZero _ n6L4SeedTree n6L4Seed_isZero] at hz
  rw [n6L4Block_avg_rows_eq_gram n6L4GroupTriv (by decide) n6L4Chi_triv
        n6L4Vs_triv n6L4Vcs_triv n6L4Us_triv n6L4G_triv rfl rfl rfl
        n6L4Valid_V_triv n6L4Valid_Vc7_triv n6L4Valid_U7_triv
        n6L4CheckEquiv_triv n6L4CheckComp_triv n6L4CheckU_triv a b c d e,
      n6L4Block_avg_rows_eq_gram n6L4Group_V2 (by decide) n6L4Chi_V2
        n6L4Vs_V2 n6L4Vcs_V2 n6L4Us_V2 n6L4G_V2 rfl rfl rfl
        n6L4Valid_V_V2 n6L4Valid_Vc7_V2 n6L4Valid_U7_V2
        n6L4CheckEquiv_V2 n6L4CheckComp_V2 n6L4CheckU_V2 a b c d e,
      n6L4Block_avg_rows_eq_gram n6L4Group_V3 (by decide) n6L4Chi_V3
        n6L4Vs_V3 n6L4Vcs_V3 n6L4Us_V3 n6L4G_V3 rfl rfl rfl
        n6L4Valid_V_V3 n6L4Valid_Vc7_V3 n6L4Valid_U7_V3
        n6L4CheckEquiv_V3 n6L4CheckComp_V3 n6L4CheckU_V3 a b c d e,
      n6L4Block_avg_rows_eq_gram n6L4Group_V3p (by decide) n6L4Chi_V3p
        n6L4Vs_V3p n6L4Vcs_V3p n6L4Us_V3p n6L4G_V3p rfl rfl rfl
        n6L4Valid_V_V3p n6L4Valid_Vc7_V3p n6L4Valid_U7_V3p
        n6L4CheckEquiv_V3p n6L4CheckComp_V3p n6L4CheckU_V3p a b c d e,
      n6L4S2P6_term a b c d e, ← n6L4PremVal_mul_pow6 a b c d e] at hz
  have hsum_gram :
      ((1 : ℤ) : ℂ) * n6L4AvgS4Conj (fun a b c d e => n6L4EvalGram a b c d e n6L4Vs_triv n6L4G_triv) a b c d e +
      ((3 : ℤ) : ℂ) * n6L4AvgS4Conj (fun a b c d e => n6L4EvalGram a b c d e n6L4Vs_V2 n6L4G_V2) a b c d e +
      ((3 : ℤ) : ℂ) * n6L4AvgS4Conj (fun a b c d e => n6L4EvalGram a b c d e n6L4Vs_V3 n6L4G_V3) a b c d e +
      ((3 : ℤ) : ℂ) * n6L4AvgS4Conj (fun a b c d e => n6L4EvalGram a b c d e n6L4Vs_V3p n6L4G_V3p) a b c d e =
      (n6L4Dtot : ℂ) * n6L4AvgS4 (fun a b c d e => (n6L4BlockRaw a b c d e : ℂ)) a b c d e := by
    rw [← n6L4AvgS4Conj_mul_int 1, ← n6L4AvgS4Conj_mul_int 3, ← n6L4AvgS4Conj_mul_int 3,
        ← n6L4AvgS4Conj_mul_int 3, ← n6L4AvgS4Conj_add, ← n6L4AvgS4Conj_add, ← n6L4AvgS4Conj_add]
    have hfun : (fun a' b' c' d' e' =>
        ((1 : ℤ) : ℂ) * n6L4EvalGram a' b' c' d' e' n6L4Vs_triv n6L4G_triv +
        ((3 : ℤ) : ℂ) * n6L4EvalGram a' b' c' d' e' n6L4Vs_V2 n6L4G_V2 +
        ((3 : ℤ) : ℂ) * n6L4EvalGram a' b' c' d' e' n6L4Vs_V3 n6L4G_V3 +
        ((3 : ℤ) : ℂ) * n6L4EvalGram a' b' c' d' e' n6L4Vs_V3p n6L4G_V3p) =
        (fun a' b' c' d' e' => (n6L4Dtot : ℂ) * (n6L4BlockRaw a' b' c' d' e' : ℂ)) := by
      funext a' b' c' d' e'
      simpa using (n6L4BlockRaw_cast a' b' c' d' e').symm
    rw [hfun, n6L4AvgS4Conj_mul_int, n6L4AvgS4Conj_of_real]
  have hblk_eq : ((‖a‖ ^ 6 : ℝ) : ℂ) * (G6SosBlock a b c d e : ℂ) =
      n6L4AvgS4 (fun a b c d e => (n6L4BlockRaw a b c d e : ℂ)) a b c d e := by
    unfold G6SosBlock G6SosBlockRest G6SosBlockUniq n6L4AvgS4 n6L4BlockRaw
    push_cast
    rw [Finset.sum_add_distrib]
    have ha1 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    field_simp [ha1]
  rw [hblk_eq]
  push_cast at hz ⊢
  linear_combination -hz + hsum_gram

private lemma n6L4S5_target33 (w : Fin 5 → ℂ) :
    (3000 : ℂ) * n6L4EvalKeyS5 w (n6L4CanonS5Conj 27 0 0 0 0) +
    (16000 : ℂ) * n6L4EvalKeyS5 w (n6L4CanonS5Conj 18 9 0 0 0) +
    (6000 : ℂ) * n6L4EvalKeyS5 w (n6L4CanonS5Conj 9 9 9 0 0) =
    ((100 * (∑ j : Fin 5, ‖w j‖ ^ 2) *
      (5 * (∑ j : Fin 5, ‖w j‖ ^ 4) + (∑ j : Fin 5, ‖w j‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  rw [n6L4AvgS5Conj_canonS5Conj w 27 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      n6L4AvgS5Conj_canonS5Conj w 18 9 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      n6L4AvgS5Conj_canonS5Conj w 9 9 9 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hev1 : ∀ u : Fin 5 → ℂ, n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) 27 0 0 0 0 = ((‖u 0‖ ^ 6 : ℝ) : ℂ) := by
    intro u
    have h1 : ((‖u 0‖ ^ 6 : ℝ) : ℂ) = (((‖u 0‖ : ℂ) ^ 2) ^ 3) := by push_cast; ring
    rw [h1, n6L4_ofReal_norm_sq]
    change (u 0 ^ 3 * starRingEnd ℂ (u 0) ^ 3) * (u 1 ^ 0 * starRingEnd ℂ (u 1) ^ 0) *
      (u 2 ^ 0 * starRingEnd ℂ (u 2) ^ 0) * (u 3 ^ 0 * starRingEnd ℂ (u 3) ^ 0) *
      (u 4 ^ 0 * starRingEnd ℂ (u 4) ^ 0) = _
    ring
  have hev2 : ∀ u : Fin 5 → ℂ, n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) 18 9 0 0 0 =
      ((‖u 0‖ ^ 4 * ‖u 1‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have h1 : ((‖u 0‖ ^ 4 * ‖u 1‖ ^ 2 : ℝ) : ℂ) = (((‖u 0‖ : ℂ) ^ 2) ^ 2 * ((‖u 1‖ : ℂ) ^ 2)) := by push_cast; ring
    rw [h1, n6L4_ofReal_norm_sq, n6L4_ofReal_norm_sq]
    change (u 0 ^ 2 * starRingEnd ℂ (u 0) ^ 2) * (u 1 ^ 1 * starRingEnd ℂ (u 1) ^ 1) *
      (u 2 ^ 0 * starRingEnd ℂ (u 2) ^ 0) * (u 3 ^ 0 * starRingEnd ℂ (u 3) ^ 0) *
      (u 4 ^ 0 * starRingEnd ℂ (u 4) ^ 0) = _
    ring
  have hev3 : ∀ u : Fin 5 → ℂ, n6L4Eval5 (u 0) (u 1) (u 2) (u 3) (u 4) 9 9 9 0 0 =
      ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have h1 : ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ) =
        ((‖u 0‖ : ℂ) ^ 2) * ((‖u 1‖ : ℂ) ^ 2) * ((‖u 2‖ : ℂ) ^ 2) := by push_cast; ring
    rw [h1, n6L4_ofReal_norm_sq, n6L4_ofReal_norm_sq, n6L4_ofReal_norm_sq]
    change (u 0 ^ 1 * starRingEnd ℂ (u 0) ^ 1) * (u 1 ^ 1 * starRingEnd ℂ (u 1) ^ 1) *
      (u 2 ^ 1 * starRingEnd ℂ (u 2) ^ 1) * (u 3 ^ 0 * starRingEnd ℂ (u 3) ^ 0) *
      (u 4 ^ 0 * starRingEnd ℂ (u 4) ^ 0) = _
    ring
  simp_rw [hev1, hev2, hev3]
  have hreal : ∀ (f : (Fin 5 → ℂ) → ℝ),
      n6L4AvgS5Conj (fun u => (f u : ℂ)) w = n6L4AvgS5 (fun u => (f u : ℂ)) w := by
    intro f; unfold n6L4AvgS5Conj
    have hc : starRingEnd ℂ (n6L4AvgS5 (fun u => (f u : ℂ)) w) = n6L4AvgS5 (fun u => (f u : ℂ)) w := by
      unfold n6L4AvgS5; rw [map_mul, map_div₀, map_one, map_ofNat, map_sum]
      simp [Complex.conj_ofReal]
    rw [hc]; ring
  rw [hreal, hreal, hreal]
  -- Fast 0.05s algebraic evaluation of the 3 elementary S_5 averages via `n6L4AvgS5_perm`!
  have havg_sum : ∀ (s : Finset (Fin 5)) (F : Fin 5 → (Fin 5 → ℂ) → ℂ),
      n6L4AvgS5 (fun u => ∑ a ∈ s, F a u) w = ∑ a ∈ s, n6L4AvgS5 (F a) w := by
    intro s F
    unfold n6L4AvgS5
    rw [Finset.sum_comm, Finset.mul_sum]
  have hperm_eq : ∀ (F G : (Fin 5 → ℂ) → ℂ) (τ : Equiv.Perm (Fin 5)),
      (∀ u, F (u ∘ τ) = G u) → n6L4AvgS5 G w = n6L4AvgS5 F w := by
    intro F G τ hFG
    have : G = fun u => F (u ∘ τ) := by funext u; exact (hFG u).symm
    rw [this]; exact n6L4AvgS5_perm F τ w
  have havg1 : n6L4AvgS5 (fun u => ((‖u 0‖ ^ 6 : ℝ) : ℂ)) w =
      ((1 / 5 : ℂ) * ∑ i : Fin 5, ((‖w i‖ ^ 6 : ℝ) : ℂ)) := by
    have hinv : n6L4AvgS5 (fun u => ∑ i : Fin 5, ((‖u i‖ ^ 6 : ℝ) : ℂ)) w =
        ∑ i : Fin 5, ((‖w i‖ ^ 6 : ℝ) : ℂ) :=
      n6L4AvgS5_of_inv _ w (fun σ => Equiv.sum_comp σ (fun i : Fin 5 => ((‖w i‖ ^ 6 : ℝ) : ℂ)))
    rw [havg_sum Finset.univ (fun i u => ((‖u i‖ ^ 6 : ℝ) : ℂ))] at hinv
    have hterm : ∀ i : Fin 5, n6L4AvgS5 (fun u => ((‖u i‖ ^ 6 : ℝ) : ℂ)) w =
        n6L4AvgS5 (fun u => ((‖u 0‖ ^ 6 : ℝ) : ℂ)) w := fun i =>
      hperm_eq _ _ (Equiv.swap (0 : Fin 5) i) (fun u => by simp)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hinv
    linear_combination (1 / 5 : ℂ) * hinv
  have havg2 : n6L4AvgS5 (fun u => ((‖u 0‖ ^ 4 * ‖u 1‖ ^ 2 : ℝ) : ℂ)) w =
      ((1 / 20 : ℂ) * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, ((‖w i‖ ^ 4 * ‖w j‖ ^ 2 : ℝ) : ℂ)) := by
    have hinv : n6L4AvgS5 (fun u => ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
        ((‖u i‖ ^ 4 * ‖u j‖ ^ 2 : ℝ) : ℂ)) w =
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, ((‖w i‖ ^ 4 * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
      apply n6L4AvgS5_of_inv; intro σ
      have h1 : ∀ u : Fin 5 → ℂ, (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, ((‖u i‖ ^ 4 * ‖u j‖ ^ 2 : ℝ) : ℂ)) =
          ∑ p : Fin 5 × Fin 5, if p.1 = p.2 then 0 else ((‖u p.1‖ ^ 4 * ‖u p.2‖ ^ 2 : ℝ) : ℂ) := by
        intro u; rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add]
        exact Finset.sum_congr rfl (fun j hj => by rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hj).1.symm)])
      rw [h1 (w ∘ σ), h1 w]
      have hcomp := Equiv.sum_comp (Equiv.prodCongr σ σ)
        (fun p : Fin 5 × Fin 5 => if p.1 = p.2 then (0 : ℂ) else ((‖w p.1‖ ^ 4 * ‖w p.2‖ ^ 2 : ℝ) : ℂ))
      simpa [Equiv.prodCongr_apply, σ.injective.eq_iff] using hcomp
    rw [havg_sum Finset.univ (fun i u => ∑ j ∈ Finset.univ.erase i,
        ((‖u i‖ ^ 4 * ‖u j‖ ^ 2 : ℝ) : ℂ))] at hinv
    have hterm : ∀ i : Fin 5, ∀ j ∈ Finset.univ.erase i,
        n6L4AvgS5 (fun u => ((‖u i‖ ^ 4 * ‖u j‖ ^ 2 : ℝ) : ℂ)) w =
        n6L4AvgS5 (fun u => ((‖u 0‖ ^ 4 * ‖u 1‖ ^ 2 : ℝ) : ℂ)) w := by
      intro i j hj
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 i
      let τ : Equiv.Perm (Fin 5) := τ1 * Equiv.swap 1 (τ1.symm j)
      have hτ0 : τ 0 = i := by
        have hne : Equiv.swap (0 : Fin 5) i j ≠ 0 := by
          intro h0; exact hij (by simpa using congrArg (Equiv.swap (0 : Fin 5) i) h0)
        have h01 : (0 : Fin 5) ≠ 1 := by decide
        have hsw : Equiv.swap (1 : Fin 5) (Equiv.swap (0 : Fin 5) i j) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne h01 hne.symm
        simp [τ, τ1, hsw]
      have hτ1 : τ 1 = j := by simp [τ, τ1]
      exact hperm_eq _ _ τ (fun u => by simp [Function.comp_apply, hτ0, hτ1])
    have hsum_eq : ∑ i : Fin 5, n6L4AvgS5 (fun u => ∑ j ∈ Finset.univ.erase i,
        ((‖u i‖ ^ 4 * ‖u j‖ ^ 2 : ℝ) : ℂ)) w =
        20 * n6L4AvgS5 (fun u => ((‖u 0‖ ^ 4 * ‖u 1‖ ^ 2 : ℝ) : ℂ)) w := by
      have hin : ∀ i : Fin 5, n6L4AvgS5 (fun u => ∑ j ∈ Finset.univ.erase i,
          ((‖u i‖ ^ 4 * ‖u j‖ ^ 2 : ℝ) : ℂ)) w =
          4 * n6L4AvgS5 (fun u => ((‖u 0‖ ^ 4 * ‖u 1‖ ^ 2 : ℝ) : ℂ)) w := by
        intro i; rw [havg_sum, Finset.sum_congr rfl (hterm i), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [Finset.sum_congr rfl (fun i _ => hin i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_eq] at hinv
    linear_combination (1 / 20 : ℂ) * hinv
  have havg3 : n6L4AvgS5 (fun u => ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ)) w =
      ((1 / 60 : ℂ) * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, ((‖w i‖ ^ 2 * ‖w j‖ ^ 2 * ‖w k‖ ^ 2 : ℝ) : ℂ)) := by
    have hinv : n6L4AvgS5 (fun u => ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ)) w =
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, ((‖w i‖ ^ 2 * ‖w j‖ ^ 2 * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      apply n6L4AvgS5_of_inv; intro σ
      have h1 : ∀ u : Fin 5 → ℂ, (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ (Finset.univ.erase i).erase j, ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ)) =
          ∑ p : Fin 5 × Fin 5 × Fin 5,
            if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
              ((‖u p.1‖ ^ 2 * ‖u p.2.1‖ ^ 2 * ‖u p.2.2‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro u; rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hzi : ∑ k : Fin 5, (if i ≠ i ∧ i ≠ k ∧ i ≠ k then ((‖u i‖ ^ 2 * ‖u i‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ) else 0) = 0 := by
          simp
        rw [hzi, zero_add]
        apply Finset.sum_congr rfl; intro j hj
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right_iff.mpr (by tauto), zero_add,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            ite_eq_right_iff.mpr (by tauto), zero_add]
        apply Finset.sum_congr rfl; intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hij, hki.symm, hkj.symm]
      rw [h1 (w ∘ σ), h1 w]
      have hcomp := Equiv.sum_comp (Equiv.prodCongr σ (Equiv.prodCongr σ σ))
        (fun p : Fin 5 × Fin 5 × Fin 5 =>
          if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
            ((‖w p.1‖ ^ 2 * ‖w p.2.1‖ ^ 2 * ‖w p.2.2‖ ^ 2 : ℝ) : ℂ) else 0)
      simpa [Equiv.prodCongr_apply, σ.injective.eq_iff] using hcomp
    rw [havg_sum Finset.univ (fun i u => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ))] at hinv
    have hterm : ∀ i : Fin 5, ∀ j ∈ Finset.univ.erase i, ∀ k ∈ (Finset.univ.erase i).erase j,
        n6L4AvgS5 (fun u => ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ)) w =
        n6L4AvgS5 (fun u => ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ)) w := by
      intro i j hj k hk
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 i
      let τ2 : Equiv.Perm (Fin 5) := τ1 * Equiv.swap 1 (τ1.symm j)
      let τ : Equiv.Perm (Fin 5) := τ2 * Equiv.swap 2 (τ2.symm k)
      have hτ2_0 : τ2 0 = i := by
        have hne : Equiv.swap (0 : Fin 5) i j ≠ 0 := by
          intro h0; exact hij (by simpa using congrArg (Equiv.swap (0 : Fin 5) i) h0)
        have hsw : Equiv.swap (1 : Fin 5) (Equiv.swap (0 : Fin 5) i j) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hne.symm
        simp [τ2, τ1, hsw]
      have hτ2_1 : τ2 1 = j := by simp [τ2, τ1]
      have hne0 : τ2.symm k ≠ 0 := by intro h0; exact hki (by simpa [hτ2_0] using congrArg τ2 h0)
      have hne1 : τ2.symm k ≠ 1 := by intro h1; exact hkj (by simpa [hτ2_1] using congrArg τ2 h1)
      have hτ0 : τ 0 = i := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) hne0.symm, hτ2_0]
      have hτ1 : τ 1 = j := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) hne1.symm, hτ2_1]
      have hτ2 : τ 2 = k := by simp [τ]
      exact hperm_eq _ _ τ (fun u => by simp [Function.comp_apply, hτ0, hτ1, hτ2])
    have hsum_eq : ∑ i : Fin 5, n6L4AvgS5 (fun u => ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ)) w =
        60 * n6L4AvgS5 (fun u => ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ)) w := by
      have hin : ∀ i : Fin 5, n6L4AvgS5 (fun u => ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ (Finset.univ.erase i).erase j, ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ)) w =
          12 * n6L4AvgS5 (fun u => ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ)) w := by
        intro i; rw [havg_sum]
        have hin2 : ∀ j ∈ Finset.univ.erase i, n6L4AvgS5 (fun u => ∑ k ∈ (Finset.univ.erase i).erase j,
            ((‖u i‖ ^ 2 * ‖u j‖ ^ 2 * ‖u k‖ ^ 2 : ℝ) : ℂ)) w =
            3 * n6L4AvgS5 (fun u => ((‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 * ‖u 2‖ ^ 2 : ℝ) : ℂ)) w := by
          intro j hj
          rw [havg_sum, Finset.sum_congr rfl (hterm i j hj), Finset.sum_const,
              Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        rw [Finset.sum_congr rfl hin2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [Finset.sum_congr rfl (fun i _ => hin i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_eq] at hinv
    linear_combination (1 / 60 : ℂ) * hinv
  rw [havg1, havg2, havg3]
  simp [Fin.sum_univ_five]
  ring

set_option maxRecDepth 4000 in
private lemma n6L4Cyc5_premVal (w : Fin 5 → ℂ) :
    n6L4PremVal (w 0) (w 1) (w 2) (w 3) (w 4) +
    n6L4PremVal (w 1) (w 2) (w 3) (w 4) (w 0) +
    n6L4PremVal (w 2) (w 3) (w 4) (w 0) (w 1) +
    n6L4PremVal (w 3) (w 4) (w 0) (w 1) (w 2) +
    n6L4PremVal (w 4) (w 0) (w 1) (w 2) (w 3) =
    (n6L4Dtot : ℂ) * ((100 * (∑ j : Fin 5, ‖w j‖ ^ 2) *
      (5 * (∑ j : Fin 5, ‖w j‖ ^ 4) + (∑ j : Fin 5, ‖w j‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  have hz := n6L4EvalTree_eq_zero_of_isZero (n6L4EvalKeyS5 w) n6L4CycTree n6L4CycTree_isZero
  unfold n6L4CycTree at hz
  rw [n6L4EvalTree_add, n6L4EvalTree_add, n6L4EvalTree_add] at hz
  have hfold : n6L4EvalTree (n6L4EvalKeyS5 w)
      (n6L4PremOrbs.foldl (fun acc (k, c) =>
        let ks := k - 27 * 16777216
        let k5 := n6L4CanonS5Conj (ks / 16777216) ((ks / 262144) % 64) ((ks / 4096) % 64)
                    ((ks / 64) % 64) (ks % 64)
        n6L4TreeAdd k5 (5 * c) acc) n6L4SeedS5) =
      n6L4PremVal (w 0) (w 1) (w 2) (w 3) (w 4) +
      n6L4PremVal (w 1) (w 2) (w 3) (w 4) (w 0) +
      n6L4PremVal (w 2) (w 3) (w 4) (w 0) (w 1) +
      n6L4PremVal (w 3) (w 4) (w 0) (w 1) (w 2) +
      n6L4PremVal (w 4) (w 0) (w 1) (w 2) (w 3) := by
    have hfold_gen : ∀ (ls : List (ℕ × ℤ)),
        n6L4EvalTree (n6L4EvalKeyS5 w)
          (ls.foldl (fun acc (k, c) =>
            let ks := k - 27 * 16777216
            let k5 := n6L4CanonS5Conj (ks / 16777216) ((ks / 262144) % 64) ((ks / 4096) % 64)
                        ((ks / 64) % 64) (ks % 64)
            n6L4TreeAdd k5 (5 * c) acc) n6L4SeedS5) =
        (ls.map fun (k, c) =>
          let ks := k - 27 * 16777216
          ((5 * c : ℤ) : ℂ) * n6L4EvalKeyS5 w (n6L4CanonS5Conj (ks / 16777216) ((ks / 262144) % 64)
            ((ks / 4096) % 64) ((ks / 64) % 64) (ks % 64))).sum := by
      intro ls
      rw [n6L4EvalTree_foldl_add (n6L4EvalKeyS5 w) _ (fun (k, c) =>
        let ks := k - 27 * 16777216
        ((5 * c : ℤ) : ℂ) * n6L4EvalKeyS5 w (n6L4CanonS5Conj (ks / 16777216) ((ks / 262144) % 64)
          ((ks / 4096) % 64) ((ks / 64) % 64) (ks % 64))) ls
        (fun t' p _ => by rcases p with ⟨k, c⟩; exact n6L4EvalTree_add _ _ _ t'),
        n6L4EvalTree_eq_zero_of_isZero _ n6L4SeedS5 n6L4SeedS5_isZero, zero_add]
    rw [hfold_gen n6L4PremOrbs]
    unfold n6L4PremVal
    have hsum5 : ∀ (ls : List (ℕ × ℤ)),
        (ls.all fun p => decide (p.1 / 16777216 < 64)) = true →
        (ls.map fun (k, c) =>
          let ks := k - 27 * 16777216
          ((5 * c : ℤ) : ℂ) * n6L4EvalKeyS5 w (n6L4CanonS5Conj (ks / 16777216) ((ks / 262144) % 64)
            ((ks / 4096) % 64) ((ks / 64) % 64) (ks % 64))).sum =
        (ls.map fun (k, c) => (c : ℂ) * n6L4EvalKeyS4 (w 0) (w 1) (w 2) (w 3) (w 4) (k - 27 * 16777216)).sum +
        (ls.map fun (k, c) => (c : ℂ) * n6L4EvalKeyS4 (w 1) (w 2) (w 3) (w 4) (w 0) (k - 27 * 16777216)).sum +
        (ls.map fun (k, c) => (c : ℂ) * n6L4EvalKeyS4 (w 2) (w 3) (w 4) (w 0) (w 1) (k - 27 * 16777216)).sum +
        (ls.map fun (k, c) => (c : ℂ) * n6L4EvalKeyS4 (w 3) (w 4) (w 0) (w 1) (w 2) (k - 27 * 16777216)).sum +
        (ls.map fun (k, c) => (c : ℂ) * n6L4EvalKeyS4 (w 4) (w 0) (w 1) (w 2) (w 3) (k - 27 * 16777216)).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hls
        rcases x with ⟨k, c⟩
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hls
        simp only [List.map_cons, List.sum_cons]
        rw [ih hls.2]
        have hc5 := n6L4Cyc5_evalKeyS4 w (k - 27 * 16777216) (by omega)
        push_cast; linear_combination (c : ℂ) * hc5.symm
    exact hsum5 n6L4PremOrbs (by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro p hp
      have hnp := (List.all_eq_true.mp n6L4Prem_nonPole) p hp
      simp only [decide_eq_true_eq] at hnp; exact hnp.2.2)
  rw [hfold] at hz
  have ht := n6L4S5_target33 w
  have hlin : ∀ (D A B C P T : ℂ),
      P + (-(3000 * D)) * A + (-(16000 * D)) * B + (-(6000 * D)) * C = 0 →
      3000 * A + 16000 * B + 6000 * C = T → P = D * T := by
    intro D A B C P T h1 h2; linear_combination h1 + D * h2
  push_cast at hz
  exact hlin (n6L4Dtot : ℂ) _ _ _ _ _ hz ht

/-- **Exact `S_5`-Symmetric Rational SOS Identity for `n = 6, L^4` (`S * G_6`)**:
    For EVERY `w : Fin 5 → ℂ` with `∀ j, w j ≠ 0`:
      `2 * S^2 * ∑_{cyc} ‖A6 w_j w_{≠j}‖^2 - 100 * S * (5 * Q + S^2)`
        `= ∑_{cyc} G6SosBlock w_j w_{≠j}`,
    where `S = ∑ ‖w_j‖^2` and `Q = ∑ ‖w_j‖^4`. -/
theorem G6_exact_sos (w : Fin 5 → ℂ) (hw : ∀ j : Fin 5, w j ≠ 0) :
    let S := ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2
    let Q := ‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 + ‖w 3‖ ^ 4 + ‖w 4‖ ^ 4
    2 * S ^ 2 * (‖A6 (w 0) (w 1) (w 2) (w 3) (w 4)‖ ^ 2 +
                 ‖A6 (w 1) (w 2) (w 3) (w 4) (w 0)‖ ^ 2 +
                 ‖A6 (w 2) (w 3) (w 4) (w 0) (w 1)‖ ^ 2 +
                 ‖A6 (w 3) (w 4) (w 0) (w 1) (w 2)‖ ^ 2 +
                 ‖A6 (w 4) (w 0) (w 1) (w 2) (w 3)‖ ^ 2) -
      100 * S * (5 * Q + S ^ 2) =
    G6SosBlock (w 0) (w 1) (w 2) (w 3) (w 4) +
    G6SosBlock (w 1) (w 2) (w 3) (w 4) (w 0) +
    G6SosBlock (w 2) (w 3) (w 4) (w 0) (w 1) +
    G6SosBlock (w 3) (w 4) (w 0) (w 1) (w 2) +
    G6SosBlock (w 4) (w 0) (w 1) (w 2) (w 3) := by
  dsimp only
  have hdiv : ∀ a b c d e : ℂ, a ≠ 0 →
      (n6L4Dtot : ℂ) * (2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) ^ 2 * ‖A6 a b c d e‖ ^ 2 : ℝ) -
        (G6SosBlock a b c d e : ℂ)) = n6L4PremVal a b c d e := by
    intro a b c d e ha
    have ha6 : (‖a‖ ^ 6 : ℝ) ≠ 0 := ne_of_gt (pow_pos (norm_pos_iff.mpr ha) 6)
    have ha6C : ((‖a‖ ^ 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha6
    have hP6 : ‖n6L4P6 a b c d e‖ ^ 2 = ‖a‖ ^ 6 * ‖A6 a b c d e‖ ^ 2 := by
      rw [← n6L4_pow3_mul_A6 a b c d e ha, norm_mul, norm_pow]; ring
    have hs := n6L4SingleBlock_eq a b c d e ha
    rw [hP6] at hs
    apply mul_left_cancel₀ ha6C
    push_cast at hs ⊢
    linear_combination hs
  have h0 := hdiv (w 0) (w 1) (w 2) (w 3) (w 4) (hw 0)
  have h1 := hdiv (w 1) (w 2) (w 3) (w 4) (w 0) (hw 1)
  have h2 := hdiv (w 2) (w 3) (w 4) (w 0) (w 1) (hw 2)
  have h3 := hdiv (w 3) (w 4) (w 0) (w 1) (w 2) (hw 3)
  have h4 := hdiv (w 4) (w 0) (w 1) (w 2) (w 3) (hw 4)
  have hcyc := n6L4Cyc5_premVal w
  have hS1 : ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 + ‖w 0‖ ^ 2 =
      ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 := by ring
  have hS2 : ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 =
      ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 := by ring
  have hS3 : ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 =
      ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 := by ring
  have hS4 : ‖w 4‖ ^ 2 + ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 =
      ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2 := by ring
  rw [hS1] at h1; rw [hS2] at h2; rw [hS3] at h3; rw [hS4] at h4
  have hDne : (n6L4Dtot : ℂ) ≠ 0 := by unfold n6L4Dtot; norm_num
  have hcomb : ∀ (D S Q a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 p0 p1 p2 p3 p4 : ℂ),
      D ≠ 0 →
      D * (2 * (S ^ 2 * a0) - b0) = p0 →
      D * (2 * (S ^ 2 * a1) - b1) = p1 →
      D * (2 * (S ^ 2 * a2) - b2) = p2 →
      D * (2 * (S ^ 2 * a3) - b3) = p3 →
      D * (2 * (S ^ 2 * a4) - b4) = p4 →
      p0 + p1 + p2 + p3 + p4 = D * (100 * S * (5 * Q + S ^ 2)) →
      2 * S ^ 2 * (a0 + a1 + a2 + a3 + a4) - 100 * S * (5 * Q + S ^ 2) = b0 + b1 + b2 + b3 + b4 := by
    intro D S Q a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 p0 p1 p2 p3 p4 hD e0 e1 e2 e3 e4 ec
    apply mul_left_cancel₀ hD
    linear_combination e0 + e1 + e2 + e3 + e4 + ec
  have hsumC : ((2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2) ^ 2 *
      (‖A6 (w 0) (w 1) (w 2) (w 3) (w 4)‖ ^ 2 +
       ‖A6 (w 1) (w 2) (w 3) (w 4) (w 0)‖ ^ 2 +
       ‖A6 (w 2) (w 3) (w 4) (w 0) (w 1)‖ ^ 2 +
       ‖A6 (w 3) (w 4) (w 0) (w 1) (w 2)‖ ^ 2 +
       ‖A6 (w 4) (w 0) (w 1) (w 2) (w 3)‖ ^ 2) -
      100 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2) *
        (5 * (‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 + ‖w 3‖ ^ 4 + ‖w 4‖ ^ 4) +
         (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2) ^ 2) : ℝ) : ℂ) =
      ((G6SosBlock (w 0) (w 1) (w 2) (w 3) (w 4) +
        G6SosBlock (w 1) (w 2) (w 3) (w 4) (w 0) +
        G6SosBlock (w 2) (w 3) (w 4) (w 0) (w 1) +
        G6SosBlock (w 3) (w 4) (w 0) (w 1) (w 2) +
        G6SosBlock (w 4) (w 0) (w 1) (w 2) (w 3) : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_five] at hcyc
    push_cast at h0 h1 h2 h3 h4 hcyc ⊢
    exact hcomb (n6L4Dtot : ℂ)
      ((‖w 0‖ : ℂ) ^ 2 + (‖w 1‖ : ℂ) ^ 2 + (‖w 2‖ : ℂ) ^ 2 + (‖w 3‖ : ℂ) ^ 2 + (‖w 4‖ : ℂ) ^ 2)
      ((‖w 0‖ : ℂ) ^ 4 + (‖w 1‖ : ℂ) ^ 4 + (‖w 2‖ : ℂ) ^ 4 + (‖w 3‖ : ℂ) ^ 4 + (‖w 4‖ : ℂ) ^ 4)
      ((‖A6 (w 0) (w 1) (w 2) (w 3) (w 4)‖ : ℂ) ^ 2)
      ((‖A6 (w 1) (w 2) (w 3) (w 4) (w 0)‖ : ℂ) ^ 2)
      ((‖A6 (w 2) (w 3) (w 4) (w 0) (w 1)‖ : ℂ) ^ 2)
      ((‖A6 (w 3) (w 4) (w 0) (w 1) (w 2)‖ : ℂ) ^ 2)
      ((‖A6 (w 4) (w 0) (w 1) (w 2) (w 3)‖ : ℂ) ^ 2)
      (G6SosBlock (w 0) (w 1) (w 2) (w 3) (w 4) : ℂ)
      (G6SosBlock (w 1) (w 2) (w 3) (w 4) (w 0) : ℂ)
      (G6SosBlock (w 2) (w 3) (w 4) (w 0) (w 1) : ℂ)
      (G6SosBlock (w 3) (w 4) (w 0) (w 1) (w 2) : ℂ)
      (G6SosBlock (w 4) (w 0) (w 1) (w 2) (w 3) : ℂ)
      (n6L4PremVal (w 0) (w 1) (w 2) (w 3) (w 4))
      (n6L4PremVal (w 1) (w 2) (w 3) (w 4) (w 0))
      (n6L4PremVal (w 2) (w 3) (w 4) (w 0) (w 1))
      (n6L4PremVal (w 3) (w 4) (w 0) (w 1) (w 2))
      (n6L4PremVal (w 4) (w 0) (w 1) (w 2) (w 3))
      hDne h0 h1 h2 h3 h4 hcyc
  exact Complex.ofReal_injective hsumC

private lemma n6L4_eq_of_uniq_zero (a b c d e : ℂ) (ha : a ≠ 0)
    (h0 : G6SosBlockUniq a b c d e = 0) : b = c ∧ c = d ∧ d = e := by
  unfold G6SosBlockUniq at h0
  have hfac_pos : (0 : ℝ) < 1 / (24 * ‖a‖ ^ 6) := by
    have : 0 < ‖a‖ ^ 6 := pow_pos (norm_pos_iff.mpr ha) 6
    positivity
  have hsum0 : ∑ σ : Equiv.Perm (Fin 4),
      n6L4BlockRawUniq a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (ne_of_gt hfac_pos)
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      ((![b, c, d, e] : Fin 4 → ℂ) (σ 0) + (![b, c, d, e] : Fin 4 → ℂ) (σ 1)) -
      ((![b, c, d, e] : Fin 4 → ℂ) (σ 2) + (![b, c, d, e] : Fin 4 → ℂ) (σ 3)) = 0 := by
    intro σ
    have hle : n6L4BlockRawUniq a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin 4) =>
          n6L4BlockRawUniq a ((![b, c, d, e] : Fin 4 → ℂ) (τ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (τ 1))
            ((![b, c, d, e] : Fin 4 → ℂ) (τ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (τ 3)))
        (fun τ _ => n6L4BlockRawUniq_nonneg _ _ _ _ _) (Finset.mem_univ σ)
      linarith only [h1, hsum0]
    have h0' : n6L4BlockRawUniq a ((![b, c, d, e] : Fin 4 → ℂ) (σ 0)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 1))
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2)) ((![b, c, d, e] : Fin 4 → ℂ) (σ 3)) = 0 :=
      le_antisymm hle (n6L4BlockRawUniq_nonneg _ _ _ _ _)
    unfold n6L4BlockRawUniq at h0'
    have hcoeff : (3 * (n6L4WtUniq : ℝ) / (n6L4Dtot * n6L4M_V3 : ℝ)) ≠ 0 := by
      unfold n6L4WtUniq n6L4Dtot n6L4M_V3; norm_num
    have hsq0 : ‖(((![b, c, d, e] : Fin 4 → ℂ) (σ 0) + (![b, c, d, e] : Fin 4 → ℂ) (σ 1)) -
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2) + (![b, c, d, e] : Fin 4 → ℂ) (σ 3))) *
        a ^ 3 * starRingEnd ℂ a ^ 2‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h0').resolve_left hcoeff
    have hmul0 : (((![b, c, d, e] : Fin 4 → ℂ) (σ 0) + (![b, c, d, e] : Fin 4 → ℂ) (σ 1)) -
        ((![b, c, d, e] : Fin 4 → ℂ) (σ 2) + (![b, c, d, e] : Fin 4 → ℂ) (σ 3))) *
        a ^ 3 * starRingEnd ℂ a ^ 2 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hne1 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
    have hne2 : starRingEnd ℂ a ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => ha (by simpa using congrArg (starRingEnd ℂ) h))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hne2)).resolve_right hne1
  have e1 : (b + c) - (d + e) = 0 := by
    simpa [Equiv.Perm.coe_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] using hterm 1
  have e2 : (b + d) - (c + e) = 0 := by
    have h := hterm (Equiv.swap (1 : Fin 4) 2)
    have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [h0, h1, h2, h3] at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] using h
  have e3 : (b + e) - (d + c) = 0 := by
    have h := hterm (Equiv.swap (1 : Fin 4) 3)
    have h0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
    have h3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
    rw [h0, h1, h2, h3] at h
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] using h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (e2 + e3) / 2
  · linear_combination (e1 - e2) / 2
  · linear_combination (e2 - e3) / 2

/-- **Unconditional Global `L^4` Dual Smale Inequality for ALL Complex Sextics (`n = 6`)**,
    with strict equality characterization (`w 0 = w 1 = w 2 = w 3 = w 4`). -/
theorem degree6_L4_global (w : Fin 5 → ℂ) (hw : ∀ j : Fin 5, w j ≠ 0) :
    1 ≤ phiL4 6 w ∧ (phiL4 6 w = 1 ↔ ∀ j : Fin 5, w j = w 0) := by
  let S : ℝ := ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2
  let Q : ℝ := ‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 + ‖w 3‖ ^ 4 + ‖w 4‖ ^ 4
  let q : Fin 5 → ℝ := fun j => ‖(6 : ℂ) * dualSmaleQuotient 6 w j‖ ^ 2
  let L : ℝ := ‖w 0‖ ^ 2 * q 0 + ‖w 1‖ ^ 2 * q 1 + ‖w 2‖ ^ 2 * q 2 + ‖w 3‖ ^ 2 * q 3 + ‖w 4‖ ^ 2 * q 4
  have hw0 : 0 < ‖w 0‖ := norm_pos_iff.mpr (hw 0)
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hL_nn : 0 ≤ L := by dsimp only [L, q]; positivity
  have hphi : 5 * phiL4 6 w = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2 := by
    unfold phiL4; dsimp only [q]
    rw [Fin.sum_univ_five]; norm_num; ring
  have hA0 : ‖A6 (w 0) (w 1) (w 2) (w 3) (w 4)‖ ^ 2 = 100 * (‖w 0‖ ^ 2 * q 0) := by
    have h := six_mul_quotient_zero_eq_A6 w (hw 0)
    have h10 : (10 * w 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (hw 0)
    have hmul : A6 (w 0) (w 1) (w 2) (w 3) (w 4) = 10 * w 0 * ((6 : ℂ) * dualSmaleQuotient 6 w 0) := by
      rw [h]; exact (mul_div_cancel₀ _ h10).symm
    rw [hmul, norm_mul, norm_mul, Complex.norm_ofNat]; dsimp only [q]; ring
  have hA1 : ‖A6 (w 1) (w 2) (w 3) (w 4) (w 0)‖ ^ 2 = 100 * (‖w 1‖ ^ 2 * q 1) := by
    have h := six_mul_quotient_one_eq_A6 w (hw 1)
    have h10 : (10 * w 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (hw 1)
    have hmul : A6 (w 1) (w 2) (w 3) (w 4) (w 0) = 10 * w 1 * ((6 : ℂ) * dualSmaleQuotient 6 w 1) := by
      rw [h]; exact (mul_div_cancel₀ _ h10).symm
    rw [hmul, norm_mul, norm_mul, Complex.norm_ofNat]; dsimp only [q]; ring
  have hA2 : ‖A6 (w 2) (w 3) (w 4) (w 0) (w 1)‖ ^ 2 = 100 * (‖w 2‖ ^ 2 * q 2) := by
    have h := six_mul_quotient_two_eq_A6 w (hw 2)
    have h10 : (10 * w 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (hw 2)
    have hmul : A6 (w 2) (w 3) (w 4) (w 0) (w 1) = 10 * w 2 * ((6 : ℂ) * dualSmaleQuotient 6 w 2) := by
      rw [h]; exact (mul_div_cancel₀ _ h10).symm
    rw [hmul, norm_mul, norm_mul, Complex.norm_ofNat]; dsimp only [q]; ring
  have hA3 : ‖A6 (w 3) (w 4) (w 0) (w 1) (w 2)‖ ^ 2 = 100 * (‖w 3‖ ^ 2 * q 3) := by
    have h := six_mul_quotient_three_eq_A6 w (hw 3)
    have h10 : (10 * w 3 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (hw 3)
    have hmul : A6 (w 3) (w 4) (w 0) (w 1) (w 2) = 10 * w 3 * ((6 : ℂ) * dualSmaleQuotient 6 w 3) := by
      rw [h]; exact (mul_div_cancel₀ _ h10).symm
    rw [hmul, norm_mul, norm_mul, Complex.norm_ofNat]; dsimp only [q]; ring
  have hA4 : ‖A6 (w 4) (w 0) (w 1) (w 2) (w 3)‖ ^ 2 = 100 * (‖w 4‖ ^ 2 * q 4) := by
    have h := six_mul_quotient_four_eq_A6 w (hw 4)
    have h10 : (10 * w 4 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (hw 4)
    have hmul : A6 (w 4) (w 0) (w 1) (w 2) (w 3) = 10 * w 4 * ((6 : ℂ) * dualSmaleQuotient 6 w 4) := by
      rw [h]; exact (mul_div_cancel₀ _ h10).symm
    rw [hmul, norm_mul, norm_mul, Complex.norm_ofNat]; dsimp only [q]; ring
  have hsos := G6_exact_sos w hw
  dsimp only at hsos
  rw [hA0, hA1, hA2, hA3, hA4] at hsos
  have hsos' : 100 * S * (2 * S * L - (5 * Q + S ^ 2)) =
      G6SosBlock (w 0) (w 1) (w 2) (w 3) (w 4) +
      G6SosBlock (w 1) (w 2) (w 3) (w 4) (w 0) +
      G6SosBlock (w 2) (w 3) (w 4) (w 0) (w 1) +
      G6SosBlock (w 3) (w 4) (w 0) (w 1) (w 2) +
      G6SosBlock (w 4) (w 0) (w 1) (w 2) (w 3) := by
    have hL_eq : 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2) ^ 2 *
        (100 * (‖w 0‖ ^ 2 * q 0) + 100 * (‖w 1‖ ^ 2 * q 1) +
         100 * (‖w 2‖ ^ 2 * q 2) + 100 * (‖w 3‖ ^ 2 * q 3) + 100 * (‖w 4‖ ^ 2 * q 4)) -
        100 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2) *
          (5 * (‖w 0‖ ^ 4 + ‖w 1‖ ^ 4 + ‖w 2‖ ^ 4 + ‖w 3‖ ^ 4 + ‖w 4‖ ^ 4) +
           (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 + ‖w 4‖ ^ 2) ^ 2) =
        100 * S * (2 * S * L - (5 * Q + S ^ 2)) := by
      dsimp only [S, Q, L]; ring
    rw [hL_eq] at hsos
    exact hsos
  have hb0 := G6SosBlock_nonneg (w 0) (w 1) (w 2) (w 3) (w 4)
  have hb1 := G6SosBlock_nonneg (w 1) (w 2) (w 3) (w 4) (w 0)
  have hb2 := G6SosBlock_nonneg (w 2) (w 3) (w 4) (w 0) (w 1)
  have hb3 := G6SosBlock_nonneg (w 3) (w 4) (w 0) (w 1) (w 2)
  have hb4 := G6SosBlock_nonneg (w 4) (w 0) (w 1) (w 2) (w 3)
  have h2SL : 5 * Q + S ^ 2 ≤ 2 * S * L := by
    have hmul : 0 ≤ 100 * S * (2 * S * L - (5 * Q + S ^ 2)) := by
      rw [hsos']; exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hb0 hb1) hb2) hb3) hb4
    have hdiff := nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 100 * S)
    linarith only [hdiff]
  have hL2 : 5 * Q ≤ L ^ 2 := by
    have haux : ∀ (s qv lv : ℝ), 0 < s → 0 < qv → 0 ≤ lv → 5 * qv + s ^ 2 ≤ 2 * s * lv → 5 * qv ≤ lv ^ 2 := by
      intro s qv lv hs hq hlv hle
      have hpos1 : 0 ≤ 5 * qv + s ^ 2 := by positivity
      have hsq : (5 * qv + s ^ 2) ^ 2 ≤ (2 * s * lv) ^ 2 := by
        have hf : (2 * s * lv) ^ 2 - (5 * qv + s ^ 2) ^ 2 =
            (2 * s * lv - (5 * qv + s ^ 2)) * (2 * s * lv + (5 * qv + s ^ 2)) := by ring
        have hp : 0 ≤ (2 * s * lv - (5 * qv + s ^ 2)) * (2 * s * lv + (5 * qv + s ^ 2)) :=
          mul_nonneg (by linarith only [hle]) (by linarith only [hle, hpos1])
        linarith only [hf, hp]
      have ham : 20 * s ^ 2 * qv ≤ (5 * qv + s ^ 2) ^ 2 := by
        have hd : (5 * qv + s ^ 2) ^ 2 - 20 * s ^ 2 * qv = (5 * qv - s ^ 2) ^ 2 := by ring
        linarith only [hd, sq_nonneg (5 * qv - s ^ 2)]
      have h4 : 4 * s ^ 2 * (5 * qv) ≤ 4 * s ^ 2 * lv ^ 2 := by linarith only [ham, hsq]
      exact le_of_mul_le_mul_left h4 (by positivity : 0 < 4 * s ^ 2)
    exact haux S Q L hS_pos hQ_pos hL_nn h2SL
  have hCS : L ^ 2 ≤ Q * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2) := by
    have hid : Q * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2) - L ^ 2 =
        (‖w 0‖ ^ 2 * q 1 - ‖w 1‖ ^ 2 * q 0) ^ 2 + (‖w 0‖ ^ 2 * q 2 - ‖w 2‖ ^ 2 * q 0) ^ 2 +
        (‖w 0‖ ^ 2 * q 3 - ‖w 3‖ ^ 2 * q 0) ^ 2 + (‖w 0‖ ^ 2 * q 4 - ‖w 4‖ ^ 2 * q 0) ^ 2 +
        (‖w 1‖ ^ 2 * q 2 - ‖w 2‖ ^ 2 * q 1) ^ 2 + (‖w 1‖ ^ 2 * q 3 - ‖w 3‖ ^ 2 * q 1) ^ 2 +
        (‖w 1‖ ^ 2 * q 4 - ‖w 4‖ ^ 2 * q 1) ^ 2 + (‖w 2‖ ^ 2 * q 3 - ‖w 3‖ ^ 2 * q 2) ^ 2 +
        (‖w 2‖ ^ 2 * q 4 - ‖w 4‖ ^ 2 * q 2) ^ 2 + (‖w 3‖ ^ 2 * q 4 - ‖w 4‖ ^ 2 * q 3) ^ 2 := by
      dsimp only [Q, L]; ring
    have hnn : 0 ≤ Q * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2) - L ^ 2 := by
      rw [hid]; positivity
    linarith only [hnn]
  have hge1 : 1 ≤ phiL4 6 w := by
    have : 5 * Q * 1 ≤ 5 * Q * phiL4 6 w := by
      calc 5 * Q * 1 = 5 * Q := by ring
        _ ≤ L ^ 2 := hL2
        _ ≤ Q * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2) := hCS
        _ = Q * (5 * phiL4 6 w) := by rw [hphi]
        _ = 5 * Q * phiL4 6 w := by ring
    exact le_of_mul_le_mul_left this (by positivity : 0 < 5 * Q)
  refine ⟨hge1, ?_⟩
  constructor
  · intro heq1
    have hL2_eq : L ^ 2 = 5 * Q := by
      have hle : L ^ 2 ≤ 5 * Q := by
        calc L ^ 2 ≤ Q * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2) := hCS
          _ = Q * (5 * phiL4 6 w) := by rw [hphi]
          _ = 5 * Q := by rw [heq1]; ring
      linarith only [hL2, hle]
    have h2SL_eq : 2 * S * L = 5 * Q + S ^ 2 := by
      have haux : ∀ (s qv lv : ℝ), 0 < s → 0 < qv → 0 ≤ lv →
          5 * qv + s ^ 2 ≤ 2 * s * lv → lv ^ 2 = 5 * qv → 2 * s * lv = 5 * qv + s ^ 2 := by
        intro s qv lv hs hq hlv hle heq
        have h1 : (2 * s * lv) ^ 2 = 20 * s ^ 2 * qv := by linear_combination 4 * s ^ 2 * heq
        have h2 : 20 * s ^ 2 * qv ≤ (5 * qv + s ^ 2) ^ 2 := by
          have hd : (5 * qv + s ^ 2) ^ 2 - 20 * s ^ 2 * qv = (5 * qv - s ^ 2) ^ 2 := by ring
          linarith only [hd, sq_nonneg (5 * qv - s ^ 2)]
        have h3 : (2 * s * lv - (5 * qv + s ^ 2)) * (2 * s * lv + (5 * qv + s ^ 2)) ≤ 0 := by
          have hf : (2 * s * lv - (5 * qv + s ^ 2)) * (2 * s * lv + (5 * qv + s ^ 2)) =
              (2 * s * lv) ^ 2 - (5 * qv + s ^ 2) ^ 2 := by ring
          linarith only [hf, h1, h2]
        have h4 : 0 < 2 * s * lv + (5 * qv + s ^ 2) := by positivity
        have hle2 : 2 * s * lv - (5 * qv + s ^ 2) ≤ 0 := nonpos_of_mul_nonpos_left h3 h4
        linarith only [hle, hle2]
      exact haux S Q L hS_pos hQ_pos hL_nn h2SL hL2_eq
    have hsum0 : G6SosBlock (w 0) (w 1) (w 2) (w 3) (w 4) +
        G6SosBlock (w 1) (w 2) (w 3) (w 4) (w 0) +
        G6SosBlock (w 2) (w 3) (w 4) (w 0) (w 1) +
        G6SosBlock (w 3) (w 4) (w 0) (w 1) (w 2) +
        G6SosBlock (w 4) (w 0) (w 1) (w 2) (w 3) = 0 := by
      rw [← hsos', h2SL_eq]; ring
    have h5zero : ∀ x0 x1 x2 x3 x4 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 →
        x0 + x1 + x2 + x3 + x4 = 0 → x0 = 0 ∧ x1 = 0 := by
      intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4 hs; constructor <;> linarith
    obtain ⟨hblk0, hblk1⟩ := h5zero _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hsum0
    have hsum_zero_r : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y = 0 → y = 0 := fun _ _ hx hy h => by linarith
    have hu0 : G6SosBlockUniq (w 0) (w 1) (w 2) (w 3) (w 4) = 0 :=
      hsum_zero_r _ _ (G6SosBlockRest_nonneg _ _ _ _ _) (G6SosBlockUniq_nonneg _ _ _ _ _) hblk0
    have hu1 : G6SosBlockUniq (w 1) (w 2) (w 3) (w 4) (w 0) = 0 :=
      hsum_zero_r _ _ (G6SosBlockRest_nonneg _ _ _ _ _) (G6SosBlockUniq_nonneg _ _ _ _ _) hblk1
    obtain ⟨h12, h23, h34⟩ := n6L4_eq_of_uniq_zero (w 0) (w 1) (w 2) (w 3) (w 4) (hw 0) hu0
    obtain ⟨_, _, h40⟩ := n6L4_eq_of_uniq_zero (w 1) (w 2) (w 3) (w 4) (w 0) (hw 1) hu1
    intro j; fin_cases j
    · rfl
    · exact h12.trans (h23.trans (h34.trans h40))
    · exact h23.trans (h34.trans h40)
    · exact h34.trans h40
    · exact h40
  · intro hall
    have hq_one : ∀ j : Fin 5, q j = 1 := by
      intro j
      have hconst : ∀ k : Fin 5, w k = w 0 := hall
      have hA : A6 (w 0) (w 0) (w 0) (w 0) (w 0) = 10 * w 0 := by
        unfold A6; field_simp [hw 0]; ring
      have hqj : (6 : ℂ) * dualSmaleQuotient 6 w j = 1 := by
        fin_cases j
        · change (6 : ℂ) * dualSmaleQuotient 6 w 0 = 1
          rw [six_mul_quotient_zero_eq_A6 w (hw 0), hconst 1, hconst 2, hconst 3, hconst 4, hA]
          exact div_self (mul_ne_zero (by norm_num) (hw 0))
        · change (6 : ℂ) * dualSmaleQuotient 6 w 1 = 1
          rw [six_mul_quotient_one_eq_A6 w (hw 1), hconst 1, hconst 2, hconst 3, hconst 4, hA]
          exact div_self (mul_ne_zero (by norm_num) (hw 0))
        · change (6 : ℂ) * dualSmaleQuotient 6 w 2 = 1
          rw [six_mul_quotient_two_eq_A6 w (hw 2), hconst 1, hconst 2, hconst 3, hconst 4, hA]
          exact div_self (mul_ne_zero (by norm_num) (hw 0))
        · change (6 : ℂ) * dualSmaleQuotient 6 w 3 = 1
          rw [six_mul_quotient_three_eq_A6 w (hw 3), hconst 1, hconst 2, hconst 3, hconst 4, hA]
          exact div_self (mul_ne_zero (by norm_num) (hw 0))
        · change (6 : ℂ) * dualSmaleQuotient 6 w 4 = 1
          rw [six_mul_quotient_four_eq_A6 w (hw 4), hconst 1, hconst 2, hconst 3, hconst 4, hA]
          exact div_self (mul_ne_zero (by norm_num) (hw 0))
      dsimp only [q]; rw [hqj, norm_one, one_pow]
    rw [hq_one 0, hq_one 1, hq_one 2, hq_one 3, hq_one 4] at hphi
    linarith

/-- **LITERAL `P : ℂ[X]` THEOREM (Unconditional Global `L^4` Dual Smale for ALL Complex Sextics)**:
    For EVERY normalized complex sextic `P : ℂ[X]` (`P.natDegree = 6`, `P(0) = 0`, `P'(0) = 1`):
      `1 ≤ polyPhiLp 6 4 P`,
    with equality if and only if `P` is an extremal sextic
    `∃ c ≠ 0, ∀ z, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)`. -/
theorem degree6_L4_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 6)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 6 4 P ∧
      (polyPhiLp 6 4 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)) := by
  rcases exists_invCrits_representation (by omega : 2 ≤ 6) P hdeg hP0 hP'0 with ⟨w, hw, hP, hroots⟩
  rw [polyPhiLp_eq_phiLp (n := 6) 4 P w hw hP hroots, phiLp_four_eq_phiL4]
  have hmain := degree6_L4_global w hw
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2]
  constructor
  · intro hall
    refine ⟨w 0, hw 0, fun z => ?_⟩
    have hw_const : w = fun _ : Fin 5 => w 0 := funext hall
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
    intro j
    rw [hroot j, hroot 0]

end DualSmaleLp

