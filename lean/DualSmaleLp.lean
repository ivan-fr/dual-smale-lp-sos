/-
  DualSmaleLp.lean

  Root module exporting all pure Lean 4 formalized theorems for the L^p and Weighted-L^p
  Dual Smale Mean Value Hierarchy:
    1. `DualSmaleLp.Defs` — Core definitions (`phiLp`, `phiL2`, `phiL4`, `polyPhiLp`) and the
       all-degree (`n ≥ 2`) Fundamental Theorem of Algebra polynomial bridge.
    2. `DualSmaleLp.AllNPhaseTransition` — Exact all-`(n, p)` Master Phase-Transition Theorem
       (`p_loc(n) = n / (n - 2)`), true multivariate open-ball strict local minimality for all
       `p > n / (n - 2)`, `L^1` refutation for all `n ≥ 3`, `L^2` refutation at `n = 3` and
       open-ball strict local minimality for all `n ≥ 5`, `L^4` open-ball strict local
       minimality for all `n ≥ 3`, and equal-modulus tangential strict local minimality for
       all `n ≥ 3, p > 0`.
    3. `DualSmaleLp.AllNWeightedL4` — Exact all-`(n, p, k)` weighted phase-transition theorem
       (`p_c(n, k) = n / (n - 2) - 4k`), exact all-`(n, k)` Cauchy-Schwarz `Ψ_{n,k}` curvature
       theorem (uniquely maximized at `k = 1` for all `n ≥ 3`), all-`n` denominator-clearing pure
       polynomial identity (`k = n - 2`), and unconditional pure-polynomial weighted-`L^2` SOS
       proofs of **Classical Dual Smale** for all complex polynomials of degrees `n = 3, 4, 5`
       (with strict uniqueness).
    4. `DualSmaleLp.Degree6L2Global` — Unconditional global weighted-`L^2` (`k = 4`, pure
       bihomogeneous degree-(4,4) polynomial) and **Classical Dual Smale Conjecture** proof for
       ALL complex sextics (`n = 6`), via a zero-syzygy 36-square rational SOS in multisymmetric
       power sums, with strict uniqueness of the extremal sextic `P_6`.
    5. `DualSmaleLp.Degree5L2Separation` — Exact Gaussian-integer global counterexample
       `w = (8, 2 - i, 3, 2 + i)` (`Φ_{5,2} = 59407154573 / 61152952320 < 1`) proving strict
       separation between the local and global thresholds (`p_loc(5) = 5/3 < 2 < p_glob(5)`).
    6. `DualSmaleLp.Degree3L4Global` — Exact global `L^4` SOS theorem for all complex cubics
       (`n = 3`), with strict uniqueness of the extremal cubic.
    7. `DualSmaleLp.Degree4L4Global` — Unconditional global `L^4` SOS theorem for ALL complex
       quartics (`n = 4`) via Cauchy-Schwarz (`k = 1`), square-root-free AM-GM, and an exact
       `S_3`-symmetric 11-cyclic-square rational SOS identity, with strict uniqueness.
    8. `DualSmaleLp.Degree5L4Global` — Unconditional global `L^4` SOS theorem for ALL complex
       quintics (`n = 5`) via Cauchy-Schwarz (`k = 1`), square-root-free AM-GM, and a facial-reduced
       `S_4`-symmetric 3-block rational SOS identity, with strict uniqueness.
    9. `DualSmaleLp.EqualModulusL2` — Exact, search-free algebraic SOS proofs of the
       equal-modulus `L^2` Dual Smale inequality for `n = 3, 4, 5` with strict uniqueness.
   10. `DualSmaleLp.Degree6EqualModulusL2` — Exact 21-square rational SOS proof of the
       equal-modulus `L^2` Dual Smale inequality for `n = 6` with strict uniqueness.
   11. `DualSmaleLp.Degree7EqualModulusL2` — Exact 36-square `ℤ/6ℤ`-graded rational SOS proof of
       the equal-modulus `L^2` Dual Smale inequality for `n = 7` with strict uniqueness.
   12. `DualSmaleLp.Degree6OneVarL2` — Exact all-`n` closed form for `(1, ..., 1, z)` and
       exact 20-square rational SOS proof of global `L^2` Dual Smale for `n = 6`, `w = (1,1,1,1,z)`.
   13. `DualSmaleLp.Degree7L2Global` — Unconditional global weighted-`L^2` (`F_7 ≥ 0`, open case of
       Kayumov-Khammatova 2026) and Dual Smale Conjecture proof for ALL complex septics (`n = 7`),
       via a 311-square distinct-pair + multisymmetric power-sum rational SOS verified by kernel `rfl`.
   14. `DualSmaleLp.Degree6L4Global` — Unconditional global unweighted `L^4` (`Φ_{6,4} ≥ 1`) proof
       for ALL complex sextics (`n = 6`), via a 669-square `S_4`-isotypic rational SOS verified by `rfl`.
   15. `DualSmaleLp.Degree6UnweightedL2Global` — Unconditional global unweighted `L^2` (`Φ_{6,2} ≥ 1`,
       proving `p_glob(6) ≤ 2`) proof for ALL complex sextics (`n = 6`), via a Quillen-Reznick
       bidegree-`(6,6)` Hermitian SOS across 12 `S_5`-isotypic blocks (total dim 537), modularly
       verified in pure Lean 4 kernel under `DualSmaleLp.Degree6UnweightedL2.*`.
-/

import DualSmaleLp.Defs
import DualSmaleLp.AllNPhaseTransition
import DualSmaleLp.AllNWeightedL4
import DualSmaleLp.Degree5L2Separation
import DualSmaleLp.Degree3L4Global
import DualSmaleLp.Degree4L4Global
import DualSmaleLp.Degree5L4Global
import DualSmaleLp.Degree6L2Global
import DualSmaleLp.EqualModulusL2
import DualSmaleLp.Degree6EqualModulusL2
import DualSmaleLp.Degree7EqualModulusL2
import DualSmaleLp.Degree6OneVarL2
import DualSmaleLp.Degree7L2Global
import DualSmaleLp.Degree6L4Global
import DualSmaleLp.Degree6UnweightedL2Global
