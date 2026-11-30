/-
  DualSmaleLp.lean

  Root module exporting all pure Lean 4 formalized theorems for the L^p Dual Smale
  Mean Value Conjecture:
    1. `DualSmaleLp.Defs` — Core definitions (`phiLp`, `phiL2`, `phiL4`, `polyPhiLp`) and the
       all-degree (`n ≥ 2`) Fundamental Theorem of Algebra polynomial bridge.
    2. `DualSmaleLp.AllNPhaseTransition` — Exact all-`(n, p)` Master Phase-Transition Theorem
       (`p_loc(n) = n / (n - 2)`), true multivariate open-ball strict local minimality for all
       `p > n / (n - 2)`, `L^1` refutation for all `n ≥ 3`, `L^2` refutation at `n = 3` and
       open-ball strict local minimality for all `n ≥ 5`, `L^4` open-ball strict local
       minimality for all `n ≥ 3`, and equal-modulus tangential strict local minimality for
       all `n ≥ 3, p > 0`.
    3. `DualSmaleLp.Degree5L2Separation` — Exact Gaussian-integer global counterexample
       `w = (8, 2 - i, 3, 2 + i)` (`Φ_{5,2} = 59407154573 / 61152952320 < 1`) proving strict
       separation between the local and global thresholds (`p_loc(5) = 5/3 < 2 < p_glob(5)`).
    4. `DualSmaleLp.Degree3L4Global` — Exact global `L^4` SOS theorem for all complex cubics
       (`n = 3`), with strict uniqueness of the extremal cubic.
    5. `DualSmaleLp.Degree4L4Global` — Unconditional global `L^4` SOS theorem for ALL complex
       quartics (`n = 4`) via Cauchy-Schwarz, square-root-free AM-GM, and an exact `S_3`-symmetric
       11-cyclic-square rational SOS identity, with strict uniqueness of the extremal quartic.
    6. `DualSmaleLp.EqualModulusL2` — Exact, search-free algebraic SOS proofs of the
       equal-modulus `L^2` Dual Smale inequality for `n = 3, 4, 5` with strict uniqueness.
    7. `DualSmaleLp.Degree6EqualModulusL2` — Exact 21-square rational SOS proof of the
       equal-modulus `L^2` Dual Smale inequality for `n = 6` with strict uniqueness.
    8. `DualSmaleLp.Degree6OneVarL2` — Exact all-`n` closed form for `(1, ..., 1, z)` and
       exact 20-square rational SOS proof of global `L^2` Dual Smale for `n = 6`, `w = (1,1,1,1,z)`.
-/

import DualSmaleLp.Defs
import DualSmaleLp.AllNPhaseTransition
import DualSmaleLp.Degree5L2Separation
import DualSmaleLp.Degree3L4Global
import DualSmaleLp.Degree4L4Global
import DualSmaleLp.EqualModulusL2
import DualSmaleLp.Degree6EqualModulusL2
import DualSmaleLp.Degree6OneVarL2
