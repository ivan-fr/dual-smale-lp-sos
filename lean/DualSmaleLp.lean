/-
  DualSmaleLp.lean

  Root module exporting all pure Lean 4 formalized theorems for the L^p Dual Smale
  Mean Value Conjecture:
    1. `DualSmaleLp.Defs` — Core definitions (`phiLp`, `phiL2`, `phiL4`, `polyPhiLp`) and the
       all-degree (`n ≥ 2`) Fundamental Theorem of Algebra polynomial bridge.
    2. `DualSmaleLp.AllNPhaseTransition` — Exact all-`(n, p)` Master Phase-Transition Theorem
       (`p_c(n) = n / (n - 2)`), `L^1` refutation for all `n ≥ 3`, `L^2` refutation at `n = 3`
       and strict local minimality for all `n ≥ 5`, `L^4` strict local minimality for all
       `n ≥ 3`, and equal-modulus tangential strict local minimality for all `n ≥ 3, p > 0`.
    3. `DualSmaleLp.Degree3L4Global` — Exact global `L^4` SOS theorem for all complex cubics
       (`n = 3`), with strict uniqueness of the extremal cubic.
    4. `DualSmaleLp.EqualModulusL2` — Exact, search-free algebraic SOS proofs of the
       equal-modulus `L^2` Dual Smale inequality for `n = 3, 4, 5` with strict uniqueness.
    5. `DualSmaleLp.Degree6OneVarL2` — Exact all-`n` closed form for `(1, ..., 1, z)` and
       exact 20-square rational SOS proof of global `L^2` Dual Smale for `n = 6`, `w = (1,1,1,1,z)`.
-/

import DualSmaleLp.Defs
import DualSmaleLp.AllNPhaseTransition
import DualSmaleLp.Degree3L4Global
import DualSmaleLp.EqualModulusL2
import DualSmaleLp.Degree6OneVarL2
