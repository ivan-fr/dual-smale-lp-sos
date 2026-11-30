# Dual Smale $L^p$ Mean Value Conjecture — Pure Lean 4 Formalization

Self-contained, pure Lean 4 (`v4.36.0`, Mathlib4) formalization of exact algebraic Sum-of-Squares (SOS) and all-$(n, p)$ phase-transition theorems for the $L^p$ Dual Smale Mean Value Functional:

$$\Phi_{n,p}(P) := \frac{1}{n-1}\sum_{\zeta \in \mathrm{roots}(P')} \left|n \frac{P(\zeta)}{\zeta}\right|^p$$

for normalized complex polynomials $P \in \mathbb{C}[z]$ of degree $n \ge 2$ with $P(0) = 0, P'(0) = 1$, where the extremal polynomial is $P_c(z) = \frac{1 - (1 - c z)^n}{n c}$ ($\Phi_{n,p}(P_c) = 1$).

- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**.
- Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Formalized Theorems

### 1. All-$(n, p)$ Master Phase-Transition Theorem (`DualSmaleLp/AllNPhaseTransition.lean`)
- `elemSym_one_add`, `beta_sum_choose`, `n_mul_quotient_one_add`: Exact all-$n$ shift identity
  $$n\,Q_j(1 + \eta) = \sum_{r=0}^{n-1} \frac{(-1)^r}{\binom{n-1}{r}} e_r(\eta).$$
- `n_mul_quotient_perturbation_exact`: Exact cancellation of $\delta_j^2$ at second order for all $n \ge 3$ and centered $\sum_k \delta_k = 0$:
  $$n\,Q_j(1 + \varepsilon \delta) = 1 + \varepsilon \delta_j - \frac{\varepsilon^2}{(n-1)(n-2)}\sum_k \delta_k^2 + \varepsilon^3 R_j(\varepsilon).$$
- `master_all_n_p_phase_transition`: Exact second-order limit for ALL $n \ge 3$, ALL $p \in \mathbb{R}$, and ALL centered $\delta$:
  $$\lim_{\varepsilon \to 0,\,\varepsilon \ne 0} \frac{\Phi_{n,p}(1 + \varepsilon \delta) - 1}{\varepsilon^2} = \frac{p}{2(n-1)}\left(\frac{(p-1)(n-2)-2}{n-2}\sum_k x_k^2 + \frac{n}{n-2}\sum_k y_k^2\right).$$
- **Corollaries** (with literal `P : ℂ[X]` constructions):
  - `phase_transition_supercritical`: Strict local minimum at $P_n$ along every nonzero centered direction whenever $p > \frac{n}{n-2}$.
  - `phase_transition_subcritical_refutation`: Explicit normalized degree-$n$ polynomial $P \in \mathbb{C}[X]$ with $\Phi_{n,p}(P) < 1$ for every $n \ge 3$ and $0 < p < \frac{n}{n-2}$.
  - `L1_dual_smale_fails_all_n`: $L^1$ ($p=1$) fails for every $n \ge 3$.
  - `L2_dual_smale_fails_n3` & `L2_dual_smale_strict_local_min_all_n_ge_5`: $L^2$ fails at $n=3$ and is strictly locally minimal for all $n \ge 5$.
  - `L4_dual_smale_strict_local_min_all_n`: $L^4$ is strictly locally minimal for all $n \ge 3$.
  - `equal_modulus_tangential_strict_local_min_all_n_p`: Purely imaginary (unit-circle tangent) perturbations give strict local minimality for all $n \ge 3$ and all $p > 0$.

### 2. Unconditional Global $L^4$ Theorem for $n = 3$ (`DualSmaleLp/Degree3L4Global.lean`)
- `degree3_L4_exact_sos`, `degree3_L4_global`, `degree3_L4_global_polynomial`:
  Exact 3-square rational SOS identity proving $\Phi_{3,4}(P) \ge 1$ for ALL normalized complex cubics $P \in \mathbb{C}[X]$, with equality iff $P$ is extremal.

### 3. Exact Equal-Modulus $L^2$ Theorems for $n = 3, 4, 5$ (`DualSmaleLp/EqualModulusL2.lean`)
- `degree3_equal_modulus_L2_polynomial` ($n=3$): $\Phi_{3,2}(w) - 1 = \frac{3}{4}\|w_1 - w_2\|^2 \ge 0$.
- `degree4_equal_modulus_L2_polynomial` ($n=4$): $\Phi_{4,2}(w) - 1 = \frac{1}{18}((9-|e_1|^2)(13-|e_1|^2) + \prod_{j<k}|w_j-w_k|^2) \ge 0$.
- `degree5_equal_modulus_L2_polynomial` ($n=5$): Exact 4-term $(X, Y, Z) \in [0,1]^3$ SOS identity proving $\Phi_{5,2}(P) \ge 1$ for all normalized quintics with equal-modulus critical points, with strict uniqueness of $P_5$.

### 4. Exact Global $L^2$ Theorem for $n = 6$ Critical 1-Complex-Variable Family (`DualSmaleLp/Degree6OneVarL2.lean`)
- `oneVarFamily_quotient_at_one`, `oneVarFamily_quotient_at_z`: Exact all-$n$ closed forms for $w = (1, \dots, 1, z)$.
- `F6Poly_eq_sos`, `degree6_oneVar_L2_global`, `degree6_oneVar_L2_global_polynomial`: Exact 20-square rational SOS proof (verified by pure `ring` + `positivity`) that $\Phi_{6,2}(1,1,1,1,z) \ge 1$ for all $z \in \mathbb{C}\setminus\{0\}$, with equality iff $z = 1$.

## Build & Axiom Audit

```bash
cd lean
lake build
lake env lean check_axioms.lean
```
