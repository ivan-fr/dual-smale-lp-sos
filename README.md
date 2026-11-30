# Dual Smale $L^p$ Mean Value Conjecture — Pure Lean 4 Formalization

Self-contained, pure Lean 4 (`v4.36.0`, Mathlib4) formalization of exact algebraic Sum-of-Squares (SOS) certificates, all-$(n, p)$ local phase-transition theorems, and local-vs.-global threshold separation for the $L^p$ Dual Smale Mean Value Functional:

$$\Phi_{n,p}(P) := \frac{1}{n-1}\sum_{\zeta \in \mathrm{roots}(P')} \left|n \frac{P(\zeta)}{\zeta}\right|^p$$

for normalized complex polynomials $P \in \mathbb{C}[z]$ of degree $n \ge 2$ with $P(0) = 0, P'(0) = 1$, where the extremal polynomial is $P_c(z) = \frac{1 - (1 - c z)^n}{n c}$ ($\Phi_{n,p}(P_c) = 1$).

- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**.
- Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Local vs. Global Phase-Transition Hierarchy

A central finding of this formalization is the **strict separation** between the exact **local** phase-transition threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ (where $P_n$ switches from a saddle to a strict open-ball local minimum of $\Phi_{n,p}$) and the **global** threshold $p_{\mathrm{glob}}(n) := \inf\{p > 0 : \inf_{\deg P = n} \Phi_{n,p}(P) = 1\}$:

| Degree $n$ | Local threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ | Global threshold $p_{\mathrm{glob}}(n)$ (numerical) | Global $L^2$ ($p=2$) | Global $L^4$ ($p=4$) |
| :--- | :--- | :--- | :--- | :--- |
| $n = 3$ | $3$ | $3$ | **Fails** (proved) | **Holds** (proved, `Degree3L4Global.lean`) |
| $n = 4$ | $2$ | $\approx 2.31$ | **Fails** (degenerate at 2nd order, fails at 3rd) | **Holds** (proved, `Degree4L4Global.lean`) |
| $n = 5$ | $5/3 \approx 1.667$ | $\approx 2.106$ | **Strict local min, global FAILS** (proved, `Degree5L2Separation.lean`) | Conjectured (holds numerically) |
| $n = 6$ | $3/2 = 1.500$ | $\approx 1.975$ | Conjectured ($1$-var & equal-mod proved) | Conjectured (holds numerically) |
| $n = 7$ | $7/5 = 1.400$ | $\approx 1.904$ | Conjectured (holds numerically) | Conjectured (holds numerically) |

## Formalized Theorems

### 1. All-$(n, p)$ Master Phase-Transition & Open-Ball Local Minimality (`DualSmaleLp/AllNPhaseTransition.lean`)
- `elemSym_one_add`, `beta_sum_choose`, `n_mul_quotient_one_add`: Exact all-$n$ shift identity
  $$n\,Q_j(1 + \eta) = \sum_{r=0}^{n-1} \frac{(-1)^r}{\binom{n-1}{r}} e_r(\eta).$$
- `n_mul_quotient_perturbation_exact`: Exact cancellation of $\delta_j^2$ at second order for all $n \ge 3$ and centered $\sum_k \delta_k = 0$:
  $$n\,Q_j(1 + \varepsilon \delta) = 1 + \varepsilon \delta_j - \frac{\varepsilon^2}{(n-1)(n-2)}\sum_k \delta_k^2 + \varepsilon^3 R_j(\varepsilon).$$
- `master_all_n_p_phase_transition`: Exact second-order limit for ALL $n \ge 3$, ALL $p \in \mathbb{R}$, and ALL centered $\delta$:
  $$\lim_{\varepsilon \to 0,\,\varepsilon \ne 0} \frac{\Phi_{n,p}(1 + \varepsilon \delta) - 1}{\varepsilon^2} = \frac{p}{2(n-1)}\left(\frac{(p-1)(n-2)-2}{n-2}\sum_k x_k^2 + \frac{n}{n-2}\sum_k y_k^2\right).$$
- **True Open-Ball & Directional Corollaries** (with literal `P : ℂ[X]` constructions):
  - `phase_transition_supercritical_ball`: **Uniform multivariate open-ball strict local minimum** (`∃ r > 0, ∀ δ, ∑ δ_k = 0 → (∃ k, δ k ≠ 0) → (∀ k, ‖δ k‖ < r) → 1 < Φ_{n,p}(1 + δ)`) for every $n \ge 3$ and $p > p_{\mathrm{loc}}(n) = \frac{n}{n-2}$.
  - `phase_transition_supercritical`: Directional strict local minimum along every nonzero centered direction for $p > \frac{n}{n-2}$.
  - `phase_transition_subcritical_refutation`: Explicit normalized degree-$n$ polynomial $P \in \mathbb{C}[X]$ with $\Phi_{n,p}(P) < 1$ for every $n \ge 3$ and $0 < p < \frac{n}{n-2}$.
  - `L1_dual_smale_fails_all_n`: $L^1$ ($p=1$) fails for every $n \ge 3$.
  - `L2_dual_smale_fails_n3`, `L2_dual_smale_strict_local_min_all_n_ge_5`, `L2_dual_smale_strict_local_min_ball_all_n_ge_5`: $L^2$ fails at $n=3$ and has a strict open-ball local minimum at $P_n$ for all $n \ge 5$.
  - `L4_dual_smale_strict_local_min_all_n`, `L4_dual_smale_strict_local_min_ball_all_n`: $L^4$ has a strict open-ball local minimum at $P_n$ for all $n \ge 3$.
  - `equal_modulus_tangential_strict_local_min_all_n_p`: Purely imaginary (unit-circle tangent) perturbations give strict local minimality for all $n \ge 3$ and all $p > 0$.

### 2. Local-vs.-Global Threshold Separation at $(n = 5, p = 2)$ (`DualSmaleLp/Degree5L2Separation.lean`)
- `phiL2_w5Counterexample_eq`, `phiL2_w5Counterexample_lt_one`, `L2_dual_smale_global_fails_n5`: Exact Gaussian-integer inverse critical point witness $w = (8, 2 - i, 3, 2 + i)$ (corresponding to a real-coefficient quintic with $P'(z) = (1-8z)(1-3z)(1-4z+5z^2)$) achieving the exact rational value
  $$\Phi_{5,2}(P) = \frac{59407154573}{61152952320} \approx 0.9714519 < 1.$$
- `local_vs_global_threshold_separation_n5`: Combines `L2_dual_smale_strict_local_min_ball_all_n_ge_5` and `L2_dual_smale_global_fails_n5` to prove that at $(n = 5, p = 2)$, $P_5$ is a **strict open-ball local minimum** of $\Phi_{5,2}$ yet **not a global minimum** ($p_{\mathrm{loc}}(5) = \frac{5}{3} < 2 < p_{\mathrm{glob}}(5)$).

### 3. Unconditional Global $L^4$ Theorem for $n = 3$ (`DualSmaleLp/Degree3L4Global.lean`)
- `degree3_L4_exact_sos`, `degree3_L4_global`, `degree3_L4_global_polynomial`:
  Exact 3-square rational SOS identity proving $\Phi_{3,4}(P) \ge 1$ for ALL normalized complex cubics $P \in \mathbb{C}[X]$, with equality iff $P$ is extremal.

### 4. Unconditional Global $L^4$ Theorem for $n = 4$ (`DualSmaleLp/Degree4L4Global.lean`)
- `G4_exact_sos`, `degree4_L4_global`, `degree4_L4_global_polynomial`:
  Unconditional proof that $\Phi_{4,4}(P) \ge 1$ for ALL normalized complex quartics $P \in \mathbb{C}[X]$, with equality iff $P$ is extremal.
  Proof chain (zero square roots, zero case splits):
  1. Weighted Cauchy-Schwarz: $(3 Q)\,\Phi_{4,4}(w) \ge L^2$ where $S = \sum |w_j|^2$, $Q = \sum |w_j|^4$, $L = \sum |w_j|^2 |4 Q_j|^2$.
  2. Square-root-free AM-GM: $(3 Q + S^2)^2 = 12 S^2 Q + (3 Q - S^2)^2 \ge 12 S^2 Q$.
  3. Exact $S_3$-symmetric homogeneous 11-cyclic-square rational SOS identity verifying $9(2 S L - (3 Q + S^2)) = \sum_{\mathrm{cyc}} G_{4,\mathrm{sos}}(w_0, w_1, w_2) \ge 0$, with final positive square $\frac{601}{666}|(w_1 - w_2)\overline{w_0}|^2$ forcing strict uniqueness $w_0 = w_1 = w_2$.

### 5. Exact Equal-Modulus $L^2$ Theorems for $n = 3, 4, 5, 6$ (`DualSmaleLp/EqualModulusL2.lean`, `DualSmaleLp/Degree6EqualModulusL2.lean`)
- `degree3_equal_modulus_L2_polynomial` ($n=3$): $\Phi_{3,2}(w) - 1 = \frac{3}{4}\|w_1 - w_2\|^2 \ge 0$.
- `degree4_equal_modulus_L2_polynomial` ($n=4$): $\Phi_{4,2}(w) - 1 = \frac{1}{18}((9-|e_1|^2)(13-|e_1|^2) + \prod_{j<k}|w_j-w_k|^2) \ge 0$.
- `degree5_equal_modulus_L2_polynomial` ($n=5$): Exact 4-term $(X, Y, Z) \in [0,1]^3$ SOS identity proving $\Phi_{5,2}(P) \ge 1$ for all normalized quintics with equal-modulus critical points, with strict uniqueness of $P_5$.
- `degree6_unit_circle_11term`, `degree6_unit_circle_sos_identity`, `degree6_equal_modulus_L2`, `degree6_equal_modulus_L2_polynomial` ($n=6$): Exact 11-term reduction in $(e_1, \bar e_1, e_2, \bar e_2)$ on $|w_j|=1, \prod w_j = 1$ and strictly positive-definite 21-square rational SOS proof (3 blocks of 7 squares by $\mathbb{Z}/5\mathbb{Z}$-weight) proving $\Phi_{6,2}(P) \ge 1$ for all normalized sextics with equal-modulus critical points, with strict uniqueness of $P_6$.

### 6. Exact Global $L^2$ Theorem for $n = 6$ Critical 1-Complex-Variable Family (`DualSmaleLp/Degree6OneVarL2.lean`)
- `oneVarFamily_quotient_at_one`, `oneVarFamily_quotient_at_z`: Exact all-$n$ closed forms for $w = (1, \dots, 1, z)$.
- `F6Poly_eq_sos`, `degree6_oneVar_L2_global`, `degree6_oneVar_L2_global_polynomial`: Exact 20-square rational SOS proof (verified by pure `ring` + `positivity`) that $\Phi_{6,2}(1,1,1,1,z) \ge 1$ for all $z \in \mathbb{C}\setminus\{0\}$, with equality iff $z = 1$.

## Open Global Conjectures Supported by Formal & Numerical Evidence
1. **Global $L^4$ Dual Smale for all $n \ge 5$** (now unconditionally proved for $n = 3, 4$, and open-ball locally minimal for all $n \ge 3$).
2. **Global $L^2$ Dual Smale for all $n \ge 6$** ($n = 6$ is the smallest degree with $p_{\mathrm{glob}}(n) < 2$; equal-modulus and critical 1-complex-variable families are proved, and 3,300+ multi-start global optimizations find $\inf \Phi_{6,2} = 1$ with tightest non-extremal local minimum $\approx 1.0079784$ inside the already-proved 1-variable family).
3. **Equal-Modulus $L^2$ Dual Smale for all $n \ge 7$** (proved for $n = 3, 4, 5, 6$, and tangentially strictly locally minimal for all $n \ge 3, p > 0$).

## Build & Axiom Audit

```bash
cd lean
lake build DualSmaleLp
lake env lean check_axioms.lean
```
