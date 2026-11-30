# Dual Smale $L^p$ & Weighted-$L^p$ Mean Value Hierarchy — Pure Lean 4 Formalization

Self-contained, pure Lean 4 (`v4.36.0`, Mathlib4) formalization of exact algebraic Sum-of-Squares (SOS) proofs for the **Classical Dual Smale Mean Value Conjecture (1981)** in degrees $n = 3, 4, 5, 6$ (**zero boxes, zero interval arithmetic, zero `native_decide`**), unconditional global $L^4$ theorems for degrees $n = 3, 4, 5$, equal-modulus $L^2$ theorems for degrees $n = 3, 4, 5, 6, 7$, all-$(n, p, k)$ phase-transition laws, and formal local-vs.-global threshold separation.

For normalized complex polynomials $P \in \mathbb{C}[z]$ of degree $n \ge 2$ with $P(0) = 0, P'(0) = 1$, define the $L^p$ and weighted-$L^p$ Dual Smale Mean Value Functionals:

$$\Phi_{n,p}(P) := \frac{1}{n-1}\sum_{\zeta \in \mathrm{roots}(P')} \left|n \frac{P(\zeta)}{\zeta}\right|^p, \qquad \Phi^{(k)}_{n,p}(P) := \frac{\sum_{\zeta \in \mathrm{roots}(P')} |\zeta|^{-2k}\left|n \frac{P(\zeta)}{\zeta}\right|^p}{\sum_{\zeta \in \mathrm{roots}(P')} |\zeta|^{-2k}}$$

where the extremal polynomial is $P_c(z) = \frac{1 - (1 - c z)^n}{n c}$ ($\Phi_{n,p}(P_c) = \Phi^{(k)}_{n,p}(P_c) = 1$), and **any** global bound $\Phi^{(k)}_{n,p}(P) \ge 1$ ($p > 0, k \in \mathbb{R}$) immediately implies the **Classical Dual Smale Conjecture** $\max_{\zeta \in \mathrm{roots}(P')} \left|n \frac{P(\zeta)}{\zeta}\right| \ge 1$.

- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**.
- All **78 audited headline theorems** depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Summary Table of Formally Verified Results

| Degree $n$ | Classical Dual Smale ($\max_j |n Q_j| \ge 1$) via Pure-Poly SOS | Global Weighted-$L^2$ ($k = n - 2$, zero denom.) | Global Unweighted $L^4$ ($\Phi_{n,4} \ge 1$) | Equal-Modulus $L^2$ ($\|w_j\| = R$) | Unweighted $L^2$ ($\Phi_{n,2}$) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $n = 3$ | **Proved** (1-term SOS) | **Proved** (`AllNWeightedL4.lean`) | **Proved** (`Degree3L4Global.lean`) | **Proved** (`EqualModulusL2.lean`) | **Fails** (proved) |
| $n = 4$ | **Proved** (3-term integer SOS) | **Proved** (`AllNWeightedL4.lean`) | **Proved** (`Degree4L4Global.lean`) | **Proved** (`EqualModulusL2.lean`) | **Fails** (critical) |
| $n = 5$ | **Proved** ($S_4$ degree-6 SOS) | **Proved** (`AllNWeightedL4.lean`) | **Proved** (`Degree5L4Global.lean`) | **Proved** (`EqualModulusL2.lean`) | **Local min, global FAILS** (proved!) |
| $n = 6$ | **Proved** (36-sq power-sum SOS) | **Proved** (`Degree6L2Global.lean`) | Open-ball local min (proved) | **Proved** (`Degree6EqualModulusL2.lean`) | Conjectured ($1$-var & eq-mod proved) |
| $n = 7$ | Open-ball local min (proved) | Open-ball local min (proved) | Open-ball local min (proved) | **Proved** (`Degree7EqualModulusL2.lean`) | Open-ball local min (proved) |
| **All $n \ge 3$** | Local min for $p + 4k > \frac{n}{n-2}$ | Open-ball local min (`AllNWeightedL4.lean`) | Open-ball local min (`AllNPhaseTransition.lean`) | Tangential local min $\forall p > 0$ | Local threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ |

---

## Local vs. Global Phase-Transition Hierarchy

A central finding of this formalization is the **strict separation** between the exact **local** threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ (and weighted threshold $p_c(n, k) = \frac{n}{n-2} - 4k$) and the **global** unweighted threshold $p_{\mathrm{glob}}(n) := \inf\{p > 0 : \inf_{\deg P = n} \Phi_{n,p}(P) = 1\}$:

| Degree $n$ | Local threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ | Numerical global threshold $p_{\mathrm{glob}}(n)$ | Status |
| :--- | :---: | :---: | :--- |
| $n = 3$ | $3.000$ | $\approx 3.000$ | $L^2$ fails, $L^4$ proved globally |
| $n = 4$ | $2.000$ | $\approx 2.31$ | $L^4$ proved globally |
| $n = 5$ | $5/3 \approx 1.667$ | $\approx 2.106$ | **$L^2$ separated formally** ($5/3 < 2 < p_{\mathrm{glob}}(5)$); **$L^4$ & weighted-$L^2$ proved globally** |
| $n = 6$ | $3/2 = 1.500$ | $\approx 1.975 < 2$ | **Weighted-$L^2$ & Classical Dual Smale proved globally**; unweighted $L^2$ conjectured |
| $n = 7$ | $7/5 = 1.400$ | $\approx 1.904 < 2$ | Equal-modulus $L^2$ proved globally; weighted-$L^2$ & unweighted $L^2$ conjectured |

---

## Formalized Modules & Headline Theorems

### 1. All-$(n, p)$ Master Phase-Transition & Open-Ball Local Minimality (`DualSmaleLp/AllNPhaseTransition.lean`)
- `n_mul_quotient_one_add`, `n_mul_quotient_perturbation_exact`: Exact all-$n$ combinatorial shift identity and $\delta_j^2$ cancellation.
- `master_all_n_p_phase_transition`: Exact second-order limit for ALL $n \ge 3, p \in \mathbb{R}$ and centered $\delta$:
  $$\lim_{\varepsilon \to 0,\,\varepsilon \ne 0} \frac{\Phi_{n,p}(1 + \varepsilon \delta) - 1}{\varepsilon^2} = \frac{p}{2(n-1)}\left(\frac{(p-1)(n-2)-2}{n-2}\sum_k x_k^2 + \frac{n}{n-2}\sum_k y_k^2\right).$$
- `phase_transition_supercritical_ball`, `L2_dual_smale_strict_local_min_ball_all_n_ge_5`, `L4_dual_smale_strict_local_min_ball_all_n`: **Uniform multivariate open-ball strict local minimality** for all $p > \frac{n}{n-2}$.
- `phase_transition_subcritical_refutation`, `L1_dual_smale_fails_all_n`, `L2_dual_smale_fails_n3`, `equal_modulus_tangential_strict_local_min_all_n_p`.

### 2. All-$(n, p, k)$ Weighted Phase Transition & Pure-Polynomial Classical Dual Smale for $n = 3, 4, 5$ (`DualSmaleLp/AllNWeightedL4.lean`)
- `master_all_n_p_k_weighted_phase_transition` & `weighted_phase_transition_supercritical_ball`: Exact linear threshold shift $p_c(n, k) = \frac{n}{n-2} - 4k$ with open-ball strict local minimality.
- `master_all_n_k_psi_phase_transition`, `psiWeighted_le_phiL4`, `psi_k_one_strict_local_min_all_n`: Proves the Cauchy-Schwarz lower bound $\Psi_{n,k}(w) \le \Phi_{n,4}(w)$ has radial curvature uniquely maximized at $k = 1$ for ALL $n \ge 3$, matching the exact 2nd-order Hessian of $\Phi_{n,4}$.
- `denomClearedQuotient_eq`, `phiWeighted_denom_clearing_ge_one_iff`, `classical_dual_smale_of_polyPhiWeighted_ge_one`: Exact all-$n$ denominator-clearing identity turning $\Phi^{(n-2)}_{n,2}(w) \ge 1$ into a pure bihomogeneous degree-$(n-2, n-2)$ polynomial inequality implying Classical Dual Smale.
- **Unconditional Pure-Polynomial SOS Proofs of Classical Dual Smale** (zero multipliers, zero denominators, strict uniqueness):
  - `degree3_classical_dual_smale` ($n=3, k=1$): 1-term exact identity $6\|a-b\|^2 \ge 0$.
  - `degree4_classical_dual_smale` ($n=4, k=2$): 3-term pure integer degree-4 SOS.
  - `degree5_classical_dual_smale` ($n=5, k=3$): exact $S_4$-isotypic degree-6 rational SOS (8 strictly PD blocks).

### 3. Unconditional Global Weighted-$L^2$ & Classical Dual Smale for ALL Complex Sextics ($n = 6$) (`DualSmaleLp/Degree6L2Global.lean`)
- `H6_exact_sos`, `degree6_weighted_L2_global_poly`, `degree6_weighted_L2_global`, `degree6_dual_smale_global`, `degree6_dual_smale_global_polynomial`:
  Exact **zero-syzygy 36-square rational SOS** in the multisymmetric power sums $p_{a,b} = \sum_{k=0}^4 w_k^a \bar w_k^b$ (using only single-index sums $\sum_{j=0}^4 |F(w_j, \bar w_j; p)|^2$) proving
  $$\sum_{j=0}^4 \left|w_j^4 \cdot 6\,Q_j(w)\right|^2 \ge \sum_{j=0}^4 |w_j|^8 \qquad \forall\, w \in \mathbb{C}^5,$$
  and consequently the **unconditional Classical Dual Smale Mean Value Conjecture in degree $n = 6$** with strict uniqueness of the extremal sextic $P_6(z) = \frac{1 - (1 - cz)^6}{6c}$.

### 4. Local-vs.-Global Threshold Separation at $(n = 5, p = 2)$ (`DualSmaleLp/Degree5L2Separation.lean`)
- `phiL2_w5Counterexample_eq`, `L2_dual_smale_global_fails_n5`, `local_vs_global_threshold_separation_n5`:
  Gaussian-integer witness $w = (8, 2 - i, 3, 2 + i)$ achieving $\Phi_{5,2}(P) = \frac{59407154573}{61152952320} \approx 0.97145 < 1$, proving simultaneously that $P_5$ is a strict open-ball local minimum of $\Phi_{5,2}$ yet NOT a global minimum ($p_{\mathrm{loc}}(5) = \frac{5}{3} < 2 < p_{\mathrm{glob}}(5)$).

### 5. Unconditional Global $L^4$ Theorems for ALL Complex Polynomials of Degrees $n = 3, 4, 5$ (`Degree3L4Global.lean`, `Degree4L4Global.lean`, `Degree5L4Global.lean`)
- `degree3_L4_global_polynomial`: 3-square rational SOS for all complex cubics.
- `degree4_L4_global_polynomial`: $k=1$ weighted Cauchy-Schwarz + AM-GM + $S_3$-symmetric 11-cyclic-square rational SOS for all complex quartics.
- `degree5_L4_global_polynomial`: $k=1$ weighted Cauchy-Schwarz + AM-GM + facial-reduced $S_4$-symmetric 3-block rational SOS for all complex quintics.

### 6. Exact Equal-Modulus $L^2$ Theorems for Degrees $n = 3, 4, 5, 6, 7$ (`EqualModulusL2.lean`, `Degree6EqualModulusL2.lean`, `Degree7EqualModulusL2.lean`)
- Exact algebraic SOS proofs with strict uniqueness of $P_n$ for all polynomials whose critical points lie on a circle $|\zeta| = R > 0$, up through degree $n = 7$ (21-square $\mathbb{Z}/5\mathbb{Z}$-graded SOS for $n=6$; 36-square $\mathbb{Z}/6\mathbb{Z}$-graded SOS for $n=7$).

### 7. Exact Global $L^2$ Theorem for $n = 6$ Critical 1-Complex-Variable Family (`DualSmaleLp/Degree6OneVarL2.lean`)
- `degree6_oneVar_L2_global_polynomial`: Exact 20-square rational SOS proof that $\Phi_{6,2}(1,1,1,1,z) \ge 1$ for all $z \in \mathbb{C}\setminus\{0\}$ (strict equality iff $z = 1$), covering the tightest known non-extremal local minimum ($\approx 1.0079784$) of $\Phi_{6,2}$ over $\mathbb{C}^5$.

---

## Build & Axiom Audit

```bash
cd lean
lake build DualSmaleLp
lake env lean check_axioms.lean
```
