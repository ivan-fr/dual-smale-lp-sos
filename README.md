# Dual Smale $L^p$ & Weighted-$L^p$ Mean Value Hierarchy — Pure Lean 4 Formalization

Self-contained, pure Lean 4 (`v4.36.0`, Mathlib4) formalization of exact algebraic Sum-of-Squares (SOS) proofs for the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) and the **Kayumov–Khammatova Tischler–Tyson inequality $F_n \ge 0$** (*JMAA* 2026; *PAMS* 2026) through degree $n = 7$ (**zero boxes, zero interval arithmetic, zero `native_decide`**), unconditional global unweighted $L^4$ theorems for degrees $n = 3, 4, 5, 6$, the **unconditional global unweighted $L^2$ Dual Smale Theorem in degree $n = 6$** ($\Phi_{6,2}(P) \ge 1$, proving $p_{\mathrm{glob}}(6) \le 2$), equal-modulus $L^2$ theorems for degrees $n = 3, 4, 5, 6, 7$, all-$(n, p, k)$ phase-transition laws, and formal local-vs.-global threshold separation.

For normalized complex polynomials $P \in \mathbb{C}[z]$ of degree $n \ge 2$ with $P(0) = 0, P'(0) = 1$, define the $L^p$ and weighted-$L^p$ Dual Smale Mean Value Functionals:

$$\Phi_{n,p}(P) := \frac{1}{n-1}\sum_{\zeta \in \mathrm{roots}(P')} \left|n \frac{P(\zeta)}{\zeta}\right|^p, \qquad \Phi^{(k)}_{n,p}(P) := \frac{\sum_{\zeta \in \mathrm{roots}(P')} |\zeta|^{-2k}\left|n \frac{P(\zeta)}{\zeta}\right|^p}{\sum_{\zeta \in \mathrm{roots}(P')} |\zeta|^{-2k}}$$

where the extremal polynomial is $P_{n,c}(z) = \frac{1 - (1 - c z)^n}{n c}$ ($\Phi_{n,p}(P_{n,c}) = \Phi^{(k)}_{n,p}(P_{n,c}) = 1$), and **any** global bound $\Phi^{(k)}_{n,p}(P) \ge 1$ ($p > 0, k \in \mathbb{R}$) immediately implies the **Dual Smale Mean Value Conjecture** $\max_{\zeta \in \mathrm{roots}(P')} \left|n \frac{P(\zeta)}{\zeta}\right| \ge 1$. At the denominator-clearing weight $k = n - 2$ and $p = 2$, $\Phi^{(n-2)}_{n,2}(P) \ge 1$ is equivalent to the Kayumov–Khammatova functional $F_n(P) = \frac{1}{n^2} H_n(w) \ge 0$ (proved by them for $n \le 5$ and disproved at $n = 9$; we resolve both open degrees $n = 6, 7$, leaving $n = 8$ as the sole undecided degree).

- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**.
- All **90 audited headline theorems** in [`lean/check_axioms.lean`](lean/check_axioms.lean) depend strictly on `[propext, Classical.choice, Quot.sound]`, verified end-to-end by a 49-job, 5-stage parallel GitHub Actions CI matrix.
- Full preprint: [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex)).

---

## Summary Table of Formally Verified Results

| Degree $n$ | Dual Smale ($\max_j |n Q_j| \ge 1$) via Pure-Poly SOS | Global Weighted-$L^2$ ($F_n = \frac{1}{n^2}H_n \ge 0$, $k = n - 2$) | Global Unweighted $L^4$ ($\Phi_{n,4} \ge 1$) | Equal-Modulus $L^2$ ($\|w_j\| = R$) | Global Unweighted $L^2$ ($\Phi_{n,2} \ge 1$) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $n = 3$ | **Proved** (1-term SOS) | **Proved** (`AllNWeightedL4.lean`) | **Proved** (`Degree3L4Global.lean`) | **Proved** (`EqualModulusL2.lean`) | **Fails** (proved) |
| $n = 4$ | **Proved** (3-term integer SOS) | **Proved** (`AllNWeightedL4.lean`) | **Proved** (`Degree4L4Global.lean`) | **Proved** (`EqualModulusL2.lean`) | **Fails** (critical) |
| $n = 5$ | **Proved** ($S_4$ 8-block SOS) | **Proved** (`AllNWeightedL4.lean`) | **Proved** (`Degree5L4Global.lean`) | **Proved** (`EqualModulusL2.lean`) | **Local min, global FAILS** (proved!) |
| $n = 6$ | **Proved** (36-sq power-sum SOS) | **Proved** (`Degree6L2Global.lean`, settles open $n=6$) | **Proved** (669-sq $S_4$-SOS, `Degree6L4Global.lean`) | **Proved** (`Degree6EqualModulusL2.lean`) | **Proved!** (12-block $S_5$ Quillen–Reznick SOS, `Degree6UnweightedL2Global.lean`) |
| $n = 7$ | **Proved** (311-sq distinct-pair + PS SOS) | **Proved** (`Degree7L2Global.lean`, settles open $n=7$) | Open-ball local min (proved) | **Proved** (`Degree7EqualModulusL2.lean`) | Open-ball local min (proved) |
| **All $n \ge 3$** | Local min for $p + 4k > \frac{n}{n-2}$ | Open-ball local min (`AllNWeightedL4.lean`) | Open-ball local min (`AllNPhaseTransition.lean`) | Tangential local min $\forall p > 0$ | Local threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ |

---

## Local vs. Global Phase-Transition Hierarchy

A central finding of this formalization is the **strict separation** between the exact **local** threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ (and weighted threshold $p_c(n, k) = \frac{n}{n-2} - 4k$) and the **global** unweighted threshold $p_{\mathrm{glob}}(n) := \inf\{p > 0 : \inf_{\deg P = n} \Phi_{n,p}(P) = 1\}$, together with the **sharp $p = 2$ degree transition** $p_{\mathrm{glob}}(5) > 2 \ge p_{\mathrm{glob}}(6)$:

| Degree $n$ | Local threshold $p_{\mathrm{loc}}(n) = \frac{n}{n-2}$ | Numerical global threshold $p_{\mathrm{glob}}(n)$ | Formally Verified Bounds |
| :--- | :---: | :---: | :--- |
| $n = 3$ | $3.000$ | $\approx 3.000$ | $3 \le p_{\mathrm{glob}}(3) \le 4$ ($L^2$ fails, $L^4$ proved globally) |
| $n = 4$ | $2.000$ | $\approx 2.31$ | $2 \le p_{\mathrm{glob}}(4) \le 4$ ($L^4$ proved globally) |
| $n = 5$ | $5/3 \approx 1.667$ | $\approx 2.106$ | **$5/3 < 2 < p_{\mathrm{glob}}(5) \le 4$** (strict local-vs.-global separation!) |
| $n = 6$ | $3/2 = 1.500$ | $\approx 1.975$ | **$3/2 \le p_{\mathrm{glob}}(6) \le 2$** (**global unweighted $L^2$ proved!**) |
| $n = 7$ | $7/5 = 1.400$ | $\approx 1.904$ | $7/5 \le p_{\mathrm{glob}}(7)$ ($F_7 \ge 0$, Dual Smale, and equal-modulus $L^2$ proved) |

---

## Formalized Modules & Headline Theorems (90 Audited Declarations)

### 1. All-$(n, p)$ Master Phase-Transition & Open-Ball Local Minimality (`DualSmaleLp/AllNPhaseTransition.lean`)
- `n_mul_quotient_one_add`, `n_mul_quotient_perturbation_exact`: Exact all-$n$ combinatorial shift identity and $\delta_j^2$ cancellation.
- `master_all_n_p_phase_transition`: Exact second-order limit for ALL $n \ge 3, p \in \mathbb{R}$ and centered $\delta$:
  $$\lim_{\varepsilon \to 0,\,\varepsilon \ne 0} \frac{\Phi_{n,p}(1 + \varepsilon \delta) - 1}{\varepsilon^2} = \frac{p}{2(n-1)}\left(\frac{(p-1)(n-2)-2}{n-2}\sum_k x_k^2 + \frac{n}{n-2}\sum_k y_k^2\right).$$
- `phase_transition_supercritical_ball`, `L2_dual_smale_strict_local_min_ball_all_n_ge_5`, `L4_dual_smale_strict_local_min_ball_all_n`: **Uniform multivariate open-ball strict local minimality** for all $p > \frac{n}{n-2}$.
- `phase_transition_subcritical_refutation`, `L1_dual_smale_fails_all_n`, `L2_dual_smale_fails_n3`, `equal_modulus_tangential_strict_local_min_all_n_p`.

### 2. All-$(n, p, k)$ Weighted Phase Transition & Pure-Polynomial Dual Smale for $n = 3, 4, 5$ (`DualSmaleLp/AllNWeightedL4.lean`)
- `master_all_n_p_k_weighted_phase_transition` & `weighted_phase_transition_supercritical_ball`: Exact linear threshold shift $p_c(n, k) = \frac{n}{n-2} - 4k$ with open-ball strict local minimality.
- `master_all_n_k_psi_phase_transition`, `psiWeighted_le_phiL4`, `psi_k_one_strict_local_min_all_n`: Proves the Cauchy-Schwarz lower bound $\Psi_{n,k}(w) \le \Phi_{n,4}(w)$ has radial curvature uniquely maximized at $k = 1$ for ALL $n \ge 3$, matching the exact 2nd-order Hessian of $\Phi_{n,4}$.
- `denomClearedQuotient_eq`, `phiWeighted_denom_clearing_ge_one_iff`, `classical_dual_smale_of_polyPhiWeighted_ge_one`: Exact all-$n$ denominator-clearing identity linking $\Phi^{(n-2)}_{n,2}(w) \ge 1$ to the Kayumov–Khammatova polynomial functional $F_n(P) = \frac{1}{n^2}H_n(w) \ge 0$.
- **Unconditional Pure-Polynomial SOS Proofs of $F_n \ge 0$ & Dual Smale ($n = 3, 4, 5$)** (new pure-SOS proofs of Kayumov–Khammatova 2026 with strict uniqueness):
  - `degree3_classical_dual_smale` ($n=3, k=1$): 1-term exact identity $6\|a-b\|^2 \ge 0$.
  - `degree4_classical_dual_smale` ($n=4, k=2$): 3-term pure integer degree-4 SOS.
  - `degree5_classical_dual_smale` ($n=5, k=3$): exact $S_4$-isotypic degree-6 rational SOS (8 strictly PD blocks).

### 3. Unconditional Global $F_6 \ge 0$ & Dual Smale for ALL Complex Sextics ($n = 6$) (`DualSmaleLp/Degree6L2Global.lean`)
- `H6_exact_sos`, `degree6_weighted_L2_global_poly`, `degree6_weighted_L2_global`, `degree6_dual_smale_global`, `degree6_dual_smale_global_polynomial`:
  Exact **zero-syzygy 36-square rational SOS** in the multisymmetric power sums $p_{a,b} = \sum_{k=0}^4 w_k^a \bar w_k^b$ settling the open $n = 6$ case of the Kayumov–Khammatova inequality $F_6(P) \ge 0$ (and its full probability-measure extension $\mathcal{H}_6(\mu) \ge 0$) with strict uniqueness of $P_{6,c}$.

### 4. Unconditional Global $F_7 \ge 0$ & Dual Smale for ALL Complex Septics ($n = 7$) (`DualSmaleLp/Degree7L2Global.lean`)
- `sixty_mul_pow_five_mul_seven_quotient`, `H7_exact_sos`, `degree7_weighted_L2_global_poly`, `degree7_weighted_L2_global`, `degree7_dual_smale_global`, `degree7_dual_smale_global_polynomial`:
  Exact **311-square rational SOS** (13 dense + 296 sparse single-index squares + 1 explicit 7-term symmetric distinct-pair square $\sum_{j \neq l} |T_7(w_j, w_l; q)|^2$ defeating the $n = 7$ continuous-measure obstruction + 1 uniqueness square), certified by pure kernel `rfl` reflection on a balanced binary tree (`N7MTree`, 339 monomials). Settles the open $n = 7$ case of Kayumov–Khammatova $F_7(P) \ge 0$ (leaving $n = 8$ as the sole undecided degree) and gives a new single-identity SOS proof of the Dual Smale Conjecture in degree $7$ (first proved analytically by Hinkkanen–Kayumov–Khammatova 2025).

### 5. Local-vs.-Global Threshold Separation at $(n = 5, p = 2)$ (`DualSmaleLp/Degree5L2Separation.lean`)
- `phiL2_w5Counterexample_eq`, `L2_dual_smale_global_fails_n5`, `local_vs_global_threshold_separation_n5`:
  Gaussian-integer witness $w = (8, 2 - i, 3, 2 + i)$ achieving $\Phi_{5,2}(P) = \frac{59407154573}{61152952320} \approx 0.97145 < 1$, proving $p_{\mathrm{loc}}(5) = \frac{5}{3} < 2 < p_{\mathrm{glob}}(5) \le 4$.

### 6. Unconditional Global Unweighted $L^4$ Theorems for Degrees $n = 3, 4, 5, 6$ (`Degree3L4Global.lean`, `Degree4L4Global.lean`, `Degree5L4Global.lean`, `Degree6L4Global.lean`)
- `degree3_L4_global_polynomial`: 3-square rational SOS for all complex cubics.
- `degree4_L4_global_polynomial`: $k=1$ Cauchy-Schwarz + AM-GM + $S_3$-symmetric 11-cyclic-square rational SOS.
- `degree5_L4_global_polynomial`: $k=1$ Cauchy-Schwarz + AM-GM + facial-reduced $S_4$-symmetric 3-block rational SOS.
- `G6_exact_sos`, `degree6_L4_global`, `degree6_L4_global_polynomial`: $k=1$ Cauchy-Schwarz + AM-GM + Quillen multiplier $S = \sum |w_j|^2$ + **669-square single-charge-sector $C_{4,2}$ $S_4$-isotypic rational SOS**, certified by pure kernel `rfl` reflection (`N6MTree`).

### 7. Unconditional Global Unweighted $L^2$ Theorem for ALL Complex Sextics ($n = 6$) (`DualSmaleLp/Degree6UnweightedL2Global.lean` & `DualSmaleLp/Degree6UnweightedL2/`)
- `degree6_unweighted_L2_global`, `degree6_unweighted_L2_global_polynomial`:
  Proves $\Phi_{6,2}(P) \ge 1$ for **every** complex sextic $P \in \mathbb{C}[z]$ ($P(0) = 0, P'(0) = 1$) with strict uniqueness of $P_{6,c}$, establishing $p_{\mathrm{glob}}(6) \le 2$ and the sharp degree transition $p_{\mathrm{glob}}(5) > 2 \ge p_{\mathrm{glob}}(6)$.
  - Critical-point inversion $\zeta_j = w_j^{-1}$ yields the common-denominator bidegree-$(5,5)$ form $U_6(\zeta)$ (non-SOS at bidegree $(5,5)$).
  - Lifting by the Quillen–Reznick multiplier $p_{1,1}(\zeta) = \sum_{j=0}^4 |\zeta_j|^2$ yields an exact bidegree-$(6,6)$ Hermitian SOS across **12 $S_5$-isotypic blocks** (sectors $(5,1), (4,2), (3,3)$ × irreps $(5), (4,1), (3,2), (3,1,1)$, total dimension **537**), certified via exact Cholesky–Gershgorin diagonal dominance, 58-bit Kronecker packing, generator-adjoint delta compression (`DeltaFast.lean`), and 35 micro-sharded row-subset contractions (`Q0Split.lean`) closing the exact 333-orbit integer identity.

### 8. Exact Equal-Modulus $L^2$ ($n = 3, \dots, 7$) & Degree-6 One-Variable Slice (`EqualModulusL2.lean`, `Degree6EqualModulusL2.lean`, `Degree7EqualModulusL2.lean`, `Degree6OneVarL2.lean`)
- Exact algebraic SOS proofs with strict uniqueness of $P_{n,c}$ whenever all critical points lie on a circle $|\zeta| = R > 0$ for $n = 3, 4, 5, 6, 7$ (21-square $\mathbb{Z}/5\mathbb{Z}$-graded SOS for $n=6$; 36-square $\mathbb{Z}/6\mathbb{Z}$-graded SOS for $n=7$).
- `degree6_oneVar_L2_global_polynomial`: Exact 20-square rational SOS proof of $\Phi_{6,2}(1,1,1,1,z) \ge 1$ over $\mathbb{C}\setminus\{0\}$.

---

## Build & Axiom Audit

```bash
cd lean
lake exe cache get
lake build DualSmaleLp
lake env lean check_axioms.lean
```

> **Memory & parallelism note**: Every individual module under `DualSmaleLp/Degree6UnweightedL2/` is sharded to run comfortably within `< 8 GB` peak RAM. See [`.github/workflows/ci.yml`](.github/workflows/ci.yml) for the 49-job, 5-stage parallel CI pipeline (~61 min end-to-end on standard `ubuntu-latest` runners).
