# Universal Convex Optimality of Discrete Hypercube ROF, Exponential-Tail Bourgain–Brezis Embeddings, and Plackett–Luce Hodge Routing

**Authors:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**Date:** December 2026  
**Full PDF:** [`main.pdf`](main.pdf) · **LaTeX Source:** [`main.tex`](main.tex)

---

## Abstract

We study capacitated divergence routing on the $n$-dimensional Boolean hypercube $Q_n = \{-1, 1\}^n$: given a demand $u : Q_n \to \mathbb{R}$ and uniform edge capacity $C \ge 0$, minimize $\mathbb{E}[\Psi(u - \operatorname{div}\phi)]$ over antisymmetric edge fields $\phi$ with $\|\phi\|_\infty \le C$. Every theorem in this paper is completely formalized in Lean 4 (`v4.33.1`) with zero external hypotheses and zero custom axioms (`[propext, Classical.choice, Quot.sound]`).

---

## 1. Conventions

On $Q_n = \{-1, 1\}^n$ with uniform measure $\mathbb{E}$:
- **Walsh–Fourier expansion & entropy:** $\chi_S(x) = \prod_{i \in S} x_i$, $\hat u(S) = \mathbb{E}[u\chi_S]$, $\operatorname{Var}(f) = \sum_{S \neq \emptyset} \hat f(S)^2$, $\eta(t) = -t\ln t$ ($\eta(0)=0$), $H(f) = \sum_S \eta(\hat f(S)^2)$, $H_{\neq\emptyset}(f) = \sum_{S \neq \emptyset} \eta(\hat f(S)^2)$.
- **Derivatives, influences, & total variation:** $D_i h(x) = \frac{1}{2}(h(x) - h(x^{\oplus i}))$, $I_i(h) = \mathbb{E}[(D_i h)^2]$, $I(h) = \sum_{i=1}^n I_i(h)$, $\mathrm{TV}(h) = \sum_{i=1}^n \mathbb{E}[|D_i h|]$. For Boolean $h : Q_n \to \{-1, 1\}$, $\mathrm{TV}(h) = I(h)$.
- **Antisymmetric edge fields & routing residual:** $K_C = \{\phi : [n] \times Q_n \to \mathbb{R} \mid \phi_i(x^{\oplus i}) = -\phi_i(x),\; |\phi_i(x)| \le C\}$, $(\operatorname{div}\phi)(x) = \sum_{i=1}^n \phi_i(x)$, and $\mathrm{OPT}(u; C) = \inf_{\phi \in K_C} \mathbb{E}[|u - \operatorname{div}\phi|]$. Discrete integration by parts gives $\mathbb{E}[h\operatorname{div}\phi] = \sum_i \mathbb{E}[(D_i h)\phi_i] \le C\,\mathrm{TV}(h)$.

---

## 2. Discrete Hypercube ROF, Universal Convex Optimality, and Exact Duality

### Theorem 2.1 (Existence, Uniqueness, KKT Saturation, & Pythagorean Identity)
For every $u : Q_n \to \mathbb{R}$ and $C \ge 0$, the quadratic minimizer set $\arg\min_{\phi \in K_C} \mathbb{E}[(u - \operatorname{div}\phi)^2]$ is nonempty and produces a unique residual $r^* = u - \operatorname{div}\phi^*$. Every minimizer $\phi^*$ satisfies:
1. **KKT edge saturation:** $D_i r^*(x) \neq 0 \implies \phi^*_i(x) = C\operatorname{sgn}(D_i r^*(x))$.
2. **Pythagorean identity:** $\mathbb{E}[(r^*)^2] + C\,\mathrm{TV}(r^*) = \mathbb{E}[r^* u]$.

*Proof sketch:* Compactness of $K_C$ yields existence; the parallelogram law yields uniqueness of $r^*$; single-edge perturbation $\phi^*_i(x) \mapsto \phi^*_i(x) \pm \varepsilon$ yields KKT saturation; discrete integration by parts yields the Pythagorean identity. (`boxL2_exists_unique_residual`.)

### Theorem 2.2 (Universal Convex Optimality of `BoxL2`)
Any `BoxL2` minimizer $\phi^* \in K_C$ simultaneously minimizes $\mathbb{E}[\Psi(u - \operatorname{div}\phi)]$ over $\phi \in K_C$ for **every** convex $\Psi : \mathbb{R} \to \mathbb{R}$.

*Proof sketch:* Define the nondecreasing right-secant subgradient $g(a) = \inf_{y > a} \frac{\Psi(y) - \Psi(a)}{y - a}$ (zero calculus). Setting $h = g \circ r^*$ gives $\mathbb{E}[\Psi(r)] - \mathbb{E}[\Psi(r^*)] \ge \sum_i \mathbb{E}[(D_i h)(\phi^*_i - \phi_i)]$. Monotonicity of $g$ aligns the sign of $D_i h$ with $D_i r^*$, where KKT saturation makes every summand nonnegative. (`boxL2_universal_convex_opt`.)

### Theorem 2.3 (Exact Duality and Boolean Threshold Attainment)
For all $u : Q_n \to \mathbb{R}$ and $C \ge 0$,
$$\mathrm{OPT}(u; C) \;=\; \sup_{|h| \le 1}\bigl(\mathbb{E}[u h] - C\,\mathrm{TV}(h)\bigr) \;=\; \sup_{h : Q_n \to \{-1, 1\}}\bigl(\mathbb{E}[u h] - C\,I(h)\bigr),$$
attained by the explicit Boolean threshold $h_+(x) = \mathbf{1}_{r^*(x) \ge 0} - \mathbf{1}_{r^*(x) < 0}$. (`optBB_eq_dual_max`.)

### Theorem 2.4 (Exact Conjunction-Gate Residual Formula)
For $k \ge 1$, $E \in Q_k$, $g : Q_m \to \mathbb{R}$, $U(z, y) = \mathbf{1}_{z = E} g(y)$ on $Q_{k+m}$, unique `BoxL2` residual $r$ of $g$ at capacity $C$, $t = kC$, $a = \mathbb{E}[(r - t)_+]$, $b = \mathbb{E}[(-r - t)_+]$, and $m_g = \mathbb{E}[g]$:
$$\mathrm{OPT}(U; C) \;=\; 2^{-k}\bigl(a + b + |m_g - a + b|\bigr).$$

*Proof sketch:* Upper bound routes clipped $h = \mathrm{clip}_t(r)$ equally through the $k$ gate edges out of face $E$ and dissipates $h/k$ via a martingale-exposure field on the $k$ neighbor faces. Lower bound decomposes $\mathbb{E}[|R|] = P + N$ with $P - N = 2^{-k} m_g$ and applies Theorem 2.2 on face $E$ to the convex hinge losses $(s - t)_+$ and $(-s - t)_+$. (`conjunction_gate_opt_formula`.)

### Theorem 2.5 (Uniform Fourier-Ball Routing Equivalence to FEI)
Full Fourier entropy–influence ($\exists A > 0, \forall f\text{ Boolean},\; H(f) \le A\,I(f)$) is equivalent to uniform Fourier-ball routing: $\exists C, K > 0$ such that every mean-zero $u : Q_n \to \mathbb{R}$ with $\|\hat u\|_\infty \le \lambda \in (0, 1]$ satisfies $\mathrm{OPT}(u; C) \le K\,\mathbb{E}[u^2] / \ln(e/\lambda^2)$ (quantitatively $A \mapsto (1 + A/2, 1)$ and $(C, K) \mapsto 4CK$ via tensor powers $f^{\otimes m}$ and Chebyshev concentration on typical spectral sets). (`fourier_ball_opt_iff_full_FEI`.)

---

## 3. $\psi_1$-Orlicz Bourgain–Brezis Embedding, Physical-Tail Routing, and Spectral-$\ell^1$ Entropy

### Theorem 3.1 (Exact $\psi_1$-Orlicz Bourgain–Brezis Embedding)
If $\mathbb{E}[u] = 0$, $\sigma > 0$, and $\mathbb{E}[e^{|u|/\sigma}] \le 2$, then $\mathrm{OPT}(u; (2\ln 2)\sigma) = 0$; equivalently, there exists $\phi \in K_{(2\ln 2)\sigma}$ with $\operatorname{div}\phi = u$ everywhere on $Q_n$.

*Proof sketch:* Let $h$ be a Boolean dual maximizer with minority set $E \in \{\{h = 1\}, \{h = -1\}\}$ of measure $q \le 1/2$. Zero mean gives $\mathbb{E}[uh] \le 2\mathbb{E}[|u|\mathbf{1}_E]$. Conditioning Jensen on $\exp(|u|/\sigma)$ over $E$ yields $\mathbb{E}[|u|\mathbf{1}_E] \le \sigma q\ln(2/q) \le 2\sigma\eta(q)$, while Gross's edge isoperimetry gives $2\eta(q) \le (\ln 2)I(h)$. (`orlicz_psi1_optBB_zero`.)

### Theorem 3.2 (Physical-Tail Routing Bound)
For every mean-zero $u : Q_n \to \mathbb{R}$ and $C \ge 0$, $\mathrm{OPT}(u; C) \le 2\,\mathbb{E}[(|u| - C)_+]$ (via the martingale-exposure field on $\mathrm{clip}_C(u)$). (`optBB_le_two_physical_tail`.)

### Theorem 3.3 (Sharp Uniform Spectral-$\ell^1$ FEI)
For every Boolean $f : Q_n \to \{-1, 1\}$ (uniformly down to $I(f) \to 0$),
$$H_{\neq\emptyset}(f) \;\le\; \bigl(2\ln\|\hat f\|_1 + 4\ln 2\bigr)\,I(f), \qquad
H(f) \;\le\; \bigl(2\ln\|\hat f\|_1 + 4\ln 2 + 1\bigr)\,I(f).$$
(`fourier_l1_sharp_FEI`, `fourier_l1_sharp_full_FEI`.)

---

## 4. Plackett–Luce Weighted Hodge and the Exact Addressing $\Omega(\sqrt{r})$ Barrier

### Theorem 4.1 (Exact Plackett–Luce Representation & $L^\infty$ Contractions)
For any $w \in \mathbb{R}_{>0}^n$ and $u : Q_n \to \mathbb{R}$, the $w$-weighted Hodge preimage $\phi^{(w)}_i(x) = \sum_{S \ni i} \frac{w_i}{\sum_{j\in S} w_j}\hat u(S)\chi_S(x)$ equals the exact finite Plackett–Luce permutation expectation
$$\phi^{(w)}_i(x) \;=\; \sum_{\tau \in S_n} \mathrm{PL}_w(\tau)\,\phi^{(\tau)}_i(x).$$
If $\mathbb{E}[u] = 0$, then $\operatorname{div}\phi^{(w)} = u$ and $|\phi^{(w)}_i(x)| \le \min\bigl((\max u - \min u)/2,\; \max_y |D_i u(y)|\bigr)$ for all $i, x$. (`plackett_luce_hodge_eq_expect`, `plackett_luce_hodge_bound`.)

### Theorem 4.2 (Exact Addressing Global $L^\infty$-Minimax Field)
On $Q_{r + 2^r} = Q_r \times Q_{2^r}$ with demand $u_r(z, y) = A y_z$ ($A \ge 0$), the explicit radius-1 field $\phi^*_j(z, y) = \frac{A}{r+2}(y_z - y_{z^{\oplus j}})$ and $\phi^*_a(z, y) = \frac{A}{r+2}(2\mathbf{1}_{z=a} + \mathbf{1}_{d_H(z,a)=1})y_a$ satisfies $\operatorname{div}\phi^* = u_r$ and $\|\phi^*\|_\infty \le \frac{2A}{r+2}$, while testing $h(z, y) = y_z$ yields $\mathrm{OPT}(u_r; C) \ge A - C\frac{r+2}{2}$, proving $\frac{2A}{r+2}$ is the exact global $L^\infty$ optimum. (`addressing_exact_linf_field`.)

### Theorem 4.3 (Unconditional $\Omega(\sqrt{r})$ Positive-Weight Hodge Barrier)
For every $r \ge 1$, $A > 0$, and **every** strictly positive weight vector $w \in \mathbb{R}_{>0}^{r + 2^r}$ (without any symmetry assumption), there exist $i$ and $x$ such that
$$\bigl|\phi^{(w)}_i(x)\bigr| \;\ge\; \frac{A}{2\bigl(1 + \sqrt{r/2}\bigr)}.$$

*Proof sketch:* Put $\bar w = \frac{1}{r}\sum_j w^{(z)}_j$, $j^* = \arg\max_j w^{(z)}_j$, and $x_a = \bar w / w^{(y)}_a$. Evaluating coordinate $j^*$ on dictator $y^*_a = a_{j^*}$ averaged over $\{z_{j^*} = +1\}$ gives $M_1 \ge \frac{A}{2^r}\sum_a \frac{x_a}{1 + x_a}$. Evaluating data coordinate $a$ at $(a, (+1,\dots,+1))$ and applying tangent-line convexity of $t \mapsto c/(c+t)$ gives $M_2 \ge \frac{A}{2^r}\sum_a \frac{1}{1 + (r/2)x_a}$. Combining via $\frac{x}{1+x} + \frac{1}{1+(r/2)x} \ge \frac{1}{1 + \sqrt{r/2}}$ yields $\max(M_1, M_2) \ge \frac{A}{2(1+\sqrt{r/2})}$. (`addressing_pos_hodge_sqrt_gap`.)

---

## 5. Optimal $\ell^q$-Kraft Counting, $L^p$-Kraft Entropy, and Weighted Hodge $L^2$-Minimax

For $p \in [1, 2)$, set $r_* = \frac{p}{2-p}$, $A_p = \frac{2}{2-p}\bigl(\frac{p}{e(2-p)}\bigr)^{p/2}$, $a_p = \frac{3}{2} A_p$, and $L_v(S) = \sum_{i \in S} v_i^{-1}$.

### Theorem 5.1 (Weighted Subset Counting & Finite Abel Exponential Sum)
For any $v \in \mathbb{R}_{>0}^n$ with $\sum_i v_i^{r_*} \le 1$:
1. $\#\{S \neq \emptyset : L_v(S) \le L\} \le \exp(A_p L^{p/2})$ for all $L \ge 1$. (`kraft_level_counting_bound`.)
2. $\sum_{S \neq \emptyset} \exp(-a_p L_v(S)^{p/2}) \le 3 e^{-A_p/2}$ (via finite Abel summation and $1 - z^3 \le 3(1-z)$). (`kraft_weighted_exp_sum`.)

### Theorem 5.2 (Zero-Hypercontractivity $L^p$-Kraft Entropy Bounds)
With $C_p = (3 A_p)^{2/p} + 3 e^{1 - A_p/2}(4/(pe))^{2/p}$:
1. For all real $f : Q_n \to \mathbb{R}$, $\sum_{S \neq \emptyset} \hat f(S)^2 (\ln(e\operatorname{Var}(f)/\hat f(S)^2))^{2/p} \le C_p (\sum_i I_i(f)^{p/2})^{2/p}$. (`lp_kraft_fei_bound`.)
2. For all Boolean $f$, the unnormalized $\ln(e/\hat f(S)^2)$ form holds with explicit constant $C_{\mathrm{Bool}}(p) = 2^{\frac{2}{p}-1}(C_p + 2^{\frac{2}{p}-1}(2\ln 2 + 1)^{2/p})$ (sharp on $\mathrm{AND}_n$). (`lp_kraft_fei_bound_boolean`.)
3. For $\varepsilon \in (0, 1/2]$, $H_{\neq\emptyset}(f) \le C_{\mathrm{Bool}}(2-2\varepsilon)^{1-\varepsilon}\operatorname{Var}(f)^\varepsilon \sum_i I_i(f)^{1-\varepsilon}$. (`lp_kraft_fei_holder_cor`.)

### Theorem 5.3 (Weighted Hodge $L^2$-Minimax Routing Family)
For any $v \in \mathbb{R}_{>0}^n$ with $\sum_i v_i^{r_*} \le 1$ and $\hat u(S)^2 \le \beta$ ($\beta > 0$):
$$\sum_{i=1}^n v_i\,\mathbb{E}\bigl[\bigl(\phi^{(1/v)}_i\bigr)^2\bigr] \;\le\; \left(\frac{3}{2} A_p\right)^{2/p} \sum_{S \neq \emptyset} \frac{\hat u(S)^2}{(\ln(e\beta/\hat u(S)^2))^{2/p}} + 3 e^{1 - A_p/2}\beta.$$
At $p = 1$ ($r_* = 1$, $A_1 = 2/\sqrt{e}$), this specializes to leading constant $9/e$ and tail $3 e^{1 - 1/\sqrt{e}}\beta$. (`hodge_kraft_family_bound`, `hodge_quad_minimax_bound`.)

---

## 6. Lean 4 Verification & Reproducibility

All 20 theorems are formalized across `Standalone/BourgainBrezisROFDuality.lean` (`2,766` lines) and `Standalone/OptimalKraftMinimaxRouting.lean` (`2,538` lines), importing only the bundled `Standalone/GrossLSICut.lean` (`3,277` lines) and Mathlib (`v4.33.1`), with `0` `sorry`, `0` external hypotheses, and `0` custom axioms. Run `python3 scripts/verify_constants.py` for deterministic numerical checks and `./scripts/verify.sh` to build and audit the Lean modules.
