# Universal Convex Optimality of Discrete Hypercube ROF, Exponential-Tail Bourgain–Brezis Embeddings, and Plackett–Luce Hodge Routing

Self-contained Lean 4 formalization (**zero external hypotheses**, **zero custom axioms**) and deterministic zero-dependency Python 3 verification suite for capacitated divergence routing on the Boolean hypercube $Q_n = \{-1, 1\}^n$.

**Paper:** [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Agent-Readable Markdown](paper/PAPER.md)  
**Authorship:** Gemini Neon (xhigh) and Alex (asystemoffields)  
**License:** MIT ([LICENSE](LICENSE))  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`)

---

## Main Results (100% Unconditional in Lean 4)

1. **Unique `BoxL2` ROF Residual & Universal Convex Optimality (`BourgainBrezisROFDuality.lean`):** Minimizing $\mathbb{E}[(u - \operatorname{div}\phi)^2]$ over capacity-$C$ antisymmetric edge fields $\phi \in K_C$ yields a unique residual $r^*$ satisfying KKT edge saturation ($D_i r^*(x) \neq 0 \implies \phi^*_i(x) = C\operatorname{sgn}(D_i r^*(x))$), the Pythagorean identity $\mathbb{E}[(r^*)^2] + C\,\mathrm{TV}(r^*) = \mathbb{E}[r^* u]$, and simultaneous optimality $\mathbb{E}[\Psi(u - \operatorname{div}\phi^*)] \le \mathbb{E}[\Psi(u - \operatorname{div}\phi)]$ for **every** convex $\Psi : \mathbb{R} \to \mathbb{R}$.
2. **Exact Boolean Threshold Duality, Conjunction Gates, & Fourier-Ball Equivalence (`BourgainBrezisROFDuality.lean`):**
   $$\mathrm{OPT}(u; C) \;=\; \sup_{|h| \le 1}\bigl(\mathbb{E}[uh] - C\,\mathrm{TV}(h)\bigr) \;=\; \sup_{h\text{ Boolean}}\bigl(\mathbb{E}[uh] - C\,I(h)\bigr),$$
   attained by $h_+(x) = \mathbf{1}_{r^*(x) \ge 0} - \mathbf{1}_{r^*(x) < 0}$. Consequences include the exact conjunction-gate formula $\mathrm{OPT}(\mathbf{1}_E g; C) = 2^{-k}(a + b + |m_g - a + b|)$ and an exact equivalence between Full FEI ($H(f) \le A\,I(f)$) and uniform Fourier-ball routing $\mathrm{OPT}(u; C) \le K\,\mathbb{E}[u^2]/\ln(e/\lambda^2)$.
3. **Exact $\psi_1$-Orlicz Bourgain–Brezis Embedding, Physical-Tail Routing, & Spectral-$\ell^1$ FEI:**
   - Every mean-zero $u : Q_n \to \mathbb{R}$ with $\mathbb{E}[e^{|u|/\sigma}] \le 2$ satisfies $\mathrm{OPT}(u; (2\ln 2)\sigma) = 0$.
   - Every mean-zero $u$ and $C \ge 0$ satisfy $\mathrm{OPT}(u; C) \le 2\,\mathbb{E}[(|u| - C)_+]$.
   - Every Boolean $f$ satisfies $H_{\neq\emptyset}(f) \le (2\ln\|\hat f\|_1 + 4\ln 2)I(f)$ and $H(f) \le (2\ln\|\hat f\|_1 + 4\ln 2 + 1)I(f)$ uniformly down to $I(f) \to 0$.
4. **Plackett–Luce Weighted Hodge Representation & Addressing $\Omega(\sqrt{r})$ Barrier:** Every positive-weight Hodge preimage equals the exact finite Plackett–Luce permutation expectation $\phi^{(w)} = \sum_{\tau \in S_n} \mathrm{PL}_w(\tau)\phi^{(\tau)}$, obeying pointwise $L^\infty$ contractions by $\min((\max u - \min u)/2, \max_y |D_i u(y)|)$. On the Addressing demand $u_r(z, y) = A y_z$ on $Q_{r + 2^r}$, an explicit radius-1 field achieves the exact global $L^\infty$ optimum $\frac{2A}{r+2}$, whereas **every** positive-weight Hodge field obeys $\|\phi^{(w)}\|_\infty \ge \frac{A}{2(1 + \sqrt{r/2})}$ (without any symmetry assumption).
5. **Zero-Hypercontractivity $\ell^q$-Kraft Counting, $L^p$-Kraft FEI, & $9/e$ Weighted Hodge $L^2$-Minimax (`OptimalKraftMinimaxRouting.lean`):** Elementary Chernoff subset counting and finite Abel summation yield sharp scale-invariant $L^p$-Kraft entropy inequalities ($p \in [1, 2)$, sharp on $\mathrm{AND}_n$) and weighted Hodge $L^2$-energy bounds with exact leading constant $9/e$ at $p = 1$.

---

## Theorem-to-Lean Index

Primary modules: `5,304` lines across 2 files (plus `3,277` lines in the bundled foundation `Standalone/GrossLSICut.lean`, `8,581` lines total), **0 external hypotheses**, `0` `sorry`, `0` custom `axiom` declarations, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### [`Standalone/BourgainBrezisROFDuality.lean`](Standalone/BourgainBrezisROFDuality.lean) (`2,766` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Unique `BoxL2` residual, KKT saturation, Pythagorean identity | `Standalone.BourgainBrezisROFDuality.boxL2_exists_unique_residual` | [`BourgainBrezisROFDuality.lean#L357`](Standalone/BourgainBrezisROFDuality.lean#L357) |
| Universal convex optimality across all convex $\Psi$ | `Standalone.BourgainBrezisROFDuality.boxL2_universal_convex_opt` | [`BourgainBrezisROFDuality.lean#L456`](Standalone/BourgainBrezisROFDuality.lean#L456) |
| Exact duality & Boolean threshold attainment | `Standalone.BourgainBrezisROFDuality.optBB_eq_dual_max` | [`BourgainBrezisROFDuality.lean#L556`](Standalone/BourgainBrezisROFDuality.lean#L556) |
| Exact conjunction-gate residual formula | `Standalone.BourgainBrezisROFDuality.conjunction_gate_opt_formula` | [`BourgainBrezisROFDuality.lean#L848`](Standalone/BourgainBrezisROFDuality.lean#L848) |
| Uniform Fourier-ball routing $\iff$ Full FEI | `Standalone.BourgainBrezisROFDuality.fourier_ball_opt_iff_full_FEI` | [`BourgainBrezisROFDuality.lean#L1284`](Standalone/BourgainBrezisROFDuality.lean#L1284) |
| Exact $\psi_1$-Orlicz Bourgain–Brezis zero-gap embedding | `Standalone.BourgainBrezisROFDuality.orlicz_psi1_optBB_zero` | [`BourgainBrezisROFDuality.lean#L1959`](Standalone/BourgainBrezisROFDuality.lean#L1959) |
| Sharp uniform spectral-$\ell^1$ FEI ($H_{\neq\emptyset}$) | `Standalone.BourgainBrezisROFDuality.fourier_l1_sharp_FEI` | [`BourgainBrezisROFDuality.lean#L2149`](Standalone/BourgainBrezisROFDuality.lean#L2149) |
| Sharp uniform spectral-$\ell^1$ Full FEI ($H$) | `Standalone.BourgainBrezisROFDuality.fourier_l1_sharp_full_FEI` | [`BourgainBrezisROFDuality.lean#L2218`](Standalone/BourgainBrezisROFDuality.lean#L2218) |
| Exact Plackett–Luce weighted Hodge identity | `Standalone.BourgainBrezisROFDuality.plackett_luce_hodge_eq_expect` | [`BourgainBrezisROFDuality.lean#L2658`](Standalone/BourgainBrezisROFDuality.lean#L2658) |
| Weighted Hodge $L^\infty$ oscillation & derivative contractions | `Standalone.BourgainBrezisROFDuality.plackett_luce_hodge_bound` | [`BourgainBrezisROFDuality.lean#L2684`](Standalone/BourgainBrezisROFDuality.lean#L2684) |

### [`Standalone/OptimalKraftMinimaxRouting.lean`](Standalone/OptimalKraftMinimaxRouting.lean) (`2,538` lines)

| Result | Lean 4 Declaration | Location |
|---|---|---|
| Optimal $\ell^q$-Kraft subset counting bound | `Standalone.OptimalKraftMinimaxRouting.kraft_level_counting_bound` | [`OptimalKraftMinimaxRouting.lean#L97`](Standalone/OptimalKraftMinimaxRouting.lean#L97) |
| Finite Abel weighted exponential sum | `Standalone.OptimalKraftMinimaxRouting.kraft_weighted_exp_sum` | [`OptimalKraftMinimaxRouting.lean#L269`](Standalone/OptimalKraftMinimaxRouting.lean#L269) |
| Scale-invariant $L^p$-Kraft entropy bound (all real $f$) | `Standalone.OptimalKraftMinimaxRouting.lp_kraft_fei_bound` | [`OptimalKraftMinimaxRouting.lean#L557`](Standalone/OptimalKraftMinimaxRouting.lean#L557) |
| Boolean unnormalized $L^p$-Kraft entropy bound | `Standalone.OptimalKraftMinimaxRouting.lp_kraft_fei_bound_boolean` | [`OptimalKraftMinimaxRouting.lean#L1019`](Standalone/OptimalKraftMinimaxRouting.lean#L1019) |
| $L^p$-Kraft entropy Hölder corollary | `Standalone.OptimalKraftMinimaxRouting.lp_kraft_fei_holder_cor` | [`OptimalKraftMinimaxRouting.lean#L1160`](Standalone/OptimalKraftMinimaxRouting.lean#L1160) |
| Weighted Hodge $L^2$-minimax family ($p \in [1, 2)$) | `Standalone.OptimalKraftMinimaxRouting.hodge_kraft_family_bound` | [`OptimalKraftMinimaxRouting.lean#L1478`](Standalone/OptimalKraftMinimaxRouting.lean#L1478) |
| Quadratic-log Hodge minimax ($p = 1$, constant $9/e$) | `Standalone.OptimalKraftMinimaxRouting.hodge_quad_minimax_bound` | [`OptimalKraftMinimaxRouting.lean#L1575`](Standalone/OptimalKraftMinimaxRouting.lean#L1575) |
| Physical-tail capacitated routing bound | `Standalone.OptimalKraftMinimaxRouting.optBB_le_two_physical_tail` | [`OptimalKraftMinimaxRouting.lean#L1610`](Standalone/OptimalKraftMinimaxRouting.lean#L1610) |
| Addressing exact global $L^\infty$-minimax field ($2A/(r+2)$) | `Standalone.OptimalKraftMinimaxRouting.addressing_exact_linf_field` | [`OptimalKraftMinimaxRouting.lean#L1806`](Standalone/OptimalKraftMinimaxRouting.lean#L1806) |
| Unconditional $\Omega(\sqrt{r})$ positive-weight Hodge barrier | `Standalone.OptimalKraftMinimaxRouting.addressing_pos_hodge_sqrt_gap` | [`OptimalKraftMinimaxRouting.lean#L2119`](Standalone/OptimalKraftMinimaxRouting.lean#L2119) |

Bundled local dependency in `Standalone/`: `GrossLSICut.lean` (`3,277` lines, providing Gross's log-Sobolev inequality and hypercube edge isoperimetry `hypercube_edge_isoperimetry`).

---

## Verification & Reproduction

```bash
lake exe cache get
lake build
./scripts/verify.sh
python3 scripts/verify_constants.py
```

### Workflow Note

The proofs, Lean 4 formalizations, and companion scripts in this repository were developed more or less autonomously by Gemini Neon and Carbon in Antigravity, then verified in Lean 4 (`v4.33.1`). This is my attempt to orchestrate their presentation thoughtfully.
