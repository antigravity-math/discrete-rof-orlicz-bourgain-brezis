import Standalone.GrossLSICut
import Standalone.BourgainBrezisROFDuality

/-!
# Optimal `ℓ^q`-Kraft Minimax Routing, `L^p`-Kraft FEI, Physical-Tail Routing,
  and Exact `L^∞` vs `Ω(√r)` Positive-Hodge Barrier on Addressing
  (Self-Contained Kraft Minimax Routing, Physical-Tail Bounds, and Addressing Barrier)

This file is 100% self-contained inside `Standalone/`, importing ONLY `Standalone.GrossLSICut`
and `Standalone.BourgainBrezisROFDuality`, with **0 external hypotheses**, **0 custom axioms**,
and strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

Main verified theorems:
1. **Part I — Optimal `ℓ^q`-Kraft Counting, `L^p`-Kraft FEI, & Quadratic-Log Hodge Minimax:**
   - `kraft_level_counting_bound`: for `p ∈ [1, 2)`, `r_* = p / (2 - p)`,
     `A_p = (2 / (2 - p)) * (p / (e * (2 - p))) ^ (p / 2)`, positive `v` with `∑ v_i^{r_*} ≤ 1`,
     and `L ≥ 1`: `#{S ≠ ∅ : L_v(S) ≤ L} ≤ exp(A_p * L^{p/2})`.
   - `kraft_weighted_exp_sum`: for `a_p = (3 / 2) * A_p`,
     `∑_{S ≠ ∅} exp(-a_p * L_v(S)^{p/2}) ≤ 3 * exp(-A_p / 2)` (exact finite Abel summation +
     `3(1 - z) - (1 - z^3) = (1 - z)^2(2 + z) ≥ 0`, zero measure theory!).
   - `lp_kraft_fei_bound` & `lp_kraft_fei_bound_boolean`: zero-hypercontractivity `L^p`-Kraft FEI
     (exact scale-invariant `log(e * Var(f) / f̂(S)^2)` form for all real `f`, and unnormalized
     `log(e / f̂(S)^2)` form for all Boolean `f` via `hypercube_edge_isoperimetry`!).
   - `lp_kraft_fei_holder_cor`: `H_{≠∅}` Hölder corollary (`ε ∈ (0, 1/2]`) for both general `f`
     (normalized / `Var = 1`) and all Boolean `f`.
   - `hodge_kraft_family_bound` & `hodge_quad_minimax_bound`: exact `L²`-energy routing bound for
     `weightedHodge (fun j => 1 / v j) u` .
2. **Part II — Physical-Tail Routing Bound :**
   - `optBB_le_two_physical_tail`: `optBB u C ≤ 2 * 𝔼[max 0 (|u| - C)]` for all mean-zero `u`
     and `C ≥ 0`.
3. **Part III — Exact `L^∞`-Minimax Field vs `Ω(√r)` Positive-Hodge Barrier on `Addressing` :**
   - `addressing_exact_linf_field`: explicit signed-weight radius-1 edge field `φ*` with
     `edgeDiv φ* = addrDemand r A`, `CapBounded (2 * A / (r + 2)) φ*`, `optBB = 0`, AND matching
     dual lower bound proving `2 * A / (r + 2)` is the exact global `L^∞`-minimax optimum.
   - `addressing_pos_hodge_sqrt_gap`: for EVERY `r ≥ 1`, `A > 0`, and EVERY positive weight
     vector `w : Fin (r + 2^r) → ℝ`, `∃ i x, |weightedHodge w (addrDemand r A) i x| ≥ A / (2 * (1 + √(r / 2)))`.
-/

namespace Standalone.OptimalKraftMinimaxRouting

open Finset BigOperators Real Standalone.GrossLSICut Standalone.BourgainBrezisROFDuality
open scoped Classical

/-! ## Part I. Optimal `ℓ^q`-Kraft Counting, `L^p`-Kraft FEI, & Quadratic-Log Hodge Minimax -/

/-- Inverse-weight length functional `L_v(S) = ∑_{i ∈ S} 1 / v_i`. -/
noncomputable def kraftLen {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, 1 / v i

/-- Exponent `r_*(p) = p / (2 - p)` for `p ∈ [1, 2)`. -/
noncomputable def kraftRStar (p : ℝ) : ℝ := p / (2 - p)

/-- Optimal Kraft counting constant `A_p = (2 / (2 - p)) * (p / (e * (2 - p))) ^ (p / 2)`. -/
noncomputable def kraftAp (p : ℝ) : ℝ :=
  (2 / (2 - p)) * (p / (Real.exp 1 * (2 - p))) ^ (p / 2)

/-- Elementary inequality: for all `x > 0` and `r > 0`, `exp(-x) ≤ (r / e)^r * x^(-r)`. -/
lemma exp_neg_le_rpow_neg {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.exp (-x) ≤ (r / Real.exp 1) ^ r * x ^ (-r) := by
  have hlog : Real.log (x / r) ≤ x / r - 1 := Real.log_le_sub_one_of_pos (div_pos hx hr)
  have hmul : Real.log (x / r) * r ≤ x - r := by
    have h1 := mul_le_mul_of_nonneg_right hlog hr.le
    have h2 : (x / r - 1) * r = x - r := by field_simp [hr.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hmul
  rw [← Real.rpow_def_of_pos (div_pos hx hr), Real.exp_sub,
    Real.div_rpow hx.le hr.le] at hexp
  have he_r : Real.exp r = (Real.exp 1) ^ r := by
    rw [← Real.exp_mul, one_mul]
  rw [he_r] at hexp
  have hx_r_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx r
  have hr_r_pos : 0 < r ^ r := Real.rpow_pos_of_pos hr r
  have he_r_pos : 0 < (Real.exp 1) ^ r := Real.rpow_pos_of_pos (Real.exp_pos 1) r
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, Real.div_rpow hr.le (Real.exp_pos 1).le, Real.rpow_neg hx.le]
  rw [div_le_div_iff₀ hr_r_pos he_r_pos] at hexp
  have h1 : (Real.exp x)⁻¹ * (Real.exp x * (Real.exp 1) ^ r * x ^ r) ≤
      (r ^ r / (Real.exp 1) ^ r * (x ^ r)⁻¹) * (Real.exp x * (Real.exp 1) ^ r * x ^ r) := by
    have hlhs : (Real.exp x)⁻¹ * (Real.exp x * (Real.exp 1) ^ r * x ^ r) = x ^ r * (Real.exp 1) ^ r := by
      field_simp [hexp_pos.ne']
    have hrhs : (r ^ r / (Real.exp 1) ^ r * (x ^ r)⁻¹) * (Real.exp x * (Real.exp 1) ^ r * x ^ r) =
        Real.exp x * r ^ r := by
      field_simp [he_r_pos.ne', hx_r_pos.ne']
    linarith
  exact le_of_mul_le_mul_right h1 (by positivity)

/-- Subset-product expansion `∏ i : Fin n, (1 + f i) = ∑ S : Finset (Fin n), ∏ i ∈ S, f i`. -/
lemma prod_one_add_fin {n : ℕ} (f : Fin n → ℝ) :
    ∏ i : Fin n, (1 + f i) = ∑ S : Finset (Fin n), ∏ i ∈ S, f i := by
  have h := Finset.prod_one_add (s := (univ : Finset (Fin n))) (f := f)
  simpa [Finset.powerset_univ] using h

/-- **Weighted Subset Counting Bound (`kraft_level_counting_bound`):**
    For `p ∈ [1, 2)`, `r_* = p / (2 - p)`, `A_p = (2 / (2 - p)) * (p / (e * (2 - p))) ^ (p / 2)`,
    positive `v : Fin n → ℝ` with `∑ i, (v i) ^ r_* ≤ 1`, and `L ≥ 1`:
    `#{S ≠ ∅ : L_v(S) ≤ L} ≤ exp(A_p * L ^ (p / 2))`. -/
theorem kraft_level_counting_bound {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {v : Fin n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_sum : ∑ i : Fin n, (v i) ^ kraftRStar p ≤ 1)
    {L : ℝ} (hL : 1 ≤ L) :
    (((univ : Finset (Finset (Fin n))).filter (fun S => S ≠ ∅ ∧ kraftLen v S ≤ L)).card : ℝ) ≤
      Real.exp (kraftAp p * L ^ (p / 2)) := by
  have hp_pos : 0 < p := by linarith
  have h2mp_pos : 0 < 2 - p := by linarith
  have hL_pos : 0 < L := by linarith
  set r := kraftRStar p
  have hr_ge1 : 1 ≤ r := by
    dsimp [r, kraftRStar]; rw [one_le_div h2mp_pos]; linarith
  have hr_pos : 0 < r := by linarith
  -- Choose optimal λ = r * exp(-p/2) * L^(-(2 - p)/2) > 0
  set lam : ℝ := r * Real.exp (-p / 2) * L ^ (-(2 - p) / 2)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  -- Step 1: exp(-lam * L) * card ≤ ∑_{S} exp(-lam * L_v S)
  set F := (univ : Finset (Finset (Fin n))).filter (fun S => S ≠ ∅ ∧ kraftLen v S ≤ L)
  have hstep1 : Real.exp (-lam * L) * (F.card : ℝ) ≤
      ∑ S : Finset (Fin n), Real.exp (-lam * kraftLen v S) := by
    calc Real.exp (-lam * L) * (F.card : ℝ)
        = ∑ _S ∈ F, Real.exp (-lam * L) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ F, Real.exp (-lam * kraftLen v S) := by
          refine sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
          have hle : kraftLen v S ≤ L := (mem_filter.mp hS).2.2
          nlinarith
      _ ≤ ∑ S : Finset (Fin n), Real.exp (-lam * kraftLen v S) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => (Real.exp_pos _).le
  -- Step 2: ∑_S exp(-lam * L_v S) = ∏_i (1 + exp(-lam / v i)) ≤ exp(∑_i exp(-lam / v i))
  have hstep2 : ∑ S : Finset (Fin n), Real.exp (-lam * kraftLen v S) ≤
      Real.exp (∑ i : Fin n, Real.exp (-lam / v i)) := by
    have hprod : ∑ S : Finset (Fin n), Real.exp (-lam * kraftLen v S) =
        ∏ i : Fin n, (1 + Real.exp (-lam / v i)) := by
      rw [prod_one_add_fin]
      refine sum_congr rfl fun S _ => ?_
      rw [← Real.exp_sum]; unfold kraftLen; rw [Finset.mul_sum]
      congr 1; refine sum_congr rfl fun i _ => by ring
    rw [hprod, Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by
      linarith [Real.add_one_le_exp (Real.exp (-lam / v i))]
  -- Step 3: ∑_i exp(-lam / v i) ≤ (r / (e * lam))^r * ∑_i v_i^r ≤ (r / (e * lam))^r
  have hstep3 : ∑ i : Fin n, Real.exp (-lam / v i) ≤ (r / (Real.exp 1 * lam)) ^ r := by
    have hpt : ∀ i : Fin n, Real.exp (-lam / v i) ≤ (r / (Real.exp 1 * lam)) ^ r * (v i) ^ r := by
      intro i
      have h1 := exp_neg_le_rpow_neg (div_pos hlam_pos (hv_pos i)) hr_pos
      have hneg : -(lam / v i) = -lam / v i := by ring
      rw [hneg] at h1
      refine le_trans h1 (le_of_eq ?_)
      rw [Real.div_rpow hlam_pos.le (hv_pos i).le, Real.rpow_neg hlam_pos.le, Real.rpow_neg (hv_pos i).le,
        Real.div_rpow hr_pos.le (Real.exp_pos 1).le,
        Real.div_rpow hr_pos.le (mul_pos (Real.exp_pos 1) hlam_pos).le,
        Real.mul_rpow (Real.exp_pos 1).le hlam_pos.le]
      field_simp [(Real.rpow_pos_of_pos (hv_pos i) r).ne',
        (Real.rpow_pos_of_pos hlam_pos r).ne', (Real.rpow_pos_of_pos (Real.exp_pos 1) r).ne']
    calc ∑ i : Fin n, Real.exp (-lam / v i)
        ≤ ∑ i : Fin n, (r / (Real.exp 1 * lam)) ^ r * (v i) ^ r := sum_le_sum fun i _ => hpt i
      _ = (r / (Real.exp 1 * lam)) ^ r * ∑ i : Fin n, (v i) ^ r := (mul_sum _ _ _).symm
      _ ≤ (r / (Real.exp 1 * lam)) ^ r * 1 :=
          mul_le_mul_of_nonneg_left hv_sum (Real.rpow_nonneg (by positivity) r)
      _ = (r / (Real.exp 1 * lam)) ^ r := mul_one _
  -- Step 4: Evaluate lam * L + (r / (e * lam))^r = (2 / (2 - p)) * exp(-p/2) * L^(p/2) ≤ A_p * L^(p/2)
  have hcomb : lam * L + (r / (Real.exp 1 * lam)) ^ r ≤ kraftAp p * L ^ (p / 2) := by
    have hlamL : lam * L = r * Real.exp (-p / 2) * L ^ (p / 2) := by
      dsimp [lam]
      have hL_pow : L ^ (-(2 - p) / 2) * L = L ^ (p / 2) := by
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      calc r * Real.exp (-p / 2) * L ^ (-(2 - p) / 2) * L
          = r * Real.exp (-p / 2) * (L ^ (-(2 - p) / 2) * L) := by ring
        _ = r * Real.exp (-p / 2) * L ^ (p / 2) := by rw [hL_pow]
    have hterm2 : (r / (Real.exp 1 * lam)) ^ r = Real.exp (-p / 2) * L ^ (p / 2) := by
      have hinner : r / (Real.exp 1 * lam) = Real.exp (-(2 - p) / 2) * L ^ ((2 - p) / 2) := by
        dsimp [lam]
        have he1 : Real.exp 1 * Real.exp (-p / 2) = Real.exp ((2 - p) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hL_inv : (L ^ (-(2 - p) / 2))⁻¹ = L ^ ((2 - p) / 2) := by
          rw [← Real.rpow_neg hL_pos.le]; congr 1; ring
        have he_inv : (Real.exp ((2 - p) / 2))⁻¹ = Real.exp (-(2 - p) / 2) := by
          rw [← Real.exp_neg]; congr 1; ring
        calc r / (Real.exp 1 * (r * Real.exp (-p / 2) * L ^ (-(2 - p) / 2)))
            = (r / r) * (Real.exp 1 * Real.exp (-p / 2))⁻¹ * (L ^ (-(2 - p) / 2))⁻¹ := by ring
          _ = 1 * (Real.exp ((2 - p) / 2))⁻¹ * L ^ ((2 - p) / 2) := by
              rw [div_self hr_pos.ne', he1, hL_inv]
          _ = Real.exp (-(2 - p) / 2) * L ^ ((2 - p) / 2) := by rw [one_mul, he_inv]
      rw [hinner, Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hL_pos.le _),
        ← Real.exp_mul, ← Real.rpow_mul hL_pos.le]
      have hexp1 : -(2 - p) / 2 * r = -p / 2 := by dsimp [r, kraftRStar]; field_simp [h2mp_pos.ne']
      have hexp2 : (2 - p) / 2 * r = p / 2 := by dsimp [r, kraftRStar]; field_simp [h2mp_pos.ne']
      rw [hexp1, hexp2]
    have hsum_eq : lam * L + (r / (Real.exp 1 * lam)) ^ r =
        (2 / (2 - p)) * Real.exp (-p / 2) * L ^ (p / 2) := by
      rw [hlamL, hterm2]
      have hr1 : r + 1 = 2 / (2 - p) := by dsimp [r, kraftRStar]; field_simp [h2mp_pos.ne']; ring
      calc r * Real.exp (-p / 2) * L ^ (p / 2) + Real.exp (-p / 2) * L ^ (p / 2)
          = (r + 1) * Real.exp (-p / 2) * L ^ (p / 2) := by ring
        _ = (2 / (2 - p)) * Real.exp (-p / 2) * L ^ (p / 2) := by rw [hr1]
    rw [hsum_eq]
    have hA_ge : (2 / (2 - p)) * Real.exp (-p / 2) ≤ kraftAp p := by
      unfold kraftAp
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : Real.exp (-p / 2) = (1 / Real.exp 1) ^ (p / 2) := by
        rw [one_div, Real.inv_rpow (Real.exp_pos 1).le, ← Real.exp_mul, ← Real.exp_neg]
        congr 1; ring
      rw [h1]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have hdiv : 1 / Real.exp 1 ≤ p / (Real.exp 1 * (2 - p)) := by
        rw [div_le_div_iff₀ (Real.exp_pos 1) (mul_pos (Real.exp_pos 1) h2mp_pos)]
        have : 2 - p ≤ p := by linarith
        nlinarith [Real.exp_pos 1]
      exact hdiv
    exact mul_le_mul_of_nonneg_right hA_ge (Real.rpow_nonneg hL_pos.le _)
  -- Combine Steps 1–4
  have htotal : Real.exp (-lam * L) * (F.card : ℝ) ≤ Real.exp ((r / (Real.exp 1 * lam)) ^ r) :=
    le_trans hstep1 (le_trans hstep2 (Real.exp_le_exp.mpr hstep3))
  have hmul := mul_le_mul_of_nonneg_left htotal (Real.exp_pos (lam * L)).le
  have hcancel : Real.exp (lam * L) * (Real.exp (-lam * L) * (F.card : ℝ)) = (F.card : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add]; have : lam * L + -lam * L = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel, ← Real.exp_add] at hmul
  exact le_trans hmul (Real.exp_le_exp.mpr hcomb)

/-- Every nonempty `S` has `L_v(S) ≥ 1` whenever `v_i > 0` and `∑ v_i^{r_*} ≤ 1`. -/
lemma kraftLen_ge_one {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {v : Fin n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_sum : ∑ i : Fin n, (v i) ^ kraftRStar p ≤ 1)
    {S : Finset (Fin n)} (hS : S ≠ ∅) : 1 ≤ kraftLen v S := by
  have hr_pos : 0 < kraftRStar p := div_pos (by linarith) (by linarith)
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hS
  have hvi_pow : (v i) ^ kraftRStar p ≤ 1 :=
    le_trans (single_le_sum (f := fun j => (v j) ^ kraftRStar p)
      (fun j _ => Real.rpow_nonneg (hv_pos j).le _) (mem_univ i)) hv_sum
  have hvi_le1 : v i ≤ 1 := by
    by_contra hgt
    have h1 : (1 : ℝ) < (v i) ^ kraftRStar p := by
      rw [← Real.one_rpow (kraftRStar p)]
      exact Real.rpow_lt_rpow zero_le_one (lt_of_not_ge hgt) hr_pos
    linarith
  have hinv_ge1 : 1 ≤ 1 / v i := (one_le_div (hv_pos i)).mpr hvi_le1
  unfold kraftLen
  exact le_trans hinv_ge1 (single_le_sum (f := fun j => 1 / v j)
    (fun j _ => div_nonneg zero_le_one (hv_pos j).le) hi)

/-- **Elementary Cubic Exponential Inequality**: for all `A > 0` and `t₁ ≤ t₂`,
    `exp(A t₁) * (exp(-(3/2) A t₁) - exp(-(3/2) A t₂)) ≤ 3 * (exp(-(A/2) t₁) - exp(-(A/2) t₂))`. -/
lemma exp_abel_step_le {A t₁ t₂ : ℝ} (hA : 0 < A) (ht : t₁ ≤ t₂) :
    Real.exp (A * t₁) * (Real.exp (-(3 / 2 * A) * t₁) - Real.exp (-(3 / 2 * A) * t₂)) ≤
      3 * (Real.exp (-(A / 2) * t₁) - Real.exp (-(A / 2) * t₂)) := by
  set u := (A / 2) * (t₂ - t₁)
  have hu : 0 ≤ u := by dsimp [u]; nlinarith
  set z := Real.exp (-u)
  have hz_pos : 0 < z := Real.exp_pos (-u)
  have hz_le1 : z ≤ 1 := by dsimp [z]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hpoly : 1 - z ^ 3 ≤ 3 * (1 - z) := by
    have : 3 * (1 - z) - (1 - z ^ 3) = (1 - z) ^ 2 * (2 + z) := by ring
    nlinarith [sq_nonneg (1 - z)]
  have hmul := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos (-(A / 2) * t₁)).le
  refine le_trans (le_of_eq ?_) (le_trans hmul (le_of_eq ?_))
  · have h1 : Real.exp (A * t₁) * Real.exp (-(3 / 2 * A) * t₁) = Real.exp (-(A / 2) * t₁) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (A * t₁) * Real.exp (-(3 / 2 * A) * t₂) = Real.exp (-(A / 2) * t₁) * z ^ 3 := by
      dsimp [z, u]
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [mul_sub, h1, h2]; ring
  · have h3 : Real.exp (-(A / 2) * t₁) * z = Real.exp (-(A / 2) * t₂) := by
      dsimp [z, u]; rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(A / 2) * t₁) * (3 * (1 - z))
        = 3 * (Real.exp (-(A / 2) * t₁) - Real.exp (-(A / 2) * t₁) * z) := by ring
      _ = 3 * (Real.exp (-(A / 2) * t₁) - Real.exp (-(A / 2) * t₂)) := by rw [h3]

/-- **Weighted Exponential Kraft Sum (`kraft_weighted_exp_sum`):**
    For `p ∈ [1, 2)`, `a_p = (3 / 2) * A_p`, positive `v : Fin n → ℝ` with `∑ (v i)^{r_*} ≤ 1`:
    `∑_{S ≠ ∅} exp(-a_p * L_v(S)^{p/2}) ≤ 3 * exp(-A_p / 2)`.
    Proved purely via finite Abel summation and `1 - z^3 ≤ 3(1 - z)` (zero measure theory!). -/
theorem kraft_weighted_exp_sum {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {v : Fin n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_sum : ∑ i : Fin n, (v i) ^ kraftRStar p ≤ 1) :
    ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        Real.exp (-((3 / 2) * kraftAp p) * (kraftLen v S) ^ (p / 2)) ≤
      3 * Real.exp (-kraftAp p / 2) := by
  set A := kraftAp p
  set a := (3 / 2) * A
  have hp_pos : 0 < p := by linarith
  have h2mp_pos : 0 < 2 - p := by linarith
  have hA_pos : 0 < A := by
    dsimp [A, kraftAp]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  set NE : Finset (Finset (Fin n)) := (univ : Finset (Finset (Fin n))).erase ∅
  let X : Finset (Fin n) → ℝ := fun S => (kraftLen v S) ^ (p / 2)
  have hX_ge1 : ∀ S ∈ NE, 1 ≤ X S := fun S hS => by
    have hL1 := kraftLen_ge_one hp1 hp2 hv_pos hv_sum (mem_erase.mp hS).1
    dsimp [X]; rw [← Real.one_rpow (p / 2)]
    exact Real.rpow_le_rpow zero_le_one hL1 (by positivity)
  have hN_bound : ∀ t : ℝ, 1 ≤ t →
      ((NE.filter (fun S => X S ≤ t)).card : ℝ) ≤ Real.exp (A * t) := by
    intro t ht
    have hL_ge1 : 1 ≤ t ^ (2 / p) := by
      rw [← Real.one_rpow (2 / p)]
      exact Real.rpow_le_rpow zero_le_one ht (by positivity)
    have hfilt_eq : NE.filter (fun S => X S ≤ t) =
        (univ : Finset (Finset (Fin n))).filter (fun S => S ≠ ∅ ∧ kraftLen v S ≤ t ^ (2 / p)) := by
      ext S; simp only [NE, mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hSne, hXle⟩
        refine ⟨hSne, ?_⟩
        have hLnn : 0 ≤ kraftLen v S := le_trans zero_le_one (kraftLen_ge_one hp1 hp2 hv_pos hv_sum hSne)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hLnn _) hXle (by positivity : (0 : ℝ) ≤ 2 / p)
        rw [← Real.rpow_mul hLnn] at hpow
        have heq : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
        rwa [heq, Real.rpow_one] at hpow
      · rintro ⟨hSne, hLle⟩
        refine ⟨hSne, ?_⟩
        have hLnn : 0 ≤ kraftLen v S := le_trans zero_le_one (kraftLen_ge_one hp1 hp2 hv_pos hv_sum hSne)
        have hpow := Real.rpow_le_rpow hLnn hLle (by positivity : (0 : ℝ) ≤ p / 2)
        rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ t)] at hpow
        have heq : 2 / p * (p / 2) = 1 := by field_simp [hp_pos.ne']
        rwa [heq, Real.rpow_one] at hpow
    rw [hfilt_eq]
    have hcnt := kraft_level_counting_bound hp1 hp2 hv_pos hv_sum hL_ge1
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ t)] at hcnt
    have heq : 2 / p * (p / 2) = 1 := by field_simp [hp_pos.ne']
    rwa [heq, Real.rpow_one] at hcnt
  -- Handle empty NE (n = 0)
  by_cases hNE : NE = ∅
  · rw [hNE, sum_empty]; positivity
  have hNE_ne : NE.Nonempty := nonempty_iff_ne_empty.mpr hNE
  -- Sort the distinct values of X on NE into an order-embedding t : Fin (M + 1) ↪o ℝ
  set Vset : Finset ℝ := NE.image X
  have hV_ne : Vset.Nonempty := hNE_ne.image X
  set m : ℕ := Vset.card
  have hm_pos : 0 < m := hV_ne.card_pos
  set M : ℕ := m - 1
  have hm_eq : m = M + 1 := by omega
  let e : Fin (M + 1) ≃o Vset := Vset.orderIsoOfFin (show Vset.card = M + 1 from hm_eq)
  let t : Fin (M + 1) → ℝ := fun k => (e k).1
  have ht_mono : ∀ {k₁ k₂ : Fin (M + 1)}, k₁ ≤ k₂ → t k₁ ≤ t k₂ := fun h => e.monotone h
  have ht_ge1 : ∀ k : Fin (M + 1), 1 ≤ t k := fun k => by
    obtain ⟨S, hS, hXS⟩ := mem_image.mp (e k).2
    dsimp [t]; rw [← hXS]; exact hX_ge1 S hS
  let N : Fin (M + 1) → ℝ := fun k => ((NE.filter (fun S => X S ≤ t k)).card : ℝ)
  have hN_le : ∀ k : Fin (M + 1), N k ≤ Real.exp (A * t k) := fun k => hN_bound (t k) (ht_ge1 k)
  -- Express ∑_{S ∈ NE} exp(-a * X S) grouped by level k : Fin (M + 1)
  have hgroup : ∑ S ∈ NE, Real.exp (-a * X S) =
      ∑ k : Fin (M + 1), ((NE.filter (fun S => X S = t k)).card : ℝ) * Real.exp (-a * t k) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := NE) (t := Vset) (g := X)
      (f := fun S => Real.exp (-a * X S)) (fun S hS => mem_image_of_mem X hS)
    rw [← h1]
    symm
    refine Finset.sum_bij (fun k _ => t k) (fun k _ => (e k).2)
      (fun k₁ _ k₂ _ hEq => e.injective (Subtype.ext hEq))
      (fun y hy => ⟨e.symm ⟨y, hy⟩, mem_univ _, by simp [t]⟩) ?_
    intro k _
    have hconst : ∀ S ∈ NE.filter (fun S => X S = t k), Real.exp (-a * X S) = Real.exp (-a * t k) :=
      fun S hS => by rw [(mem_filter.mp hS).2]
    rw [sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Exact level count differences: #{X = t 0} = N 0, #{X = t (k+1)} = N (k+1) - N k
  have hcnt0 : ((NE.filter (fun S => X S = t 0)).card : ℝ) = N 0 := by
    congr 2; ext S; simp only [mem_filter]
    constructor
    · rintro ⟨hS, hEq⟩; exact ⟨hS, hEq.le⟩
    · rintro ⟨hS, hle⟩
      refine ⟨hS, le_antisymm hle ?_⟩
      let k := e.symm ⟨X S, mem_image_of_mem X hS⟩
      have hk : t k = X S := by simp [t, k]
      rw [← hk]; exact ht_mono (Fin.zero_le k)
  have hcnt_succ : ∀ k : Fin M,
      ((NE.filter (fun S => X S = t k.succ)).card : ℝ) = N k.succ - N k.castSucc := by
    intro k
    have hdisj : Disjoint (NE.filter (fun S => X S ≤ t k.castSucc)) (NE.filter (fun S => X S = t k.succ)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have hlt : t k.castSucc < t k.succ := e.strictMono Fin.castSucc_lt_succ
      linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
    have hunion : NE.filter (fun S => X S ≤ t k.succ) =
        NE.filter (fun S => X S ≤ t k.castSucc) ∪ NE.filter (fun S => X S = t k.succ) := by
      ext S; simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨hS, hle⟩
        rcases eq_or_lt_of_le hle with hEq | hlt
        · exact Or.inr ⟨hS, hEq⟩
        · refine Or.inl ⟨hS, ?_⟩
          let r := e.symm ⟨X S, mem_image_of_mem X hS⟩
          have hr : t r = X S := by simp [t, r]
          have hr_lt : r < k.succ := by
            by_contra hge
            have hge' : t k.succ ≤ t r := ht_mono (le_of_not_gt hge)
            linarith
          have hr_le : r ≤ k.castSucc := Fin.le_castSucc_iff.mpr hr_lt
          rw [← hr]; exact ht_mono hr_le
      · rintro (⟨hS, hle⟩ | ⟨hS, hEq⟩)
        · exact ⟨hS, le_trans hle (ht_mono (Fin.castSucc_le_succ k))⟩
        · exact ⟨hS, hEq.le⟩
    have hcard_eq : (NE.filter (fun S => X S ≤ t k.succ)).card =
        (NE.filter (fun S => X S ≤ t k.castSucc)).card + (NE.filter (fun S => X S = t k.succ)).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hreal : N k.succ = N k.castSucc + ((NE.filter (fun S => X S = t k.succ)).card : ℝ) := by
      dsimp [N]; exact_mod_cast hcard_eq
    linarith
  -- Finite Abel summation identity
  have habel : ∑ k : Fin (M + 1), ((NE.filter (fun S => X S = t k)).card : ℝ) * Real.exp (-a * t k) =
      N (Fin.last M) * Real.exp (-a * t (Fin.last M)) +
        ∑ k : Fin M, N k.castSucc * (Real.exp (-a * t k.castSucc) - Real.exp (-a * t k.succ)) := by
    have hsplit : ∑ k : Fin (M + 1), ((NE.filter (fun S => X S = t k)).card : ℝ) * Real.exp (-a * t k) =
        N 0 * Real.exp (-a * t 0) +
          ∑ k : Fin M, (N k.succ - N k.castSucc) * Real.exp (-a * t k.succ) := by
      rw [Fin.sum_univ_succ, hcnt0]
      congr 1
      refine sum_congr rfl fun k _ => by rw [hcnt_succ k]
    rw [hsplit]
    have htele : ∑ k : Fin M, (N k.succ * Real.exp (-a * t k.succ) - N k.castSucc * Real.exp (-a * t k.castSucc)) =
        N (Fin.last M) * Real.exp (-a * t (Fin.last M)) - N 0 * Real.exp (-a * t 0) := by
      have hfin_tele : ∀ {K : ℕ} (F : Fin (K + 1) → ℝ),
          ∑ k : Fin K, (F k.succ - F k.castSucc) = F (Fin.last K) - F 0 := by
        intro K
        induction K with
        | zero => intro F; simp [Fin.last]
        | succ K ih =>
            intro F
            rw [Fin.sum_univ_castSucc]
            have hsucc : ∀ j : Fin K, j.castSucc.succ = j.succ.castSucc := fun j => Fin.ext rfl
            simp_rw [hsucc]
            rw [ih (fun j => F j.castSucc)]
            simp only [Fin.castSucc_zero, Fin.succ_last]
            ring
      exact hfin_tele (fun k => N k * Real.exp (-a * t k))
    have hrearr : ∑ k : Fin M, (N k.succ - N k.castSucc) * Real.exp (-a * t k.succ) =
        (∑ k : Fin M, (N k.succ * Real.exp (-a * t k.succ) - N k.castSucc * Real.exp (-a * t k.castSucc))) +
        ∑ k : Fin M, N k.castSucc * (Real.exp (-a * t k.castSucc) - Real.exp (-a * t k.succ)) := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun k _ => by ring
    rw [hrearr, htele]; ring
  -- Bound each Abel term via hN_le + exp_abel_step_le and telescope!
  have hbound_last : N (Fin.last M) * Real.exp (-a * t (Fin.last M)) ≤
      3 * Real.exp (-(A / 2) * t (Fin.last M)) := by
    calc N (Fin.last M) * Real.exp (-a * t (Fin.last M))
        ≤ Real.exp (A * t (Fin.last M)) * Real.exp (-a * t (Fin.last M)) :=
          mul_le_mul_of_nonneg_right (hN_le (Fin.last M)) (Real.exp_pos _).le
      _ = Real.exp (-(A / 2) * t (Fin.last M)) := by
          rw [← Real.exp_add]; dsimp [a]; congr 1; ring
      _ ≤ 3 * Real.exp (-(A / 2) * t (Fin.last M)) := by linarith [Real.exp_pos (-(A / 2) * t (Fin.last M))]
  have hbound_sum : ∑ k : Fin M, N k.castSucc * (Real.exp (-a * t k.castSucc) - Real.exp (-a * t k.succ)) ≤
      3 * Real.exp (-(A / 2) * t 0) - 3 * Real.exp (-(A / 2) * t (Fin.last M)) := by
    have hpt : ∀ k : Fin M,
        N k.castSucc * (Real.exp (-a * t k.castSucc) - Real.exp (-a * t k.succ)) ≤
        3 * (Real.exp (-(A / 2) * t k.castSucc) - Real.exp (-(A / 2) * t k.succ)) := by
      intro k
      have hle : t k.castSucc ≤ t k.succ := ht_mono (Fin.castSucc_le_succ k)
      have hdiff_nn : 0 ≤ Real.exp (-a * t k.castSucc) - Real.exp (-a * t k.succ) := by
        refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
        have ha_pos : 0 < a := by dsimp [a]; positivity
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right (hN_le k.castSucc) hdiff_nn)
        (exp_abel_step_le hA_pos hle)
    have hfin_tele : ∀ {K : ℕ} (F : Fin (K + 1) → ℝ),
        ∑ k : Fin K, (F k.castSucc - F k.succ) = F 0 - F (Fin.last K) := by
      intro K
      induction K with
      | zero => intro F; simp [Fin.last]
      | succ K ih =>
          intro F
          rw [Fin.sum_univ_castSucc]
          have hsucc : ∀ j : Fin K, j.castSucc.succ = j.succ.castSucc := fun j => Fin.ext rfl
          simp_rw [hsucc]
          rw [ih (fun j => F j.castSucc)]
          simp only [Fin.castSucc_zero, Fin.succ_last]
          ring
    calc ∑ k : Fin M, N k.castSucc * (Real.exp (-a * t k.castSucc) - Real.exp (-a * t k.succ))
        ≤ ∑ k : Fin M, 3 * (Real.exp (-(A / 2) * t k.castSucc) - Real.exp (-(A / 2) * t k.succ)) :=
          sum_le_sum fun k _ => hpt k
      _ = 3 * ∑ k : Fin M, (Real.exp (-(A / 2) * t k.castSucc) - Real.exp (-(A / 2) * t k.succ)) :=
          (mul_sum _ _ _).symm
      _ = 3 * (Real.exp (-(A / 2) * t 0) - Real.exp (-(A / 2) * t (Fin.last M))) := by
          rw [hfin_tele (fun k => Real.exp (-(A / 2) * t k))]
      _ = 3 * Real.exp (-(A / 2) * t 0) - 3 * Real.exp (-(A / 2) * t (Fin.last M)) := by ring
  have ht0_le : 3 * Real.exp (-(A / 2) * t 0) ≤ 3 * Real.exp (-A / 2) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h1 := ht_ge1 0
    nlinarith
  rw [hgroup, habel]
  linarith

/-- Non-empty variance `Var(f) = ∑_{S ≠ ∅} f̂(S)^2`. -/
noncomputable def varNonempty {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset.erase ∅, (fourierCoeff f S) ^ 2

lemma varNonempty_eq {n : ℕ} (f : Cube n → ℝ) :
    varNonempty f = ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 := by
  unfold varNonempty
  refine sum_congr ?_ (fun _ _ => rfl)
  ext S; simp

lemma varNonempty_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ varNonempty f := by
  rw [varNonempty_eq]; exact sum_nonneg fun _ _ => sq_nonneg _

lemma influence_eq_sum_nonempty {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    influence i f = ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
      if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
  rw [influence_eq_sum_fourierCoeff_sq, sum_filter]
  have h0 : (if i ∈ (∅ : Finset (Fin n)) then (fourierCoeff f ∅) ^ 2 else 0) = 0 := by simp
  rw [← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset (Fin n))), h0, add_zero]

lemma varNonempty_le_totalInfluence {n : ℕ} (f : Cube n → ℝ) :
    varNonempty f ≤ totalInfluence f := by
  rw [varNonempty_eq]; unfold totalInfluence
  simp_rw [influence_eq_sum_nonempty]
  rw [sum_comm]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
  calc (fourierCoeff f S) ^ 2
      = if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by rw [if_pos hi]
    _ ≤ ∑ j : Fin n, if j ∈ S then (fourierCoeff f S) ^ 2 else 0 :=
        single_le_sum (f := fun j => if j ∈ S then (fourierCoeff f S) ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ i)

lemma totalInfluence_le_lp_influence {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (f : Cube n → ℝ) :
    totalInfluence f ≤ (∑ i : Fin n, (influence i f) ^ (p / 2)) ^ (2 / p) := by
  have hp_pos : 0 < p := by linarith
  set T := totalInfluence f
  have hT_nn : 0 ≤ T := sum_nonneg fun i _ => influence_nonneg i f
  rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
  · rw [← hT0]
    exact Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (influence_nonneg i f) _) _
  · have hsum_ge : T ^ (p / 2) ≤ ∑ i : Fin n, (influence i f) ^ (p / 2) := by
      have hpt : ∀ i : Fin n, influence i f / T ≤ (influence i f / T) ^ (p / 2) := by
        intro i
        have hnn : 0 ≤ influence i f / T := div_nonneg (influence_nonneg i f) hT_pos.le
        have hle1 : influence i f / T ≤ 1 := (div_le_one hT_pos).mpr
          (single_le_sum (f := fun j => influence j f) (fun j _ => influence_nonneg j f) (mem_univ i))
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity)]
        · conv_lhs => rw [← Real.rpow_one (influence i f / T)]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
      have h1 : (1 : ℝ) ≤ ∑ i : Fin n, (influence i f / T) ^ (p / 2) := by
        have hsum1 : ∑ i : Fin n, influence i f / T = 1 := by
          rw [← Finset.sum_div]; exact div_self hT_pos.ne'
        rw [← hsum1]; exact sum_le_sum fun i _ => hpt i
      have h2 : ∑ i : Fin n, (influence i f / T) ^ (p / 2) =
          (∑ i : Fin n, (influence i f) ^ (p / 2)) / T ^ (p / 2) := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun i _ => Real.div_rpow (influence_nonneg i f) hT_pos.le _
      rw [h2, one_le_div (Real.rpow_pos_of_pos hT_pos _)] at h1
      exact h1
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le _) hsum_ge (by positivity : (0 : ℝ) ≤ 2 / p)
    rw [← Real.rpow_mul hT_pos.le] at hpow
    have heq : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
    rwa [heq, Real.rpow_one] at hpow

/-- Explicit constant `C_p` in `lp_kraft_fei_bound`. -/
noncomputable def kraftFEIConst (p : ℝ) : ℝ :=
  (3 * kraftAp p) ^ (2 / p) +
    3 * Real.exp (1 - kraftAp p / 2) * (4 / (p * Real.exp 1)) ^ (2 / p)

lemma kraftFEIConst_pos {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) : 0 < kraftFEIConst p := by
  unfold kraftFEIConst kraftAp
  have h2mp : 0 < 2 - p := by linarith
  have hAp : 0 < (2 / (2 - p)) * (p / (Real.exp 1 * (2 - p))) ^ (p / 2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  exact add_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _))

/-- **Scale-Invariant L^p-Kraft Entropy Bound (`lp_kraft_fei_bound`) — Scale-Invariant Form for ALL Real `f` (Zero Hypercontractivity!)**:
    For every `p ∈ [1, 2)`, every `n : ℕ`, and EVERY `f : Cube n → ℝ`:
    `∑_{S ≠ ∅} f̂(S)^2 * (log (e * Var(f) / f̂(S)^2)) ^ (2 / p) ≤ C_p * (∑_i I_i(f)^{p/2})^{2/p}`.
    (Note: when `Var(f) = 1` — e.g., mean-zero unit-`L²` `f` — this is literally `log(e / f̂(S)^2)`!) -/
theorem lp_kraft_fei_bound {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) {n : ℕ} (f : Cube n → ℝ) :
    ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) ^ (2 / p) ≤
      kraftFEIConst p * (∑ i : Fin n, (influence i f) ^ (p / 2)) ^ (2 / p) := by
  have hp_pos : 0 < p := by linarith
  have h2mp_pos : 0 < 2 - p := by linarith
  set A := kraftAp p
  set a := (3 / 2) * A
  have hA_pos : 0 < A := by
    dsimp [A, kraftAp]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  set V := varNonempty f
  set Ip := ∑ i : Fin n, (influence i f) ^ (p / 2)
  have hIp_nn : 0 ≤ Ip := sum_nonneg fun i _ => Real.rpow_nonneg (influence_nonneg i f) _
  -- Degenerate case V = 0: every nonempty Fourier coefficient vanishes
  rcases eq_or_lt_of_le (varNonempty_nonneg f) with hV0 | hV_pos
  · have hfc0 : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff f S = 0 := by
      intro S hS
      have hsq0 : (fourierCoeff f S) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg _).mp (by rw [← varNonempty_eq]; exact hV0.symm) S hS
      exact sq_eq_zero_iff.mp hsq0
    have hLHS0 : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p) = 0 :=
      sum_eq_zero fun S hS => by rw [hfc0 S hS]; simp
    rw [hLHS0]
    exact mul_nonneg (kraftFEIConst_pos hp1 hp2).le (Real.rpow_nonneg hIp_nn _)
  -- Non-degenerate case: 0 < V ≤ Ip ^ (2 / p)
  have hV_le_Ip : V ≤ Ip ^ (2 / p) := le_trans (varNonempty_le_totalInfluence f) (totalInfluence_le_lp_influence hp1 hp2 f)
  have hIp_pos : 0 < Ip := by
    by_contra hle
    have h0 : Ip = 0 := le_antisymm (not_lt.mp hle) hIp_nn
    rw [h0, Real.zero_rpow (by positivity)] at hV_le_Ip
    linarith
  -- Restrict to the active coordinates Act := {i : Fin n | 0 < influence i f}
  let Act : Finset (Fin n) := univ.filter (fun i : Fin n => 0 < influence i f)
  set k : ℕ := Act.card
  let emb : Fin k ≃ Act := (Fintype.equivFinOfCardEq (by simp [k] : Fintype.card Act = k)).symm
  let v : Fin k → ℝ := fun j => (influence (emb j).1 f) ^ ((2 - p) / 2) / Ip ^ ((2 - p) / p)
  have hv_pos : ∀ j : Fin k, 0 < v j := fun j =>
    div_pos (Real.rpow_pos_of_pos (mem_filter.mp (emb j).2).2 _) (Real.rpow_pos_of_pos hIp_pos _)
  have hv_sum : ∑ j : Fin k, (v j) ^ kraftRStar p ≤ 1 := by
    have hpt : ∀ j : Fin k, (v j) ^ kraftRStar p = (influence (emb j).1 f) ^ (p / 2) / Ip := by
      intro j
      dsimp [v, kraftRStar]
      rw [Real.div_rpow (Real.rpow_nonneg (mem_filter.mp (emb j).2).2.le _) (Real.rpow_nonneg hIp_pos.le _),
        ← Real.rpow_mul (mem_filter.mp (emb j).2).2.le, ← Real.rpow_mul hIp_pos.le]
      have h1 : (2 - p) / 2 * (p / (2 - p)) = p / 2 := by field_simp [h2mp_pos.ne']
      have h2 : (2 - p) / p * (p / (2 - p)) = 1 := by field_simp [hp_pos.ne', h2mp_pos.ne']
      rw [h1, h2, Real.rpow_one]
    rw [sum_congr rfl (fun j _ => hpt j), ← Finset.sum_div]
    have hsum_act : ∑ j : Fin k, (influence (emb j).1 f) ^ (p / 2) = Ip := by
      have h1 : ∑ j : Fin k, (influence (emb j).1 f) ^ (p / 2) = ∑ i ∈ Act, (influence i f) ^ (p / 2) := by
        refine Finset.sum_bij (fun j _ => (emb j).1) (fun j _ => (emb j).2)
          (fun j₁ _ j₂ _ hEq => emb.injective (Subtype.ext hEq))
          (fun i hi => ⟨emb.symm ⟨i, hi⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]
      refine sum_subset (subset_univ Act) fun i _ hi => ?_
      have h0 : influence i f = 0 := le_antisymm (not_lt.mp fun hpos => hi (mem_filter.mpr ⟨mem_univ i, hpos⟩))
        (influence_nonneg i f)
      rw [h0, Real.zero_rpow (by positivity)]
    rw [hsum_act, div_self hIp_pos.ne']
  -- Map subsets T : Finset (Fin k) into Finset (Fin n) via emb
  let lift : Fin k ↪ Fin n := ⟨fun j => (emb j).1, fun _ _ h => emb.injective (Subtype.ext h)⟩
  have hlift_apply : ∀ j : Fin k, lift j = (emb j).1 := fun _ => rfl
  -- Every S ≠ ∅ with f̂ S ≠ 0 is a subset of Act
  have hsupp_sub : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff f S ≠ 0 → S ⊆ Act := by
    intro S hS hfc i hi
    refine mem_filter.mpr ⟨mem_univ i, ?_⟩
    rw [influence_eq_sum_nonempty]
    calc (0 : ℝ) < (fourierCoeff f S) ^ 2 := sq_pos_of_ne_zero hfc
      _ = if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by rw [if_pos hi]
      _ ≤ ∑ T ∈ (univ : Finset (Finset (Fin n))).erase ∅, if i ∈ T then (fourierCoeff f T) ^ 2 else 0 :=
          single_le_sum (f := fun T => if i ∈ T then (fourierCoeff f T) ^ 2 else 0)
            (fun _ _ => by split_ifs <;> positivity) hS
  -- Pull the sum back to T ∈ (univ : Finset (Finset (Fin k))).erase ∅
  have hpull_lhs :
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p) =
      ∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
        (fourierCoeff f (T.map lift)) ^ 2 *
          (Real.log (Real.exp 1 * V / (fourierCoeff f (T.map lift)) ^ 2)) ^ (2 / p) := by
    have hsub : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p) =
        ∑ S ∈ ((univ : Finset (Finset (Fin n))).erase ∅).filter (fun S => S ⊆ Act),
          (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p) := by
      symm
      refine sum_subset (filter_subset _ _) fun S hS hnot => ?_
      have hfc0 : fourierCoeff f S = 0 := by
        by_contra hne; exact hnot (mem_filter.mpr ⟨hS, hsupp_sub S hS hne⟩)
      rw [hfc0]; simp
    rw [hsub]
    symm
    refine Finset.sum_bij (fun T _ => T.map lift) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · intro h0; apply (mem_erase.mp hT).1
        ext j; have : lift j ∈ T.map lift ↔ lift j ∈ (∅ : Finset (Fin n)) := by rw [h0]
        simpa using this
      · intro i hi; obtain ⟨j, _, rfl⟩ := mem_map.mp hi; exact (emb j).2
    · intro T₁ _ T₂ _ hEq; ext j
      have : lift j ∈ T₁.map lift ↔ lift j ∈ T₂.map lift := by rw [hEq]
      simpa using this
    · intro S hS
      obtain ⟨hSne, hSAct⟩ := mem_filter.mp hS
      let T : Finset (Fin k) := univ.filter (fun j : Fin k => lift j ∈ S)
      have hmap : T.map lift = S := by
        ext i; simp only [T, mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi
          have hli : lift (emb.symm ⟨i, hSAct hi⟩) = i := by rw [hlift_apply, Equiv.apply_symm_apply]
          exact ⟨emb.symm ⟨i, hSAct hi⟩, hli.symm ▸ hi, hli⟩
      refine ⟨T, mem_erase.mpr ⟨?_, mem_univ _⟩, hmap⟩
      intro hT0; apply (mem_erase.mp hSne).1; rw [← hmap, hT0, Finset.map_empty]
  -- Exact weighted length sum: ∑_{T ≠ ∅} f̂(T.map lift)^2 * L_v(T) = Ip^(2/p)
  have hlen_sum :
      ∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
        (fourierCoeff f (T.map lift)) ^ 2 * kraftLen v T = Ip ^ (2 / p) := by
    have hexpand : ∀ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
        (fourierCoeff f (T.map lift)) ^ 2 * kraftLen v T =
        ∑ j : Fin k, (1 / v j) * (if j ∈ T then (fourierCoeff f (T.map lift)) ^ 2 else 0) := by
      intro T _
      unfold kraftLen
      have hfilt : univ.filter (fun j : Fin k => j ∈ T) = T := by ext j; simp
      have hsum_eq : ∑ j ∈ T, 1 / v j = ∑ j : Fin k, if j ∈ T then 1 / v j else 0 := by rw [← sum_filter, hfilt]
      rw [hsum_eq, mul_sum]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [sum_congr rfl hexpand, sum_comm]
    have hinner : ∀ j : Fin k,
        (∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
          (1 / v j) * (if j ∈ T then (fourierCoeff f (T.map lift)) ^ 2 else 0)) =
        (1 / v j) * influence (emb j).1 f := by
      intro j
      rw [← mul_sum]; congr 1
      rw [influence_eq_sum_nonempty]
      have hsub : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (if (emb j).1 ∈ S then (fourierCoeff f S) ^ 2 else 0) =
          ∑ S ∈ ((univ : Finset (Finset (Fin n))).erase ∅).filter (fun S => S ⊆ Act),
            (if (emb j).1 ∈ S then (fourierCoeff f S) ^ 2 else 0) := by
        symm
        refine sum_subset (filter_subset _ _) fun S hS hnot => ?_
        split_ifs
        · have hfc0 : fourierCoeff f S = 0 := by
            by_contra hne; exact hnot (mem_filter.mpr ⟨hS, hsupp_sub S hS hne⟩)
          rw [hfc0]; ring
        · rfl
      rw [hsub]
      refine Finset.sum_bij (fun T _ => T.map lift) ?_ ?_ ?_ ?_
      · intro T hT
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
        · intro h0; apply (mem_erase.mp hT).1
          ext r; have : lift r ∈ T.map lift ↔ lift r ∈ (∅ : Finset (Fin n)) := by rw [h0]
          simpa using this
        · intro i hi; obtain ⟨r, _, rfl⟩ := mem_map.mp hi; exact (emb r).2
      · intro T₁ _ T₂ _ hEq; ext r
        have : lift r ∈ T₁.map lift ↔ lift r ∈ T₂.map lift := by rw [hEq]
        simpa using this
      · intro S hS
        obtain ⟨hSne, hSAct⟩ := mem_filter.mp hS
        let T : Finset (Fin k) := univ.filter (fun r : Fin k => lift r ∈ S)
        have hmap : T.map lift = S := by
          ext i; simp only [T, mem_map, mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨r, hr, hri⟩ => hri ▸ hr, fun hi => ?_⟩
          have hli : lift (emb.symm ⟨i, hSAct hi⟩) = i := by rw [hlift_apply, Equiv.apply_symm_apply]
          exact ⟨emb.symm ⟨i, hSAct hi⟩, hli.symm ▸ hi, hli⟩
        refine ⟨T, mem_erase.mpr ⟨?_, mem_univ _⟩, hmap⟩
        intro hT0; apply (mem_erase.mp hSne).1; rw [← hmap, hT0, Finset.map_empty]
      · intro T _
        have hiff : (emb j).1 ∈ T.map lift ↔ j ∈ T := by
          change lift j ∈ T.map lift ↔ j ∈ T; simp
        simp only [hiff]
    rw [sum_congr rfl (fun j _ => hinner j)]
    have hterm : ∀ j : Fin k, (1 / v j) * influence (emb j).1 f =
        Ip ^ ((2 - p) / p) * (influence (emb j).1 f) ^ (p / 2) := by
      intro j
      have hpos : 0 < influence (emb j).1 f := (mem_filter.mp (emb j).2).2
      dsimp [v]
      rw [one_div_div]
      have hpow : influence (emb j).1 f / (influence (emb j).1 f) ^ ((2 - p) / 2) =
          (influence (emb j).1 f) ^ (p / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (influence (emb j).1 f)]
        rw [← Real.rpow_sub hpos]; congr 1; ring
      calc Ip ^ ((2 - p) / p) / (influence (emb j).1 f) ^ ((2 - p) / 2) * influence (emb j).1 f
          = Ip ^ ((2 - p) / p) * (influence (emb j).1 f / (influence (emb j).1 f) ^ ((2 - p) / 2)) := by ring
        _ = Ip ^ ((2 - p) / p) * (influence (emb j).1 f) ^ (p / 2) := by rw [hpow]
    rw [sum_congr rfl (fun j _ => hterm j), ← mul_sum]
    have hsum_act : ∑ j : Fin k, (influence (emb j).1 f) ^ (p / 2) = Ip := by
      have h1 : ∑ j : Fin k, (influence (emb j).1 f) ^ (p / 2) = ∑ i ∈ Act, (influence i f) ^ (p / 2) :=
        Finset.sum_bij (fun j _ => (emb j).1) (fun j _ => (emb j).2)
          (fun j₁ _ j₂ _ hEq => emb.injective (Subtype.ext hEq))
          (fun i hi => ⟨emb.symm ⟨i, hi⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]
      refine sum_subset (subset_univ Act) fun i _ hi => ?_
      have h0 : influence i f = 0 := le_antisymm (not_lt.mp fun hpos => hi (mem_filter.mpr ⟨mem_univ i, hpos⟩))
        (influence_nonneg i f)
      rw [h0, Real.zero_rpow (by positivity)]
    rw [hsum_act]
    conv_lhs => arg 2; rw [← Real.rpow_one Ip]
    rw [← Real.rpow_add hIp_pos]; congr 1; field_simp [hp_pos.ne']; ring
  -- Pointwise split for each T ≠ ∅ at M_T ≤ 2 a L_v(T)^(p/2) vs >
  have hpt_split : ∀ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
      (fourierCoeff f (T.map lift)) ^ 2 *
        (Real.log (Real.exp 1 * V / (fourierCoeff f (T.map lift)) ^ 2)) ^ (2 / p) ≤
      (2 * a) ^ (2 / p) * ((fourierCoeff f (T.map lift)) ^ 2 * kraftLen v T) +
      Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
        Real.exp (-a * (kraftLen v T) ^ (p / 2)) := by
    intro T hT
    set c := (fourierCoeff f (T.map lift)) ^ 2
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul, zero_mul, mul_zero, zero_add]
      positivity
    have hc_pos : 0 < c := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc0)
    have hTmap_ne : T.map lift ≠ ∅ := fun h0 => by
      apply (mem_erase.mp hT).1; ext j
      have : lift j ∈ T.map lift ↔ lift j ∈ (∅ : Finset (Fin n)) := by rw [h0]
      simpa using this
    have hc_le_V : c ≤ V := by
      dsimp [c, V]; rw [varNonempty_eq]
      exact single_le_sum (f := fun S => (fourierCoeff f S) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_erase.mpr ⟨hTmap_ne, mem_univ _⟩)
    set M := Real.log (Real.exp 1 * V / c)
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hV_pos).ne' hc_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hV_pos.ne', Real.log_exp]
      have hlog_ge : 0 ≤ Real.log V - Real.log c := sub_nonneg.mpr (Real.log_le_log hc_pos hc_le_V)
      linarith
    have hL_nn : 0 ≤ kraftLen v T := le_trans zero_le_one (kraftLen_ge_one hp1 hp2 hv_pos hv_sum (mem_erase.mp hT).1)
    by_cases hcase : M ≤ 2 * a * (kraftLen v T) ^ (p / 2)
    · have hpow := Real.rpow_le_rpow (by linarith) hcase (by positivity : (0 : ℝ) ≤ 2 / p)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_nn _), ← Real.rpow_mul hL_nn] at hpow
      have heq : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
      rw [heq, Real.rpow_one] at hpow
      have h1 : c * M ^ (2 / p) ≤ (2 * a) ^ (2 / p) * (c * kraftLen v T) := by
        have hm := mul_le_mul_of_nonneg_left hpow hc_pos.le
        linarith
      have h2 : 0 ≤ Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
          Real.exp (-a * (kraftLen v T) ^ (p / 2)) := by positivity
      linarith
    · have hgt : 2 * a * (kraftLen v T) ^ (p / 2) < M := not_le.mp hcase
      have hc_exp : c = Real.exp 1 * V * Real.exp (-M) := by
        dsimp [M]
        rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (Real.exp_pos 1) hV_pos) hc_pos)]
        have hV_ne : V ≠ 0 := hV_pos.ne'
        field_simp [hV_ne, (Real.exp_pos 1).ne']
        rfl
      -- M^(2/p) ≤ (4 / (p * e))^(2/p) * exp(M/2) via exp_neg_le_rpow_neg at x = M/2, r = 2/p
      have hM_bound : M ^ (2 / p) ≤ (4 / (p * Real.exp 1)) ^ (2 / p) * Real.exp (M / 2) := by
        have h1 := exp_neg_le_rpow_neg (x := M / 2) (r := 2 / p) (by linarith) (by positivity)
        have h2 : 2 / p / Real.exp 1 = 2 / (p * Real.exp 1) := by ring
        rw [h2, Real.rpow_neg (by positivity), Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M) (2 / p))
          (Real.exp_pos (M / 2)).le)
        have hM_pos : 0 < M := by linarith
        have hMr_pos : 0 < M ^ (2 / p) := Real.rpow_pos_of_pos hM_pos _
        have h2r_pos : 0 < (2 : ℝ) ^ (2 / p) := Real.rpow_pos_of_pos (by norm_num) _
        have hlhs : M ^ (2 / p) * Real.exp (M / 2) * Real.exp (-(M / 2)) = M ^ (2 / p) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        have hrhs : M ^ (2 / p) * Real.exp (M / 2) *
            ((2 / (p * Real.exp 1)) ^ (2 / p) * (M ^ (2 / p) / (2 : ℝ) ^ (2 / p))⁻¹) =
            (4 / (p * Real.exp 1)) ^ (2 / p) * Real.exp (M / 2) := by
          have h4 : (2 / (p * Real.exp 1)) ^ (2 / p) * (2 : ℝ) ^ (2 / p) = (4 / (p * Real.exp 1)) ^ (2 / p) := by
            rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 1; ring
          rw [inv_div]
          calc M ^ (2 / p) * Real.exp (M / 2) * ((2 / (p * Real.exp 1)) ^ (2 / p) * ((2 : ℝ) ^ (2 / p) / M ^ (2 / p)))
              = (M ^ (2 / p) / M ^ (2 / p)) * ((2 / (p * Real.exp 1)) ^ (2 / p) * (2 : ℝ) ^ (2 / p)) * Real.exp (M / 2) := by ring
            _ = 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * Real.exp (M / 2) := by rw [div_self hMr_pos.ne', h4]
            _ = (4 / (p * Real.exp 1)) ^ (2 / p) * Real.exp (M / 2) := by ring
        rw [hlhs, hrhs] at hmul
        exact hmul
      have hexp_le : Real.exp (-M / 2) ≤ Real.exp (-a * (kraftLen v T) ^ (p / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hterm2 : c * M ^ (2 / p) ≤ Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
          Real.exp (-a * (kraftLen v T) ^ (p / 2)) := by
        calc c * M ^ (2 / p)
            ≤ c * ((4 / (p * Real.exp 1)) ^ (2 / p) * Real.exp (M / 2)) :=
              mul_le_mul_of_nonneg_left hM_bound hc_pos.le
          _ = Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V * (Real.exp (-M) * Real.exp (M / 2)) := by
              rw [hc_exp]; ring
          _ = Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V * Real.exp (-M / 2) := by
              rw [← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
                Real.exp (-a * (kraftLen v T) ^ (p / 2)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have h1 : 0 ≤ (2 * a) ^ (2 / p) * (c * kraftLen v T) := by positivity
      linarith
  -- Sum over T ≠ ∅ and apply hlen_sum + kraft_weighted_exp_sum
  rw [hpull_lhs]
  calc ∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
          (fourierCoeff f (T.map lift)) ^ 2 *
            (Real.log (Real.exp 1 * V / (fourierCoeff f (T.map lift)) ^ 2)) ^ (2 / p)
      ≤ ∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
          ((2 * a) ^ (2 / p) * ((fourierCoeff f (T.map lift)) ^ 2 * kraftLen v T) +
            Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
              Real.exp (-a * (kraftLen v T) ^ (p / 2))) :=
        sum_le_sum hpt_split
    _ = (2 * a) ^ (2 / p) * (∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
            (fourierCoeff f (T.map lift)) ^ 2 * kraftLen v T) +
          Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
            (∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅,
              Real.exp (-a * (kraftLen v T) ^ (p / 2))) := by
        rw [Finset.sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (2 * a) ^ (2 / p) * Ip ^ (2 / p) +
          Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * Ip ^ (2 / p) * (3 * Real.exp (-A / 2)) := by
        rw [hlen_sum]
        have hk := kraft_weighted_exp_sum hp1 hp2 hv_pos hv_sum
        have h1 : Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * V *
            (∑ T ∈ (univ : Finset (Finset (Fin k))).erase ∅, Real.exp (-a * (kraftLen v T) ^ (p / 2))) ≤
            Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * Ip ^ (2 / p) * (3 * Real.exp (-A / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV_le_Ip (by positivity)) hk
            (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
        linarith
    _ = kraftFEIConst p * Ip ^ (2 / p) := by
        unfold kraftFEIConst
        have h2a : 2 * a = 3 * A := by dsimp [a]; ring
        have hexp_sub : Real.exp 1 * Real.exp (-A / 2) = Real.exp (1 - A / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2a]
        calc (3 * A) ^ (2 / p) * Ip ^ (2 / p) +
              Real.exp 1 * (4 / (p * Real.exp 1)) ^ (2 / p) * Ip ^ (2 / p) * (3 * Real.exp (-A / 2))
            = (3 * A) ^ (2 / p) * Ip ^ (2 / p) +
              3 * (Real.exp 1 * Real.exp (-A / 2)) * (4 / (p * Real.exp 1)) ^ (2 / p) * Ip ^ (2 / p) := by ring
          _ = ((3 * A) ^ (2 / p) + 3 * Real.exp (1 - A / 2) * (4 / (p * Real.exp 1)) ^ (2 / p)) * Ip ^ (2 / p) := by
              rw [hexp_sub]; ring

/-- Helper: for any Boolean `f : Cube n → {-1, 1}`, every coordinate influence satisfies `I_i(f) ≤ 2 * Var(f)`. -/
lemma influence_le_two_varNonempty_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) (i : Fin n) :
    influence i f ≤ 2 * varNonempty f := by
  have hvar : varNonempty f = 1 - (expect f) ^ 2 := by
    rw [varNonempty_eq]
    have hparseval : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
      rw [parseval f]
      have hsq : ∀ x : Cube n, (f x) ^ 2 = 1 := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
      rw [expect_congr hsq, GrossLSICut.expect_const]
    rw [← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset (Fin n))), fourierCoeff_empty] at hparseval
    linarith
  have hbound_pos : influence i f ≤ 2 * (1 - expect f) := by
    unfold influence
    have hpt : ∀ x : Cube n, (GrossLSICut.deriv i f x) ^ 2 ≤ (1 - f x) + (1 - f (flipCoord x i)) := by
      intro x; unfold GrossLSICut.deriv
      rcases hf x with h1 | h1 <;> rcases hf (flipCoord x i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
    calc expect (fun x => (GrossLSICut.deriv i f x) ^ 2)
        ≤ expect (fun x => (1 - f x) + (1 - f (flipCoord x i))) := expect_mono hpt
      _ = expect (fun x => 1 - f x) + expect (fun x => 1 - f (flipCoord x i)) := expect_add _ _
      _ = 2 * (1 - expect f) := by
          rw [expect_flipCoord i (fun x => 1 - f x), expect_sub, GrossLSICut.expect_const]; ring
  have hbound_neg : influence i f ≤ 2 * (1 + expect f) := by
    unfold influence
    have hpt : ∀ x : Cube n, (GrossLSICut.deriv i f x) ^ 2 ≤ (1 + f x) + (1 + f (flipCoord x i)) := by
      intro x; unfold GrossLSICut.deriv
      rcases hf x with h1 | h1 <;> rcases hf (flipCoord x i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
    calc expect (fun x => (GrossLSICut.deriv i f x) ^ 2)
        ≤ expect (fun x => (1 + f x) + (1 + f (flipCoord x i))) := expect_mono hpt
      _ = expect (fun x => 1 + f x) + expect (fun x => 1 + f (flipCoord x i)) := expect_add _ _
      _ = 2 * (1 + expect f) := by
          rw [expect_flipCoord i (fun x => 1 + f x), expect_add, GrossLSICut.expect_const]; ring
  rw [hvar]
  have h1m : 1 - (expect f) ^ 2 = (1 - expect f) * (1 + expect f) := by ring
  rw [h1m]
  by_cases h0 : 0 ≤ expect f
  · have hge1 : 1 ≤ 1 + expect f := by linarith
    have h1nn : 0 ≤ 1 - expect f := by
      have : expect f ≤ 1 := by
        calc expect f ≤ expect (fun _ : Cube n => (1 : ℝ)) :=
              expect_mono fun x => by rcases hf x with h | h <;> linarith
          _ = 1 := GrossLSICut.expect_const 1
      linarith
    nlinarith
  · have hge1 : 1 ≤ 1 - expect f := by linarith
    have h1nn : 0 ≤ 1 + expect f := by
      have : -1 ≤ expect f := by
        calc (-1 : ℝ) = expect (fun _ : Cube n => (-1 : ℝ)) := (GrossLSICut.expect_const _).symm
          _ ≤ expect f := expect_mono fun x => by rcases hf x with h | h <;> linarith
      linarith
    nlinarith

/-- Helper: Boolean edge isoperimetry gives `Var(f) * log(e / Var(f)) ≤ (2 * log 2 + 1) * I(f)`. -/
lemma var_log_le_totalInfluence_boolean {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f)
    (hV_pos : 0 < varNonempty f) :
    varNonempty f * Real.log (Real.exp 1 / varNonempty f) ≤ (2 * Real.log 2 + 1) * totalInfluence f := by
  have hvar_eq : varNonempty f = 1 - (expect f) ^ 2 := by
    rw [varNonempty_eq]
    have hparseval : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
      rw [parseval f]
      have hsq : ∀ x : Cube n, (f x) ^ 2 = 1 := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
      rw [expect_congr hsq, GrossLSICut.expect_const]
    rw [← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset (Fin n))), fourierCoeff_empty] at hparseval
    linarith
  set q := (1 + expect f) / 2
  have hq0 : 0 ≤ q := by
    have : -1 ≤ expect f := by
      calc (-1 : ℝ) = expect (fun _ : Cube n => (-1 : ℝ)) := (GrossLSICut.expect_const _).symm
        _ ≤ expect f := expect_mono fun x => by rcases hf x with h | h <;> linarith
    dsimp [q]; linarith
  have hq1 : q ≤ 1 := by
    have : expect f ≤ 1 := by
      calc expect f ≤ expect (fun _ : Cube n => (1 : ℝ)) :=
            expect_mono fun x => by rcases hf x with h | h <;> linarith
        _ = 1 := GrossLSICut.expect_const 1
    dsimp [q]; linarith
  have hV_q : varNonempty f = 4 * q * (1 - q) := by rw [hvar_eq]; dsimp [q]; ring
  have hq_pos : 0 < q := by nlinarith
  have h1mq_pos : 0 < 1 - q := by nlinarith
  -- Edge isoperimetry from GrossLSICut on f and -f: 2 * eta (1 - q) ≤ log 2 * I(f) and 2 * eta q ≤ log 2 * I(f)
  have hiso1 : 2 * eta (1 - q) ≤ Real.log 2 * totalInfluence f := by
    have h := hypercube_edge_isoperimetry hf
    have h1mq : (1 - expect f) / 2 = 1 - q := by dsimp [q]; ring
    rwa [h1mq] at h
  have hiso2 : 2 * eta q ≤ Real.log 2 * totalInfluence f := by
    have hneg_bool : IsBoolean (fun x => -f x) := fun x => by
      rcases hf x with h | h
      · exact Or.inr (by dsimp only; rw [h])
      · exact Or.inl (by dsimp only; rw [h]; ring)
    have h := hypercube_edge_isoperimetry hneg_bool
    have hq_eq : (1 - expect (fun x => -f x)) / 2 = q := by
      rw [expect_neg]; dsimp [q]; ring
    have hI_eq : totalInfluence (fun x => -f x) = totalInfluence f := by
      unfold totalInfluence influence
      refine sum_congr rfl fun i _ => expect_congr fun x => ?_
      unfold GrossLSICut.deriv; ring
    rwa [hq_eq, hI_eq] at h
  set r := min q (1 - q)
  have hr_pos : 0 < r := lt_min hq_pos h1mq_pos
  have hr_le : r ≤ 1 / 2 := by
    rcases le_total q (1 - q) with h | h
    · dsimp [r]; rw [min_eq_left h]; linarith
    · dsimp [r]; rw [min_eq_right h]; linarith
  have hV_le_4r : varNonempty f ≤ 4 * r := by
    rw [hV_q]; rcases le_total q (1 - q) with h | h
    · dsimp [r]; rw [min_eq_left h]; nlinarith
    · dsimp [r]; rw [min_eq_right h]; nlinarith
  have hV_ge_2r : 2 * r ≤ varNonempty f := by
    rw [hV_q]; rcases le_total q (1 - q) with h | h
    · dsimp [r]; rw [min_eq_left h]; nlinarith
    · dsimp [r]; rw [min_eq_right h]; nlinarith
  have hlog_V : Real.log (Real.exp 1 / varNonempty f) ≤ Real.log (1 / r) + 1 := by
    rw [Real.log_div (Real.exp_pos 1).ne' hV_pos.ne', Real.log_exp,
      Real.log_div one_ne_zero hr_pos.ne', Real.log_one, zero_sub]
    have h1 : Real.log r ≤ Real.log (varNonempty f) := Real.log_le_log hr_pos (by linarith)
    linarith
  have heta_r : 2 * eta r ≤ Real.log 2 * totalInfluence f := by
    rcases le_total q (1 - q) with h | h
    · dsimp [r]; rw [min_eq_left h]; exact hiso2
    · dsimp [r]; rw [min_eq_right h]; exact hiso1
  have hr_log_eq : r * Real.log (1 / r) = eta r := by
    unfold eta; rw [Real.log_div one_ne_zero hr_pos.ne', Real.log_one]; ring
  have hV_le_I : varNonempty f ≤ totalInfluence f := varNonempty_le_totalInfluence f
  have hr_log_le : 4 * r * Real.log (1 / r) ≤ 2 * Real.log 2 * totalInfluence f := by
    linarith [hr_log_eq, heta_r]
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr_pos).mpr (by linarith))
  calc varNonempty f * Real.log (Real.exp 1 / varNonempty f)
      ≤ varNonempty f * (Real.log (1 / r) + 1) := mul_le_mul_of_nonneg_left hlog_V hV_pos.le
    _ = varNonempty f * Real.log (1 / r) + varNonempty f := by ring
    _ ≤ (4 * r) * Real.log (1 / r) + totalInfluence f :=
        add_le_add (mul_le_mul_of_nonneg_right hV_le_4r hlog_nn) hV_le_I
    _ ≤ 2 * Real.log 2 * totalInfluence f + totalInfluence f := by linarith
    _ = (2 * Real.log 2 + 1) * totalInfluence f := by ring

/-- **Boolean Unnormalized `L^p`-Kraft Entropy Bound (`lp_kraft_fei_bound_boolean`)**:
    For every `p ∈ [1, 2)` there exists an explicit `C_p > 0` such that for EVERY `n : ℕ`
    and EVERY Boolean `f : Cube n → {-1, 1}` (even as `Var(f) → 0`!):
    `∑_{S ≠ ∅} f̂(S)^2 * (log (e / f̂(S)^2)) ^ (2 / p) ≤ C_p * (∑_i I_i(f)^{p/2})^{2/p}`. -/
theorem lp_kraft_fei_bound_boolean {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) {n : ℕ}
    {f : Cube n → ℝ} (hf : IsBoolean f) :
    ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p) ≤
      (2 : ℝ) ^ (2 / p - 1) *
        (kraftFEIConst p + (2 : ℝ) ^ (2 / p - 1) * (2 * Real.log 2 + 1) ^ (2 / p)) *
        (∑ i : Fin n, (influence i f) ^ (p / 2)) ^ (2 / p) := by
  have hp_pos : 0 < p := by linarith
  have h2p_ge1 : 1 ≤ 2 / p := (one_le_div hp_pos).mpr hp2.le
  set V := varNonempty f
  set Ip := ∑ i : Fin n, (influence i f) ^ (p / 2)
  have hIp_nn : 0 ≤ Ip := sum_nonneg fun i _ => Real.rpow_nonneg (influence_nonneg i f) _
  rcases eq_or_lt_of_le (varNonempty_nonneg f) with hV0 | hV_pos
  · have hfc0 : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, fourierCoeff f S = 0 := fun S hS =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
        (by rw [← varNonempty_eq]; exact hV0.symm) S hS)
    have hLHS0 : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p) = 0 :=
      sum_eq_zero fun S hS => by rw [hfc0 S hS]; simp
    rw [hLHS0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (kraftFEIConst_pos hp1 hp2).le (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _)))) (Real.rpow_nonneg hIp_nn _)
  -- Step 1: V ≤ 1, so log(e / f̂(S)^2) ≤ log(e * V / f̂(S)^2) + log(e / V)
  have hV_le1 : V ≤ 1 := by
    dsimp [V]; rw [varNonempty_eq]
    have hparseval : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
      rw [parseval f]
      have hsq : ∀ x : Cube n, (f x) ^ 2 = 1 := fun x => by rcases hf x with h | h <;> (rw [h]; norm_num)
      rw [expect_congr hsq, GrossLSICut.expect_const]
    rw [← hparseval]; exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
  -- Elementary convexity: (x + y)^r ≤ 2^(r - 1) * (x^r + y^r) for x, y ≥ 0, r ≥ 1
  have hpow_add : ∀ {x y r : ℝ}, 0 ≤ x → 0 ≤ y → 1 ≤ r →
      (x + y) ^ r ≤ (2 : ℝ) ^ (r - 1) * (x ^ r + y ^ r) := by
    intro x y r hx hy hr
    have hconv := (convexOn_rpow hr).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hlhs : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
    rw [hlhs, Real.div_rpow (add_nonneg hx hy) (by norm_num : (0 : ℝ) ≤ 2)] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have hl : (2 : ℝ) ^ r * ((x + y) ^ r / (2 : ℝ) ^ r) = (x + y) ^ r := by field_simp [h2pos.ne']
    have hr' : (2 : ℝ) ^ r * (1 / 2 * x ^ r + 1 / 2 * y ^ r) = (2 : ℝ) ^ (r - 1) * (x ^ r + y ^ r) := by
      have h2sub : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      rw [h2sub]; ring
    linarith
  have hpt : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
      (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p) ≤
      (2 : ℝ) ^ (2 / p - 1) *
        ((fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p) +
         (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / V)) ^ (2 / p)) := by
    intro S hS
    set c := (fourierCoeff f S) ^ 2
    by_cases hc0 : c = 0
    · rw [hc0]; simp
    have hc_pos : 0 < c := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc0)
    have hc_le_V : c ≤ V := by
      dsimp [c, V]; rw [varNonempty_eq]
      exact single_le_sum (f := fun T => (fourierCoeff f T) ^ 2) (fun _ _ => sq_nonneg _) hS
    have h1 : 0 ≤ Real.log (Real.exp 1 / c) := Real.log_nonneg ((one_le_div hc_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    have h2 : 0 ≤ Real.log (Real.exp 1 * V / c) :=
      Real.log_nonneg ((one_le_div hc_pos).mpr (by nlinarith [Real.add_one_le_exp (1 : ℝ)]))
    have h3 : 0 ≤ Real.log (Real.exp 1 / V) :=
      Real.log_nonneg ((one_le_div hV_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    have hlog_le : Real.log (Real.exp 1 / c) ≤ Real.log (Real.exp 1 * V / c) + Real.log (Real.exp 1 / V) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hc_pos.ne',
        Real.log_div (mul_pos (Real.exp_pos 1) hV_pos).ne' hc_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hV_pos.ne',
        Real.log_div (Real.exp_pos 1).ne' hV_pos.ne', Real.log_exp]
      linarith
    have hpow_le := le_trans (Real.rpow_le_rpow h1 hlog_le (by positivity)) (hpow_add h2 h3 h2p_ge1)
    have hm := mul_le_mul_of_nonneg_left hpow_le hc_pos.le
    linarith
  -- Step 2: Bound V * (log(e / V))^(2/p) ≤ 2^(2/p - 1) * (2 log 2 + 1)^(2/p) * Ip^(2/p)
  have hV_term : V * (Real.log (Real.exp 1 / V)) ^ (2 / p) ≤
      (2 : ℝ) ^ (2 / p - 1) * (2 * Real.log 2 + 1) ^ (2 / p) * Ip ^ (2 / p) := by
    have hI_le : totalInfluence f ≤ (2 * V) ^ (1 - p / 2) * Ip := by
      unfold totalInfluence; rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rcases eq_or_lt_of_le (influence_nonneg i f) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), mul_zero]
      · have hle : influence i f ≤ 2 * V := influence_le_two_varNonempty_boolean hf i
        have hpow := Real.rpow_le_rpow hpos.le hle (by linarith : (0 : ℝ) ≤ 1 - p / 2)
        have hsplit : influence i f = (influence i f) ^ (1 - p / 2) * (influence i f) ^ (p / 2) := by
          rw [← Real.rpow_add hpos]; have : 1 - p / 2 + p / 2 = 1 := by ring
          rw [this, Real.rpow_one]
        conv_lhs => rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hpos.le (p / 2))
    have hcomb := le_trans (var_log_le_totalInfluence_boolean hf hV_pos)
      (mul_le_mul_of_nonneg_left hI_le (by positivity : (0 : ℝ) ≤ 2 * Real.log 2 + 1))
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / V) :=
      Real.log_nonneg ((one_le_div hV_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    have hpow := Real.rpow_le_rpow (mul_nonneg hV_pos.le hlog_nn) hcomb (by positivity : (0 : ℝ) ≤ 2 / p)
    rw [Real.mul_rpow hV_pos.le hlog_nn,
      Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg (by positivity) _) hIp_nn),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hIp_nn,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * V),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hV_pos.le] at hpow
    have hexp : (1 - p / 2) * (2 / p) = 2 / p - 1 := by field_simp [hp_pos.ne']
    rw [hexp] at hpow
    have hV_cancel : V ^ (2 / p) = V * V ^ (2 / p - 1) := by
      conv_lhs => rw [show 2 / p = 1 + (2 / p - 1) by ring]
      rw [Real.rpow_add hV_pos, Real.rpow_one]
    rw [hV_cancel] at hpow
    have hVpow_pos : 0 < V ^ (2 / p - 1) := Real.rpow_pos_of_pos hV_pos _
    have hrearr : (V * (Real.log (Real.exp 1 / V)) ^ (2 / p)) * V ^ (2 / p - 1) ≤
        ((2 : ℝ) ^ (2 / p - 1) * (2 * Real.log 2 + 1) ^ (2 / p) * Ip ^ (2 / p)) * V ^ (2 / p - 1) := by
      linarith
    exact le_of_mul_le_mul_right hrearr hVpow_pos
  -- Combine Step 1 + lp_kraft_fei_bound + Step 2
  calc ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p)
      ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (2 : ℝ) ^ (2 / p - 1) *
            ((fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p) +
             (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / V)) ^ (2 / p)) :=
        sum_le_sum hpt
    _ = (2 : ℝ) ^ (2 / p - 1) *
          ((∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
              (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * V / (fourierCoeff f S) ^ 2)) ^ (2 / p)) +
           V * (Real.log (Real.exp 1 / V)) ^ (2 / p)) := by
        rw [← mul_sum, Finset.sum_add_distrib, ← sum_mul, ← varNonempty_eq]
    _ ≤ (2 : ℝ) ^ (2 / p - 1) *
          (kraftFEIConst p * Ip ^ (2 / p) +
           (2 : ℝ) ^ (2 / p - 1) * (2 * Real.log 2 + 1) ^ (2 / p) * Ip ^ (2 / p)) :=
        mul_le_mul_of_nonneg_left (add_le_add (lp_kraft_fei_bound hp1 hp2 f) hV_term)
          (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (2 / p - 1) *
          (kraftFEIConst p + (2 : ℝ) ^ (2 / p - 1) * (2 * Real.log 2 + 1) ^ (2 / p)) * Ip ^ (2 / p) := by ring

/-- Non-empty Fourier entropy `H_{≠∅}(f) = ∑_{S ≠ ∅} f̂(S)^2 log(1 / f̂(S)^2)`. -/
noncomputable def fourierEntropyNonempty {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, eta ((fourierCoeff f S) ^ 2)

/-- **`L^p`-Kraft Entropy Hölder Corollary (`lp_kraft_fei_holder_cor`)**:
    For every `ε ∈ (0, 1/2]` (`p = 2 - 2ε ∈ [1, 2)`):
    1. For EVERY `f : Cube n → ℝ` (normalized log `Var(f) / f̂(S)^2`):
       `∑_{S ≠ ∅} f̂(S)^2 log(e * Var(f) / f̂(S)^2) ≤ (C_{2 - 2ε})^{1 - ε} * Var(f)^ε * ∑_i I_i(f)^{1 - ε}`,
    2. For EVERY Boolean `f : Cube n → {-1, 1}` (unnormalized `fourierEntropyNonempty f`!):
       `fourierEntropyNonempty f ≤ C_Bool(ε) * Var(f)^ε * ∑_i I_i(f)^{1 - ε}`. -/
theorem lp_kraft_fei_holder_cor {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∀ {n : ℕ} (f : Cube n → ℝ),
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2) ≤
        (kraftFEIConst (2 - 2 * ε)) ^ (1 - ε) * (varNonempty f) ^ ε *
          ∑ i : Fin n, (influence i f) ^ (1 - ε)) ∧
    (∀ {n : ℕ} {f : Cube n → ℝ}, IsBoolean f →
      fourierEntropyNonempty f ≤
        ((2 : ℝ) ^ (2 / (2 - 2 * ε) - 1) *
          (kraftFEIConst (2 - 2 * ε) +
            (2 : ℝ) ^ (2 / (2 - 2 * ε) - 1) * (2 * Real.log 2 + 1) ^ (2 / (2 - 2 * ε)))) ^ (1 - ε) *
          (varNonempty f) ^ ε * ∑ i : Fin n, (influence i f) ^ (1 - ε)) := by
  set p := 2 - 2 * ε
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hp2 : p < 2 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hθ0 : 0 < 1 - ε := by linarith
  have hθ1 : 1 - ε < 1 := by linarith
  -- Finite Hölder helper with weights (1 - ε, ε)
  have hholder_step : ∀ {n : ℕ} (f : Cube n → ℝ) (g : Finset (Fin n) → ℝ)
      (hg_nn : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, 0 ≤ g S),
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 * g S ≤
        (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 * (g S) ^ (2 / p)) ^ (1 - ε) *
          (varNonempty f) ^ ε := by
    intro n f g hg_nn
    set NE := (univ : Finset (Finset (Fin n))).erase ∅
    set A := ∑ S ∈ NE, (fourierCoeff f S) ^ 2 * (g S) ^ (2 / p)
    set B := varNonempty f
    have hA_nn : 0 ≤ A := sum_nonneg fun S hS => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hg_nn S hS) _)
    have hB_nn : 0 ≤ B := varNonempty_nonneg f
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hzero : ∀ S ∈ NE, (fourierCoeff f S) ^ 2 * g S = 0 := by
        intro S hS
        have ht0 : (fourierCoeff f S) ^ 2 * (g S) ^ (2 / p) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun T hT =>
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hg_nn T hT) _)).mp hA0.symm S hS
        rcases mul_eq_zero.mp ht0 with h1 | h2
        · rw [h1, zero_mul]
        · have hg0 : g S = 0 := by
            by_contra hne
            have hpos : 0 < g S := lt_of_le_of_ne (hg_nn S hS) (Ne.symm hne)
            exact (Real.rpow_pos_of_pos hpos (2 / p)).ne' h2
          rw [hg0, mul_zero]
      rw [sum_eq_zero hzero]; exact mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)
    · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
      · have hzero : ∀ S ∈ NE, (fourierCoeff f S) ^ 2 * g S = 0 := by
          intro S hS
          have ht0 : (fourierCoeff f S) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (by rw [← varNonempty_eq]; exact hB0.symm) S hS
          rw [ht0, zero_mul]
        rw [sum_eq_zero hzero]; exact mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)
      · -- Young's inequality on normalized terms u_S = (c_S * g_S^(2/p)) / A, v_S = c_S / B
        have hyoung : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ (1 - ε) * v ^ ε ≤ (1 - ε) * u + ε * v := by
          intro u v hu hv
          rcases eq_or_lt_of_le hu with rfl | hupos
          · rw [Real.zero_rpow hθ0.ne', zero_mul]; nlinarith
          · rcases eq_or_lt_of_le hv with rfl | hvpos
            · rw [Real.zero_rpow hε0.ne', mul_zero]; nlinarith
            · set M := (1 - ε) * u + ε * v
              have hM_pos : 0 < M := by dsimp [M]; nlinarith
              have h1 := Real.log_le_sub_one_of_pos (div_pos hupos hM_pos)
              have h2 := Real.log_le_sub_one_of_pos (div_pos hvpos hM_pos)
              rw [Real.log_div hupos.ne' hM_pos.ne'] at h1
              rw [Real.log_div hvpos.ne' hM_pos.ne'] at h2
              have hsum : (1 - ε) * (u / M - 1) + ε * (v / M - 1) = 0 := by
                have hM : (1 - ε) * u + ε * v = M := rfl
                field_simp [hM_pos.ne']; linarith
              have hcomb : (1 - ε) * Real.log u + ε * Real.log v ≤ Real.log M := by
                have hm1 := mul_le_mul_of_nonneg_left h1 hθ0.le
                have hm2 := mul_le_mul_of_nonneg_left h2 hε0.le
                linarith
              have hexp := Real.exp_le_exp.mpr hcomb
              rw [Real.exp_log hM_pos, Real.exp_add, mul_comm (1 - ε), mul_comm ε,
                ← Real.rpow_def_of_pos hupos, ← Real.rpow_def_of_pos hvpos] at hexp
              exact hexp
        have hsum_le : ∑ S ∈ NE, ((fourierCoeff f S) ^ 2 * (g S) ^ (2 / p) / A) ^ (1 - ε) *
            ((fourierCoeff f S) ^ 2 / B) ^ ε ≤ 1 := by
          calc ∑ S ∈ NE, ((fourierCoeff f S) ^ 2 * (g S) ^ (2 / p) / A) ^ (1 - ε) *
                  ((fourierCoeff f S) ^ 2 / B) ^ ε
              ≤ ∑ S ∈ NE, ((1 - ε) * ((fourierCoeff f S) ^ 2 * (g S) ^ (2 / p) / A) +
                  ε * ((fourierCoeff f S) ^ 2 / B)) :=
                sum_le_sum fun S hS => hyoung _ _
                  (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hg_nn S hS) _)) hA_pos.le)
                  (div_nonneg (sq_nonneg _) hB_pos.le)
            _ = (1 - ε) * (A / A) + ε * (B / B) := by
                rw [Finset.sum_add_distrib, ← mul_sum, ← mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← varNonempty_eq]
            _ = 1 := by rw [div_self hA_pos.ne', div_self hB_pos.ne']; ring
        have hpt_eq : ∀ S ∈ NE, (fourierCoeff f S) ^ 2 * g S =
            A ^ (1 - ε) * B ^ ε *
              (((fourierCoeff f S) ^ 2 * (g S) ^ (2 / p) / A) ^ (1 - ε) * ((fourierCoeff f S) ^ 2 / B) ^ ε) := by
          intro S hS
          set c := (fourierCoeff f S) ^ 2
          rcases eq_or_lt_of_le (sq_nonneg (fourierCoeff f S)) with hc0 | hc_pos
          · dsimp [c]; rw [← hc0]; simp [Real.zero_rpow hθ0.ne', Real.zero_rpow hε0.ne']
          · rcases eq_or_lt_of_le (hg_nn S hS) with hg0 | hg_pos
            · rw [← hg0, mul_zero, Real.zero_rpow (by positivity), mul_zero, zero_div,
                Real.zero_rpow hθ0.ne', zero_mul, mul_zero]
            · rw [Real.div_rpow (mul_nonneg hc_pos.le (Real.rpow_nonneg hg_pos.le _)) hA_pos.le,
                Real.mul_rpow hc_pos.le (Real.rpow_nonneg hg_pos.le _),
                ← Real.rpow_mul hg_pos.le, Real.div_rpow hc_pos.le hB_pos.le]
              have hexp : 2 / p * (1 - ε) = 1 := by
                dsimp [p]
                have h1m : (1 - ε : ℝ) ≠ 0 := by linarith
                field_simp [h1m]
              rw [hexp, Real.rpow_one]
              have hc_comb : c ^ (1 - ε) * c ^ ε = c := by
                rw [← Real.rpow_add hc_pos]
                have h1 : 1 - ε + ε = 1 := by ring
                rw [h1, Real.rpow_one]
              have hA_ne : A ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
              have hB_ne : B ^ ε ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
              calc c * g S = (c ^ (1 - ε) * c ^ ε) * g S := by rw [hc_comb]
                _ = A ^ (1 - ε) * B ^ ε * (c ^ (1 - ε) * g S / A ^ (1 - ε) * (c ^ ε / B ^ ε)) := by
                    field_simp [hA_ne, hB_ne]
        calc ∑ S ∈ NE, (fourierCoeff f S) ^ 2 * g S
            = A ^ (1 - ε) * B ^ ε *
                ∑ S ∈ NE, ((fourierCoeff f S) ^ 2 * (g S) ^ (2 / p) / A) ^ (1 - ε) *
                  ((fourierCoeff f S) ^ 2 / B) ^ ε := by rw [mul_sum]; exact sum_congr rfl hpt_eq
          _ ≤ A ^ (1 - ε) * B ^ ε * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = A ^ (1 - ε) * B ^ ε := mul_one _
  constructor
  · -- Part 1: general f
    intro n f
    set Ip := ∑ i : Fin n, (influence i f) ^ (1 - ε)
    have hIp_eq : (∑ i : Fin n, (influence i f) ^ (p / 2)) = Ip := by
      have : p / 2 = 1 - ε := by dsimp [p]; ring
      rw [this]
    have hg_nn : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        0 ≤ (if fourierCoeff f S = 0 then 0 else Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) := by
      intro S hS; split_ifs with h0
      · exact le_rfl
      · have hc_pos : 0 < (fourierCoeff f S) ^ 2 := sq_pos_of_ne_zero h0
        have hc_le : (fourierCoeff f S) ^ 2 ≤ varNonempty f := by
          rw [varNonempty_eq]; exact single_le_sum (f := fun T => (fourierCoeff f T) ^ 2) (fun _ _ => sq_nonneg _) hS
        exact Real.log_nonneg ((one_le_div hc_pos).mpr (by nlinarith [Real.add_one_le_exp (1 : ℝ)]))
    have hh := hholder_step f (fun S => if fourierCoeff f S = 0 then 0 else
      Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) hg_nn
    have hlhs_eq : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2) =
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * (if fourierCoeff f S = 0 then 0 else
            Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) :=
      sum_congr rfl fun S _ => by split_ifs with h0 <;> simp [h0]
    have hpow_eq : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (if fourierCoeff f S = 0 then 0 else
            Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) ^ (2 / p) =
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) ^ (2 / p) :=
      sum_congr rfl fun S _ => by split_ifs with h0 <;> simp [h0]
    rw [hpow_eq] at hh
    rw [hlhs_eq]
    have hkraft := lp_kraft_fei_bound hp1 hp2 f
    rw [hIp_eq] at hkraft
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun S hS => by
        by_cases h0 : fourierCoeff f S = 0
        · simp [h0]
        · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by
            have h := hg_nn S hS; rw [if_neg h0] at h; exact h) _))
      hkraft hθ0.le
    rw [Real.mul_rpow (kraftFEIConst_pos hp1 hp2).le (Real.rpow_nonneg (sum_nonneg fun _ _ =>
        Real.rpow_nonneg (influence_nonneg _ _) _) _),
      ← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (influence_nonneg _ _) _)] at hpow
    have hexp : 2 / p * (1 - ε) = 1 := by
      have h1m : (1 - ε : ℝ) ≠ 0 := by linarith
      dsimp [p]
      field_simp [h1m]
    rw [hexp, Real.rpow_one] at hpow
    calc ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (fourierCoeff f S) ^ 2 * (if fourierCoeff f S = 0 then 0 else
              Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2))
        ≤ (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 * varNonempty f / (fourierCoeff f S) ^ 2)) ^ (2 / p)) ^ (1 - ε) *
            (varNonempty f) ^ ε := hh
      _ ≤ ((kraftFEIConst p) ^ (1 - ε) * Ip) * (varNonempty f) ^ ε :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (varNonempty_nonneg f) _)
      _ = (kraftFEIConst p) ^ (1 - ε) * (varNonempty f) ^ ε * Ip := by ring
  · -- Part 2: Boolean f
    intro n f hf
    set Ip := ∑ i : Fin n, (influence i f) ^ (1 - ε)
    have hIp_eq : (∑ i : Fin n, (influence i f) ^ (p / 2)) = Ip := by
      have : p / 2 = 1 - ε := by dsimp [p]; ring
      rw [this]
    have hparseval : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
      rw [parseval f]
      have hsq : ∀ x : Cube n, (f x) ^ 2 = 1 := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
      rw [expect_congr hsq, GrossLSICut.expect_const]
    have hfc_le1 : ∀ S : Finset (Fin n), (fourierCoeff f S) ^ 2 ≤ 1 := fun S =>
      le_trans (single_le_sum (f := fun T => (fourierCoeff f T) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ S))
        (le_of_eq hparseval)
    have hg_nn : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        0 ≤ (if fourierCoeff f S = 0 then 0 else Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) := by
      intro S _; split_ifs with h0
      · exact le_rfl
      · exact Real.log_nonneg ((one_le_div (sq_pos_of_ne_zero h0)).mpr (by linarith [hfc_le1 S, Real.add_one_le_exp (1 : ℝ)]))
    have hH_le : fourierEntropyNonempty f ≤
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * (if fourierCoeff f S = 0 then 0 else
            Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) := by
      unfold fourierEntropyNonempty
      refine sum_le_sum fun S _ => ?_
      by_cases h0 : fourierCoeff f S = 0
      · simp [h0, eta]
      · rw [if_neg h0]; unfold eta
        have hc_pos : 0 < (fourierCoeff f S) ^ 2 := sq_pos_of_ne_zero h0
        rw [Real.log_div (Real.exp_pos 1).ne' hc_pos.ne', Real.log_exp]
        nlinarith
    have hh := hholder_step f (fun S => if fourierCoeff f S = 0 then 0 else
      Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) hg_nn
    have hpow_eq : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        (fourierCoeff f S) ^ 2 * (if fourierCoeff f S = 0 then 0 else
            Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p) =
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p) :=
      sum_congr rfl fun S _ => by split_ifs with h0 <;> simp [h0]
    rw [hpow_eq] at hh
    have hkraft := lp_kraft_fei_bound_boolean hp1 hp2 hf
    rw [hIp_eq] at hkraft
    set CB := (2 : ℝ) ^ (2 / p - 1) * (kraftFEIConst p + (2 : ℝ) ^ (2 / p - 1) * (2 * Real.log 2 + 1) ^ (2 / p))
    have hCB_nn : 0 ≤ CB := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (kraftFEIConst_pos hp1 hp2).le (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _)))
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun S hS => by
        by_cases h0 : fourierCoeff f S = 0
        · simp [h0]
        · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by
            have h := hg_nn S hS; rw [if_neg h0] at h; exact h) _))
      hkraft hθ0.le
    rw [Real.mul_rpow hCB_nn (Real.rpow_nonneg (sum_nonneg fun _ _ =>
        Real.rpow_nonneg (influence_nonneg _ _) _) _),
      ← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (influence_nonneg _ _) _)] at hpow
    have hexp : 2 / p * (1 - ε) = 1 := by
      have h1m : (1 - ε : ℝ) ≠ 0 := by linarith
      dsimp [p]
      field_simp [h1m]
    rw [hexp, Real.rpow_one] at hpow
    calc fourierEntropyNonempty f
        ≤ (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (fourierCoeff f S) ^ 2 * (Real.log (Real.exp 1 / (fourierCoeff f S) ^ 2)) ^ (2 / p)) ^ (1 - ε) *
            (varNonempty f) ^ ε := le_trans hH_le hh
      _ ≤ (CB ^ (1 - ε) * Ip) * (varNonempty f) ^ ε :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (varNonempty_nonneg f) _)
      _ = CB ^ (1 - ε) * (varNonempty f) ^ ε * Ip := by ring

/-- Exact Fourier coefficients of `weightedHodge w u i`. -/
lemma fourierCoeff_weightedHodge {n : ℕ} (w : Fin n → ℝ) (u : Cube n → ℝ)
    (i : Fin n) (S : Finset (Fin n)) :
    GrossLSICut.fourierCoeff (weightedHodge w u i) S =
      if i ∈ S then (w i / (∑ j ∈ S, w j)) * GrossLSICut.fourierCoeff u S else 0 := by
  unfold GrossLSICut.fourierCoeff weightedHodge
  have hpt : ∀ x : Cube n,
      (∑ T ∈ univ.filter (fun T : Finset (Fin n) => i ∈ T),
        (w i / (∑ j ∈ T, w j)) * fourierCoeff u T * walsh T x) * walsh S x =
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) => i ∈ T),
        ((w i / (∑ j ∈ T, w j)) * fourierCoeff u T) * (walsh T x * walsh S x) := fun x => by
    rw [Finset.sum_mul]; exact sum_congr rfl fun T _ => by ring
  rw [expect_congr hpt, expect_sum]
  have hterm : ∀ T ∈ univ.filter (fun T : Finset (Fin n) => i ∈ T),
      expect (fun x : Cube n => ((w i / (∑ j ∈ T, w j)) * fourierCoeff u T) * (walsh T x * walsh S x)) =
      if T = S then (w i / (∑ j ∈ T, w j)) * fourierCoeff u T else 0 := fun T _ => by
    rw [expect_const_mul, walsh_orthonormal T S]; split_ifs <;> ring
  rw [sum_congr rfl hterm]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.sum_eq_single S]
    · rw [if_pos rfl]; rfl
    · intro T _ hTS; simp [hTS]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_univ S, hi⟩) h
  · rw [if_neg hi]
    refine sum_eq_zero fun T hT => ?_
    have hTS : T ≠ S := fun h => hi (h ▸ (mem_filter.mp hT).2)
    simp [hTS]

/-- Exact `v`-weighted `L²` energy identity for `weightedHodge (fun j => 1 / v j) u`:
    `∑ i, v i * 𝔼[(φ_i)^2] = ∑_{S ≠ ∅} û(S)^2 / L_v(S)`. -/
lemma weightedHodge_l2_energy_eq {n : ℕ} {v : Fin n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (u : Cube n → ℝ) :
    ∑ i : Fin n, v i * expect (fun x => (weightedHodge (fun j => 1 / v j) u i x) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff u S) ^ 2 / kraftLen v S := by
  let w : Fin n → ℝ := fun j => 1 / v j
  have hparse : ∀ i : Fin n, expect (fun x => (weightedHodge w u i x) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        if i ∈ S then (w i / kraftLen v S) ^ 2 * (fourierCoeff u S) ^ 2 else 0 := by
    intro i
    rw [← parseval (weightedHodge w u i)]
    have h0 : (GrossLSICut.fourierCoeff (weightedHodge w u i) ∅) ^ 2 = 0 := by
      rw [fourierCoeff_weightedHodge]; simp only [notMem_empty, ↓reduceIte]; norm_num
    rw [← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset (Fin n))), h0, add_zero]
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_weightedHodge]
    split_ifs
    · unfold kraftLen; dsimp [w]; ring
    · norm_num
  change ∑ i : Fin n, v i * expect (fun x => (weightedHodge w u i x) ^ 2) = _
  simp_rw [hparse, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  have hSne : S ≠ ∅ := (mem_erase.mp hS).1
  obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hSne
  have hL_pos : 0 < kraftLen v S :=
    lt_of_lt_of_le (div_pos one_pos (hv_pos i₀))
      (single_le_sum (f := fun j => 1 / v j) (fun j _ => div_nonneg zero_le_one (hv_pos j).le) hi₀)
  have hterm : ∀ i : Fin n, v i * (if i ∈ S then (w i / kraftLen v S) ^ 2 * (fourierCoeff u S) ^ 2 else 0) =
      (if i ∈ S then 1 / v i else 0) * ((fourierCoeff u S) ^ 2 / (kraftLen v S) ^ 2) := by
    intro i; split_ifs
    · dsimp [w]; field_simp [(hv_pos i).ne', hL_pos.ne']
    · ring
  rw [sum_congr rfl (fun i _ => hterm i), ← sum_mul]
  have hfilt : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
  have hsum_L : ∑ i : Fin n, (if i ∈ S then 1 / v i else 0) = kraftLen v S := by
    rw [← sum_filter, hfilt]; rfl
  rw [hsum_L]; field_simp [hL_pos.ne']

/-- **Weighted Hodge Kraft-Family Routing Bound (`hodge_kraft_family_bound`):**
    For every `p ∈ [1, 2)`, `a_p = (3 / 2) * A_p`, every `v : Fin n → ℝ` with `v_i > 0` and
    `∑ (v i)^{r_*} ≤ 1`, every `u : Cube n → ℝ`, and every `β > 0` with `∀ S, (û(S))^2 ≤ β`
    (in particular `β = 1` whenever `‖û‖_∞ ≤ 1`):
    `∑ i, v i * 𝔼[(weightedHodge (1/v) u i)^2] ≤ a_p^{2/p} * ∑_{S ≠ ∅} û(S)^2 / (log(e * β / û(S)^2))^{2/p} + 3 exp(1 - A_p/2) β`. -/
theorem hodge_kraft_family_bound {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {v : Fin n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_sum : ∑ i : Fin n, (v i) ^ kraftRStar p ≤ 1)
    {u : Cube n → ℝ} {β : ℝ} (hβ0 : 0 < β) (hu_hat : ∀ S, (fourierCoeff u S) ^ 2 ≤ β) :
    ∑ i : Fin n, v i * expect (fun x => (weightedHodge (fun j => 1 / v j) u i x) ^ 2) ≤
      ((3 / 2) * kraftAp p) ^ (2 / p) *
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ (2 / p) +
      3 * Real.exp (1 - kraftAp p / 2) * β := by
  have hp_pos : 0 < p := by linarith
  have h2mp_pos : 0 < 2 - p := by linarith
  set A := kraftAp p
  set a := (3 / 2) * A
  have hA_pos : 0 < A := by
    dsimp [A, kraftAp]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  rw [weightedHodge_l2_energy_eq hv_pos u]
  have hpt : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
      (fourierCoeff u S) ^ 2 / kraftLen v S ≤
      a ^ (2 / p) * ((fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ (2 / p)) +
      Real.exp 1 * β * Real.exp (-a * (kraftLen v S) ^ (p / 2)) := by
    intro S hS
    set c := (fourierCoeff u S) ^ 2
    by_cases hc0 : c = 0
    · rw [hc0, zero_div, zero_div, mul_zero, zero_add]; positivity
    have hc_pos : 0 < c := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc0)
    have hc_le_β : c ≤ β := hu_hat S
    have hL_ge1 : 1 ≤ kraftLen v S := kraftLen_ge_one hp1 hp2 hv_pos hv_sum (mem_erase.mp hS).1
    have hL_pos : 0 < kraftLen v S := by linarith
    set M := Real.log (Real.exp 1 * β / c)
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hβ0).ne' hc_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hβ0.ne', Real.log_exp]
      have hlog_ge : 0 ≤ Real.log β - Real.log c := sub_nonneg.mpr (Real.log_le_log hc_pos hc_le_β)
      linarith
    have hM_pos : 0 < M := by linarith
    by_cases hcase : M ≤ a * (kraftLen v S) ^ (p / 2)
    · have hpow := Real.rpow_le_rpow hM_pos.le hcase (by positivity : (0 : ℝ) ≤ 2 / p)
      rw [Real.mul_rpow ha_pos.le (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le] at hpow
      have heq : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
      rw [heq, Real.rpow_one] at hpow
      have hMr_pos : 0 < M ^ (2 / p) := Real.rpow_pos_of_pos hM_pos _
      have hdiv_le : c / kraftLen v S ≤ a ^ (2 / p) * (c / M ^ (2 / p)) := by
        rw [div_le_iff₀ hL_pos]
        have h1 : c * M ^ (2 / p) ≤ c * (a ^ (2 / p) * kraftLen v S) :=
          mul_le_mul_of_nonneg_left hpow hc_pos.le
        have h2 : c ≤ c * (a ^ (2 / p) * kraftLen v S) / M ^ (2 / p) := (le_div_iff₀ hMr_pos).mpr h1
        refine le_trans h2 (le_of_eq ?_)
        ring
      have h2 : 0 ≤ Real.exp 1 * β * Real.exp (-a * (kraftLen v S) ^ (p / 2)) := by positivity
      linarith
    · have hlt : a * (kraftLen v S) ^ (p / 2) < M := not_le.mp hcase
      have hc_le : c ≤ Real.exp 1 * β * Real.exp (-a * (kraftLen v S) ^ (p / 2)) := by
        have h1 : Real.exp (a * (kraftLen v S) ^ (p / 2)) ≤ Real.exp M := Real.exp_le_exp.mpr hlt.le
        rw [Real.exp_log (div_pos (mul_pos (Real.exp_pos 1) hβ0) hc_pos)] at h1
        have h2 : c * Real.exp (a * (kraftLen v S) ^ (p / 2)) ≤ Real.exp 1 * β := by
          have := (le_div_iff₀ hc_pos).mp h1; linarith
        rw [neg_mul, Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
        exact h2
      have hdiv_le : c / kraftLen v S ≤ c := div_le_self hc_pos.le hL_ge1
      have h1 : 0 ≤ a ^ (2 / p) * (c / M ^ (2 / p)) := by positivity
      linarith
  calc ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff u S) ^ 2 / kraftLen v S
      ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (a ^ (2 / p) * ((fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ (2 / p)) +
           Real.exp 1 * β * Real.exp (-a * (kraftLen v S) ^ (p / 2))) :=
        sum_le_sum hpt
    _ = a ^ (2 / p) *
          (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ (2 / p)) +
        Real.exp 1 * β *
          (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            Real.exp (-a * (kraftLen v S) ^ (p / 2))) := by
        rw [Finset.sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ a ^ (2 / p) *
          (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ (2 / p)) +
        Real.exp 1 * β * (3 * Real.exp (-A / 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (kraft_weighted_exp_sum hp1 hp2 hv_pos hv_sum)
          (mul_nonneg (Real.exp_pos 1).le hβ0.le))
    _ = a ^ (2 / p) *
          (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
            (fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ (2 / p)) +
        3 * Real.exp (1 - A / 2) * β := by
        have hexp : Real.exp 1 * Real.exp (-A / 2) = Real.exp (1 - A / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hr : Real.exp 1 * β * (3 * Real.exp (-A / 2)) = 3 * Real.exp (1 - A / 2) * β := by
          calc Real.exp 1 * β * (3 * Real.exp (-A / 2))
              = 3 * (Real.exp 1 * Real.exp (-A / 2)) * β := by ring
            _ = 3 * Real.exp (1 - A / 2) * β := by rw [hexp]
        rw [hr]

/-- **Quadratic-Log Hodge Minimax Bound (`hodge_quad_minimax_bound`):**
    `p = 1` specialization (`r_* = 1`, `A_1 = 2 / √e`, `a_1 = 3 / √e`, `a_1^2 = 9 / e`):
    for every `v` in the positive simplex (`v_i > 0`, `∑ v_i ≤ 1`), every `u`, and every `β > 0`
    with `∀ S, û(S)^2 ≤ β`:
    `∑ i, v i * 𝔼[(weightedHodge (1/v) u i)^2] ≤ (9 / e) * ∑_{S ≠ ∅} û(S)^2 / (log(e * β / û(S)^2))^2 + 3 exp(1 - 1 / √e) β`. -/
theorem hodge_quad_minimax_bound {n : ℕ} {v : Fin n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv_sum : ∑ i : Fin n, v i ≤ 1) {u : Cube n → ℝ} {β : ℝ} (hβ0 : 0 < β)
    (hu_hat : ∀ S, (fourierCoeff u S) ^ 2 ≤ β) :
    ∑ i : Fin n, v i * expect (fun x => (weightedHodge (fun j => 1 / v j) u i x) ^ 2) ≤
      (9 / Real.exp 1) *
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
          (fourierCoeff u S) ^ 2 / (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ 2 +
      3 * Real.exp (1 - 1 / Real.sqrt (Real.exp 1)) * β := by
  have hr1 : kraftRStar 1 = 1 := by unfold kraftRStar; norm_num
  have hA1 : kraftAp 1 = 2 / Real.sqrt (Real.exp 1) := by
    unfold kraftAp
    have h1 : (1 : ℝ) / (Real.exp 1 * (2 - 1)) = (Real.exp 1)⁻¹ := by ring
    rw [h1, Real.inv_rpow (Real.exp_pos 1).le, ← Real.sqrt_eq_rpow]
    ring
  have hv_sum' : ∑ i : Fin n, (v i) ^ kraftRStar 1 ≤ 1 := by
    rw [hr1]; simpa [Real.rpow_one] using hv_sum
  have h := hodge_kraft_family_bound (p := 1) le_rfl (by norm_num) hv_pos hv_sum' hβ0 hu_hat
  have ha1_sq : ((3 / 2 : ℝ) * kraftAp 1) ^ ((2 : ℝ) / 1) = 9 / Real.exp 1 := by
    rw [hA1, div_one, Real.rpow_two]
    have h1 : (3 / 2 : ℝ) * (2 / Real.sqrt (Real.exp 1)) = 3 / Real.sqrt (Real.exp 1) := by ring
    rw [h1, div_pow, Real.sq_sqrt (Real.exp_pos 1).le]; norm_num
  have hlog_sq : ∀ S : Finset (Fin n),
      (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ ((2 : ℝ) / 1) =
      (Real.log (Real.exp 1 * β / (fourierCoeff u S) ^ 2)) ^ 2 := fun S => by
    rw [div_one, Real.rpow_two]
  have hexp1 : 1 - kraftAp 1 / 2 = 1 - 1 / Real.sqrt (Real.exp 1) := by rw [hA1]; ring
  rw [ha1_sq, hexp1] at h
  simp_rw [hlog_sq] at h
  exact h

/-! ## Part II. Physical-Tail Routing Bound  -/

/-- **Physical-Tail Routing Bound (`optBB_le_two_physical_tail`):**
    For every mean-zero `u : Cube n → ℝ` and every `C ≥ 0`:
    `optBB u C ≤ 2 * 𝔼[max 0 (|u x| - C)]`. -/
theorem optBB_le_two_physical_tail {n : ℕ} {u : Cube n → ℝ} (hmean : expect u = 0)
    {C : ℝ} (hC : 0 ≤ C) :
    optBB u C ≤ 2 * expect (fun x => max 0 (|u x| - C)) := by
  let w : Cube n → ℝ := fun x => max (-C) (min C (u x))
  have hw_cap : ∀ x : Cube n, |w x| ≤ C := fun x => by
    dsimp [w]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hdiff_eq : ∀ x : Cube n, |u x - w x| = max 0 (|u x| - C) := by
    intro x; dsimp [w]
    by_cases h1 : C ≤ u x
    · have hm1 : min C (u x) = C := min_eq_left h1
      have hm2 : max (-C) C = C := max_eq_right (by linarith)
      rw [hm1, hm2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    · by_cases h2 : u x ≤ -C
      · have hm1 : min C (u x) = u x := min_eq_right (by linarith)
        have hm2 : max (-C) (u x) = -C := max_eq_left h2
        rw [hm1, hm2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · have hm1 : min C (u x) = u x := min_eq_right (le_of_not_ge h1)
        have hm2 : max (-C) (u x) = u x := max_eq_right (le_of_not_ge h2)
        have habs : |u x| ≤ C := abs_le.mpr ⟨le_of_not_ge h2, le_of_not_ge h1⟩
        rw [hm1, hm2, sub_self, abs_zero, max_eq_left (by linarith)]
  have hopt := optBB_le_expect_abs (u := u) (C := C)
    (isEdgeField_martingaleField w) (martingaleField_abs_le hw_cap)
  have hres : ∀ x : Cube n, |u x - edgeDiv (martingaleField w) x| ≤ |u x - w x| + |expect w| := fun x => by
    rw [edgeDiv_martingaleField w x]
    have : u x - (w x - expect w) = (u x - w x) + expect w := by ring
    rw [this]; exact abs_add_le _ _
  have hexp_w_le : |expect w| ≤ expect (fun x => |u x - w x|) := by
    have hmean_diff : expect w = expect (fun x => w x - u x) := by
      rw [expect_sub, hmean, sub_zero]
    rw [hmean_diff]
    calc |expect (fun x => w x - u x)|
        ≤ expect (fun x => |w x - u x|) := by
          unfold GrossLSICut.expect
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = expect (fun x => |u x - w x|) := expect_congr fun x => abs_sub_comm _ _
  calc optBB u C
      ≤ expect (fun x => |u x - edgeDiv (martingaleField w) x|) := hopt
    _ ≤ expect (fun x => |u x - w x| + |expect w|) := expect_mono hres
    _ = expect (fun x => |u x - w x|) + |expect w| := by rw [expect_add, GrossLSICut.expect_const]
    _ ≤ expect (fun x => |u x - w x|) + expect (fun x => |u x - w x|) := add_le_add le_rfl hexp_w_le
    _ = 2 * expect (fun x => max 0 (|u x| - C)) := by rw [expect_congr hdiff_eq]; ring

/-! ## Part III. Exact `L^∞`-Minimax Field vs `Ω(√r)` Positive-Hodge Barrier on `Addressing`  -/

/-- Canonical bijection `Cube r ≃ Fin (2 ^ r)`. -/
noncomputable def cubeEquivFin (r : ℕ) : Cube r ≃ Fin (2 ^ r) :=
  Fintype.equivFinOfCardEq (by simp [Cube])

/-- Left (address) and right (data) projections of `Cube (r + 2 ^ r)`. -/
def addrLeft {r : ℕ} (x : Cube (r + 2 ^ r)) : Cube r := fun j => x (Fin.castAdd (2 ^ r) j)
def addrRight {r : ℕ} (x : Cube (r + 2 ^ r)) : Cube (2 ^ r) := fun a => x (Fin.natAdd r a)

/-- Join `(z, y) : Cube r × Cube (2 ^ r)` into `Cube (r + 2 ^ r)`. -/
def addrJoin {r : ℕ} (z : Cube r) (y : Cube (2 ^ r)) : Cube (r + 2 ^ r) := Fin.addCases z y

def addrSplitEquiv (r : ℕ) : Cube (r + 2 ^ r) ≃ Cube r × Cube (2 ^ r) where
  toFun x := (addrLeft x, addrRight x)
  invFun p := addrJoin p.1 p.2
  left_inv x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun a => ?_) i
    · simp [addrJoin, addrLeft]
    · simp [addrJoin, addrRight]
  right_inv p := by
    ext i
    · simp [addrJoin, addrLeft]
    · simp [addrJoin, addrRight]

lemma expect_addr_prod {r : ℕ} (f : Cube r → ℝ) (g : Cube (2 ^ r) → ℝ) :
    expect (fun x : Cube (r + 2 ^ r) => f (addrLeft x) * g (addrRight x)) =
      expect f * expect g := by
  unfold GrossLSICut.expect
  have hsum : ∑ x : Cube (r + 2 ^ r), f (addrLeft x) * g (addrRight x) =
      (∑ z : Cube r, f z) * (∑ y : Cube (2 ^ r), g y) := by
    have h1 := Fintype.sum_equiv (addrSplitEquiv r)
      (fun x => f (addrLeft x) * g (addrRight x)) (fun p => f p.1 * g p.2) (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, pow_add, div_mul_div_comm]

lemma addrLeft_flipCoord_castAdd {r : ℕ} (x : Cube (r + 2 ^ r)) (j : Fin r) :
    addrLeft (flipCoord x (Fin.castAdd (2 ^ r) j)) = flipCoord (addrLeft x) j := by
  ext k; dsimp [addrLeft, flipCoord]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : Fin.castAdd (2 ^ r) k ≠ Fin.castAdd (2 ^ r) j := fun h => hkj (Fin.castAdd_injective r (2 ^ r) h)
    simp [addrLeft, Function.update_of_ne hne, Function.update_of_ne hkj]

lemma addrRight_flipCoord_castAdd {r : ℕ} (x : Cube (r + 2 ^ r)) (j : Fin r) :
    addrRight (flipCoord x (Fin.castAdd (2 ^ r) j)) = addrRight x := by
  ext a; dsimp [addrRight, flipCoord]
  have hne : Fin.natAdd r a ≠ Fin.castAdd (2 ^ r) j := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [Function.update_of_ne hne]

lemma addrLeft_flipCoord_natAdd {r : ℕ} (x : Cube (r + 2 ^ r)) (a : Fin (2 ^ r)) :
    addrLeft (flipCoord x (Fin.natAdd r a)) = addrLeft x := by
  ext j; dsimp [addrLeft, flipCoord]
  have hne : Fin.castAdd (2 ^ r) j ≠ Fin.natAdd r a := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [Function.update_of_ne hne]

lemma addrRight_flipCoord_natAdd {r : ℕ} (x : Cube (r + 2 ^ r)) (a : Fin (2 ^ r)) :
    addrRight (flipCoord x (Fin.natAdd r a)) = flipCoord (addrRight x) a := by
  ext b; dsimp [addrRight, flipCoord]
  by_cases hba : b = a
  · subst hba; simp
  · have hne : Fin.natAdd r b ≠ Fin.natAdd r a := fun h => hba (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    simp [addrRight, Function.update_of_ne hne, Function.update_of_ne hba]

/-- Hamming distance between two points of `Cube r`. -/
def hamDist {r : ℕ} (z₁ z₂ : Cube r) : ℕ :=
  (univ.filter (fun j : Fin r => z₁ j ≠ z₂ j)).card

lemma hamDist_flipCoord_eq_one {r : ℕ} (z : Cube r) (j : Fin r) :
    hamDist z (flipCoord z j) = 1 := by
  unfold hamDist
  have hfilt : univ.filter (fun k : Fin r => z k ≠ flipCoord z j k) = {j} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hne⟩
      by_contra hkj
      exact hne (by simp [flipCoord, Function.update_of_ne hkj])
    · rintro rfl
      refine ⟨mem_univ k, ?_⟩
      simp only [flipCoord, Function.update_self]
      cases z k <;> decide
  rw [hfilt, card_singleton]

lemma hamDist_eq_one_iff_exists_flipCoord {r : ℕ} (z₁ z₂ : Cube r) :
    hamDist z₁ z₂ = 1 ↔ ∃ j : Fin r, z₂ = flipCoord z₁ j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    refine ⟨j, ?_⟩
    ext k
    have hmem : k ∈ univ.filter (fun i : Fin r => z₁ i ≠ z₂ i) ↔ k = j := by rw [hj, mem_singleton]
    simp only [mem_filter, mem_univ, true_and] at hmem
    by_cases hkj : k = j
    · subst hkj
      have hne : z₁ k ≠ z₂ k := hmem.mpr rfl
      simp only [flipCoord, Function.update_self]
      cases h1 : z₁ k <;> cases h2 : z₂ k <;> simp_all
    · have heq : z₁ k = z₂ k := by_contra fun hne => hkj (hmem.mp hne)
      simp [flipCoord, Function.update_of_ne hkj, heq]
  · rintro ⟨j, rfl⟩
    exact hamDist_flipCoord_eq_one z₁ j

/-- Scaled Addressing demand `u_r(z, y) = A * y_z` on `Cube (r + 2 ^ r)`. -/
noncomputable def addrDemand (r : ℕ) (A : ℝ) (x : Cube (r + 2 ^ r)) : ℝ :=
  A * bitSign (addrRight x (cubeEquivFin r (addrLeft x)))

/-- Explicit signed-weight radius-1 edge field `φ*` attaining the exact global `L^∞` optimum
    `2 * A / (r + 2)` on `addrDemand r A`. -/
noncomputable def addrOptField (r : ℕ) (A : ℝ) : EdgeField (r + 2 ^ r) :=
  Fin.addCases
    (fun j x => (A / ((r : ℝ) + 2)) *
      (bitSign (addrRight x (cubeEquivFin r (addrLeft x))) -
       bitSign (addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j)))))
    (fun a x =>
      (if addrLeft x = (cubeEquivFin r).symm a then 2 * A / ((r : ℝ) + 2)
       else if hamDist (addrLeft x) ((cubeEquivFin r).symm a) = 1 then A / ((r : ℝ) + 2)
       else 0) * bitSign (addrRight x a))

lemma addrDemand_expect_zero (r : ℕ) (A : ℝ) : expect (addrDemand r A) = 0 := by
  have hrepr : ∀ x : Cube (r + 2 ^ r), addrDemand r A x =
      ∑ a : Fin (2 ^ r), (if cubeEquivFin r (addrLeft x) = a then A else 0) * bitSign (addrRight x a) := by
    intro x; unfold addrDemand
    rw [Finset.sum_eq_single (cubeEquivFin r (addrLeft x))]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [expect_congr hrepr, expect_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [expect_addr_prod (fun z => if cubeEquivFin r z = a then A else 0) (fun y => bitSign (y a))]
  have hbit0 : expect (fun y : Cube (2 ^ r) => bitSign (y a)) = 0 := by
    have hneg : expect (fun y : Cube (2 ^ r) => bitSign (y a)) = -expect (fun y : Cube (2 ^ r) => bitSign (y a)) := by
      conv_lhs => rw [← expect_flipCoord a]
      rw [← expect_neg]
      refine expect_congr fun y => ?_
      simp only [flipCoord, Function.update_self]; cases y a <;> simp [bitSign]
    linarith
  rw [hbit0, mul_zero]

/-- **Exact L^∞-Minimax Routing Field on Addressing (`addressing_exact_linf_field`):**
    On `addrDemand r A` (`A ≥ 0`), the explicit radius-1 field `addrOptField r A` satisfies:
    1. `IsEdgeField (addrOptField r A)`,
    2. `∀ x, edgeDiv (addrOptField r A) x = addrDemand r A x`,
    3. `CapBounded (2 * A / (r + 2)) (addrOptField r A)` (hence `optBB (addrDemand r A) (2 * A / (r + 2)) = 0`),
    4. **Exact Global `L^∞`-Minimax Optimality:** For every `C ≥ 0`,
       `A - C * ((r + 2) / 2) ≤ optBB (addrDemand r A) C`; in particular, EVERY edge field `φ`
       with `edgeDiv φ = addrDemand r A` and `CapBounded C φ` obeys `2 * A / (r + 2) ≤ C`! -/
theorem addressing_exact_linf_field (r : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    IsEdgeField (addrOptField r A) ∧
    (∀ x : Cube (r + 2 ^ r), edgeDiv (addrOptField r A) x = addrDemand r A x) ∧
    CapBounded (2 * A / ((r : ℝ) + 2)) (addrOptField r A) ∧
    optBB (addrDemand r A) (2 * A / ((r : ℝ) + 2)) = 0 ∧
    (∀ C : ℝ, 0 ≤ C → A - C * (((r : ℝ) + 2) / 2) ≤ optBB (addrDemand r A) C) := by
  have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  -- 1. IsEdgeField
  have hisEdge : IsEdgeField (addrOptField r A) := by
    intro i x
    refine Fin.addCases (fun j => ?_) (fun a => ?_) i
    · unfold addrOptField
      simp only [Fin.addCases_left, addrLeft_flipCoord_castAdd, addrRight_flipCoord_castAdd, flipCoord_involutive]
      ring
    · unfold addrOptField
      simp only [Fin.addCases_right, addrLeft_flipCoord_natAdd, addrRight_flipCoord_natAdd]
      have hbit : bitSign (flipCoord (addrRight x) a a) = -bitSign (addrRight x a) := by
        simp only [flipCoord, Function.update_self]; cases addrRight x a <;> simp [bitSign]
      rw [hbit]; ring
  -- 2. Exact divergence edgeDiv (addrOptField r A) x = addrDemand r A x
  have hdiv : ∀ x : Cube (r + 2 ^ r), edgeDiv (addrOptField r A) x = addrDemand r A x := by
    intro x
    unfold edgeDiv
    rw [Fin.sum_univ_add]
    simp only [addrOptField, Fin.addCases_left, Fin.addCases_right]
    set z := addrLeft x
    set y := addrRight x
    set c := A / ((r : ℝ) + 2)
    have hleft : ∑ j : Fin r, c * (bitSign (y (cubeEquivFin r z)) - bitSign (y (cubeEquivFin r (flipCoord z j)))) =
        (r : ℝ) * c * bitSign (y (cubeEquivFin r z)) -
        c * ∑ j : Fin r, bitSign (y (cubeEquivFin r (flipCoord z j))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      ring
    have hright : ∑ a : Fin (2 ^ r),
        (if z = (cubeEquivFin r).symm a then 2 * A / ((r : ℝ) + 2)
         else if hamDist z ((cubeEquivFin r).symm a) = 1 then A / ((r : ℝ) + 2)
         else 0) * bitSign (y a) =
        2 * c * bitSign (y (cubeEquivFin r z)) +
        c * ∑ j : Fin r, bitSign (y (cubeEquivFin r (flipCoord z j))) := by
      let a0 : Fin (2 ^ r) := cubeEquivFin r z
      let N1 : Finset (Fin (2 ^ r)) := univ.filter (fun a => hamDist z ((cubeEquivFin r).symm a) = 1)
      have ha0_notN1 : a0 ∉ N1 := by
        simp only [N1, a0, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        have h0 : hamDist z z = 0 := by unfold hamDist; simp
        omega
      have hsub : ∑ a : Fin (2 ^ r),
          (if z = (cubeEquivFin r).symm a then 2 * A / ((r : ℝ) + 2)
           else if hamDist z ((cubeEquivFin r).symm a) = 1 then A / ((r : ℝ) + 2)
           else 0) * bitSign (y a) =
          ∑ a ∈ insert a0 N1,
            (if z = (cubeEquivFin r).symm a then 2 * A / ((r : ℝ) + 2)
             else if hamDist z ((cubeEquivFin r).symm a) = 1 then A / ((r : ℝ) + 2)
             else 0) * bitSign (y a) := by
        symm
        refine sum_subset (subset_univ _) fun a _ hnot => ?_
        have hne : z ≠ (cubeEquivFin r).symm a := fun h =>
          hnot (mem_insert_self a0 N1 |> fun _ => by
            have : a = a0 := by dsimp [a0]; rw [h, Equiv.apply_symm_apply]
            exact this ▸ mem_insert_self a0 N1)
        have hdist : hamDist z ((cubeEquivFin r).symm a) ≠ 1 := fun h =>
          hnot (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ a, h⟩))
        simp [hne, hdist]
      rw [hsub, Finset.sum_insert ha0_notN1]
      have hterm0 : (if z = (cubeEquivFin r).symm a0 then 2 * A / ((r : ℝ) + 2)
          else if hamDist z ((cubeEquivFin r).symm a0) = 1 then A / ((r : ℝ) + 2) else 0) * bitSign (y a0) =
          2 * c * bitSign (y a0) := by
        have hz0 : z = (cubeEquivFin r).symm a0 := (Equiv.symm_apply_apply (cubeEquivFin r) z).symm
        rw [if_pos hz0]; dsimp [c]; ring
      have htermN1 : ∑ a ∈ N1,
          (if z = (cubeEquivFin r).symm a then 2 * A / ((r : ℝ) + 2)
           else if hamDist z ((cubeEquivFin r).symm a) = 1 then A / ((r : ℝ) + 2) else 0) * bitSign (y a) =
          c * ∑ j : Fin r, bitSign (y (cubeEquivFin r (flipCoord z j))) := by
        rw [mul_sum]
        symm
        refine Finset.sum_bij (fun j _ => cubeEquivFin r (flipCoord z j)) ?_ ?_ ?_ ?_
        · intro j _
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]; exact hamDist_flipCoord_eq_one z j
        · intro j₁ _ j₂ _ hEq
          have hflip := (cubeEquivFin r).injective hEq
          by_contra hne
          have h1 : flipCoord z j₁ j₁ = flipCoord z j₂ j₁ := congrFun hflip j₁
          simp only [flipCoord, Function.update_self, Function.update_of_ne hne] at h1
          cases h : z j₁ <;> simp_all
        · intro a ha
          have hd1 : hamDist z ((cubeEquivFin r).symm a) = 1 := (mem_filter.mp ha).2
          obtain ⟨j, hj⟩ := (hamDist_eq_one_iff_exists_flipCoord z ((cubeEquivFin r).symm a)).mp hd1
          refine ⟨j, mem_univ j, ?_⟩
          rw [← hj, Equiv.apply_symm_apply]
        · intro j _
          have hne : z ≠ (cubeEquivFin r).symm (cubeEquivFin r (flipCoord z j)) := by
            rw [Equiv.symm_apply_apply]
            intro hEq
            have h1 := congrFun hEq j
            simp only [flipCoord, Function.update_self] at h1
            cases h : z j <;> rw [h] at h1 <;> simp at h1
          have hd1 : hamDist z ((cubeEquivFin r).symm (cubeEquivFin r (flipCoord z j))) = 1 := by
            rw [Equiv.symm_apply_apply]; exact hamDist_flipCoord_eq_one z j
          rw [if_neg hne, if_pos hd1]
      rw [hterm0, htermN1]
    rw [hleft, hright]
    unfold addrDemand
    dsimp [c, z, y]
    field_simp [hr2_pos.ne']; ring
  -- 3. CapBounded (2 * A / (r + 2))
  have hcap : CapBounded (2 * A / ((r : ℝ) + 2)) (addrOptField r A) := by
    intro i x
    refine Fin.addCases (fun j => ?_) (fun a => ?_) i
    · unfold addrOptField; simp only [Fin.addCases_left, abs_mul]
      have h1 : |A / ((r : ℝ) + 2)| = A / ((r : ℝ) + 2) := abs_of_nonneg (div_nonneg hA hr2_pos.le)
      have h2 : |bitSign (addrRight x (cubeEquivFin r (addrLeft x))) -
          bitSign (addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j)))| ≤ 2 := by
        cases addrRight x (cubeEquivFin r (addrLeft x)) <;>
          cases addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j)) <;> norm_num [bitSign]
      rw [h1]
      calc A / ((r : ℝ) + 2) * |bitSign _ - bitSign _| ≤ A / ((r : ℝ) + 2) * 2 :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg hA hr2_pos.le)
        _ = 2 * A / ((r : ℝ) + 2) := by ring
    · unfold addrOptField; simp only [Fin.addCases_right, abs_mul]
      have hbit : |bitSign (addrRight x a)| = 1 := by cases addrRight x a <;> simp [bitSign]
      rw [hbit, mul_one]
      split_ifs
      · rw [abs_of_nonneg (div_nonneg (by linarith) hr2_pos.le)]
      · rw [abs_of_nonneg (div_nonneg hA hr2_pos.le)]
        exact div_le_div_of_nonneg_right (by linarith) hr2_pos.le
      · rw [abs_zero]; exact div_nonneg (by linarith) hr2_pos.le
  -- 4. optBB (addrDemand r A) (2 * A / (r + 2)) = 0
  have hopt0 : optBB (addrDemand r A) (2 * A / ((r : ℝ) + 2)) = 0 := by
    refine le_antisymm ?_ (optBB_nonneg _ (div_nonneg (by linarith) hr2_pos.le))
    calc optBB (addrDemand r A) (2 * A / ((r : ℝ) + 2))
        ≤ expect (fun x => |addrDemand r A x - edgeDiv (addrOptField r A) x|) :=
          optBB_le_expect_abs hisEdge hcap
      _ = expect (fun _ : Cube (r + 2 ^ r) => (0 : ℝ)) :=
          expect_congr fun x => by rw [hdiv x, sub_self, abs_zero]
      _ = 0 := GrossLSICut.expect_const 0
  -- 5. Matching dual lower bound using h := addrDemand r 1
  have hdual : ∀ C : ℝ, 0 ≤ C → A - C * (((r : ℝ) + 2) / 2) ≤ optBB (addrDemand r A) C := by
    intro C hC
    let h : Cube (r + 2 ^ r) → ℝ := addrDemand r 1
    have hb : ∀ x : Cube (r + 2 ^ r), |h x| ≤ 1 := fun x => by
      dsimp [h, addrDemand]; cases addrRight x (cubeEquivFin r (addrLeft x)) <;> norm_num [bitSign]
    have hinner : expect (fun x => addrDemand r A x * h x) = A := by
      have hpt : ∀ x : Cube (r + 2 ^ r), addrDemand r A x * h x = A := fun x => by
        dsimp [h, addrDemand]; cases addrRight x (cubeEquivFin r (addrLeft x)) <;> simp [bitSign]
      rw [expect_congr hpt, GrossLSICut.expect_const]
    have htv : totalVar h = ((r : ℝ) + 2) / 2 := by
      unfold totalVar
      rw [Fin.sum_univ_add]
      have htv_left : ∑ j : Fin r, expect (fun x => |GrossLSICut.deriv (Fin.castAdd (2 ^ r) j) h x|) = (r : ℝ) / 2 := by
        have hterm : ∀ j : Fin r, expect (fun x => |GrossLSICut.deriv (Fin.castAdd (2 ^ r) j) h x|) = 1 / 2 := by
          intro j
          -- For fixed z, e z ≠ e (flipCoord z j), so averaging over y gives 1/2!
          have hpt : ∀ x : Cube (r + 2 ^ r),
              |GrossLSICut.deriv (Fin.castAdd (2 ^ r) j) h x| =
              (1 - bitSign (addrRight x (cubeEquivFin r (addrLeft x))) *
                bitSign (addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j)))) / 2 := by
            intro x; unfold GrossLSICut.deriv; dsimp [h, addrDemand]
            rw [addrLeft_flipCoord_castAdd, addrRight_flipCoord_castAdd]
            cases addrRight x (cubeEquivFin r (addrLeft x)) <;>
              cases addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j)) <;> norm_num [bitSign]
          rw [expect_congr hpt, expect_div_const, expect_sub, GrossLSICut.expect_const]
          have hcross0 : expect (fun x : Cube (r + 2 ^ r) =>
              bitSign (addrRight x (cubeEquivFin r (addrLeft x))) *
                bitSign (addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j)))) = 0 := by
            have hsum_z : ∀ x : Cube (r + 2 ^ r),
                bitSign (addrRight x (cubeEquivFin r (addrLeft x))) *
                  bitSign (addrRight x (cubeEquivFin r (flipCoord (addrLeft x) j))) =
                ∑ z : Cube r, (if addrLeft x = z then (1 : ℝ) else 0) *
                  (bitSign (addrRight x (cubeEquivFin r z)) *
                    bitSign (addrRight x (cubeEquivFin r (flipCoord z j)))) := fun x => by
              rw [Finset.sum_eq_single (addrLeft x)]
              · simp
              · intro b _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (mem_univ _) h
            rw [expect_congr hsum_z, expect_sum]
            refine sum_eq_zero fun z _ => ?_
            rw [expect_addr_prod (fun z' => if z' = z then (1 : ℝ) else 0)
              (fun y => bitSign (y (cubeEquivFin r z)) * bitSign (y (cubeEquivFin r (flipCoord z j))))]
            have hne : cubeEquivFin r z ≠ cubeEquivFin r (flipCoord z j) := by
              intro hEq
              have hz := (cubeEquivFin r).injective hEq
              have hj := congrFun hz j
              simp only [flipCoord, Function.update_self] at hj
              cases h0 : z j <;> rw [h0] at hj <;> simp at hj
            have hprod0 : expect (fun y : Cube (2 ^ r) =>
                bitSign (y (cubeEquivFin r z)) * bitSign (y (cubeEquivFin r (flipCoord z j)))) = 0 := by
              have hneg : expect (fun y : Cube (2 ^ r) =>
                  bitSign (y (cubeEquivFin r z)) * bitSign (y (cubeEquivFin r (flipCoord z j)))) =
                -expect (fun y : Cube (2 ^ r) =>
                  bitSign (y (cubeEquivFin r z)) * bitSign (y (cubeEquivFin r (flipCoord z j)))) := by
                conv_lhs => rw [← expect_flipCoord (cubeEquivFin r z)]
                rw [← expect_neg]
                refine expect_congr fun y => ?_
                have h1 : flipCoord y (cubeEquivFin r z) (cubeEquivFin r z) = !(y (cubeEquivFin r z)) := by
                  simp [flipCoord]
                have h2 : flipCoord y (cubeEquivFin r z) (cubeEquivFin r (flipCoord z j)) =
                    y (cubeEquivFin r (flipCoord z j)) := by
                  exact Function.update_of_ne hne.symm _ _
                rw [h1, h2]
                cases y (cubeEquivFin r z) <;> cases y (cubeEquivFin r (flipCoord z j)) <;> simp [bitSign]
              linarith
            rw [hprod0, mul_zero]
          rw [hcross0]; norm_num
        rw [sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have htv_right : ∑ a : Fin (2 ^ r), expect (fun x => |GrossLSICut.deriv (Fin.natAdd r a) h x|) = 1 := by
        rw [← expect_sum]
        have hpt : ∀ x : Cube (r + 2 ^ r), ∑ a : Fin (2 ^ r), |GrossLSICut.deriv (Fin.natAdd r a) h x| = 1 := by
          intro x
          rw [Finset.sum_eq_single (cubeEquivFin r (addrLeft x))]
          · unfold GrossLSICut.deriv; dsimp [h, addrDemand]
            rw [addrLeft_flipCoord_natAdd, addrRight_flipCoord_natAdd]
            simp only [flipCoord, Function.update_self]
            cases addrRight x (cubeEquivFin r (addrLeft x)) <;> norm_num [bitSign]
          · intro a _ hne
            unfold GrossLSICut.deriv; dsimp [h, addrDemand]
            rw [addrLeft_flipCoord_natAdd, addrRight_flipCoord_natAdd]
            simp only [flipCoord, Function.update_of_ne hne.symm, sub_self, zero_div, abs_zero]
          · intro hmem; exact absurd (mem_univ _) hmem
        rw [expect_congr hpt, GrossLSICut.expect_const]
      rw [htv_left, htv_right]; ring
    have hd := dual_le_optBB (addrDemand r A) hC h hb
    rw [hinner, htv] at hd
    exact hd
  exact ⟨hisEdge, hdiv, hcap, hopt0, hdual⟩

/-- Left and right coordinate projections of `S : Finset (Fin (r + 2 ^ r))`. -/
def addrProjL {r : ℕ} (S : Finset (Fin (r + 2 ^ r))) : Finset (Fin r) :=
  univ.filter (fun j : Fin r => Fin.castAdd (2 ^ r) j ∈ S)

def addrProjR {r : ℕ} (S : Finset (Fin (r + 2 ^ r))) : Finset (Fin (2 ^ r)) :=
  univ.filter (fun a : Fin (2 ^ r) => Fin.natAdd r a ∈ S)

lemma walsh_addr_split {r : ℕ} (S : Finset (Fin (r + 2 ^ r))) (x : Cube (r + 2 ^ r)) :
    walsh S x = walsh (addrProjL S) (addrLeft x) * walsh (addrProjR S) (addrRight x) := by
  have h1 : ∀ {m : ℕ} (T : Finset (Fin m)) (u : Cube m),
      walsh T u = ∏ i : Fin m, if i ∈ T then bitSign (u i) else 1 := fun T u => by
    unfold walsh; rw [← Finset.prod_filter]; congr 1; ext i; simp
  rw [h1 S x, h1 (addrProjL S) (addrLeft x), h1 (addrProjR S) (addrRight x), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => by simp [addrProjL, addrLeft]
  · refine Finset.prod_congr rfl fun a _ => by simp [addrProjR, addrRight]

/-- Exact Fourier coefficients of `addrDemand r A`. -/
lemma fourierCoeff_addrDemand (r : ℕ) (A : ℝ) (S : Finset (Fin (r + 2 ^ r))) :
    GrossLSICut.fourierCoeff (addrDemand r A) S =
      ∑ a : Fin (2 ^ r), if addrProjR S = {a} then
        (A / (2 : ℝ) ^ r) * walsh (addrProjL S) ((cubeEquivFin r).symm a)
      else 0 := by
  unfold GrossLSICut.fourierCoeff
  have hrepr : ∀ x : Cube (r + 2 ^ r), addrDemand r A x * walsh S x =
      ∑ a : Fin (2 ^ r),
        ((if cubeEquivFin r (addrLeft x) = a then A else 0) * walsh (addrProjL S) (addrLeft x)) *
        (bitSign (addrRight x a) * walsh (addrProjR S) (addrRight x)) := by
    intro x; rw [walsh_addr_split S x]; unfold addrDemand
    rw [Finset.sum_eq_single (cubeEquivFin r (addrLeft x))]
    · simp; ring
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [expect_congr hrepr, expect_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [expect_addr_prod
    (fun z => (if cubeEquivFin r z = a then A else 0) * walsh (addrProjL S) z)
    (fun y => bitSign (y a) * walsh (addrProjR S) y)]
  have hleft : expect (fun z : Cube r => (if cubeEquivFin r z = a then A else 0) * walsh (addrProjL S) z) =
      (A / (2 : ℝ) ^ r) * walsh (addrProjL S) ((cubeEquivFin r).symm a) := by
    unfold GrossLSICut.expect
    rw [Finset.sum_eq_single ((cubeEquivFin r).symm a)]
    · simp; ring
    · intro z _ hne
      have hne' : cubeEquivFin r z ≠ a := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [hne']
    · intro h; exact absurd (mem_univ _) h
  have hright : expect (fun y : Cube (2 ^ r) => bitSign (y a) * walsh (addrProjR S) y) =
      if addrProjR S = {a} then 1 else 0 := by
    have hpt : ∀ y : Cube (2 ^ r), bitSign (y a) * walsh (addrProjR S) y =
        walsh ({a} : Finset (Fin (2 ^ r))) y * walsh (addrProjR S) y := fun y => by simp [walsh]
    rw [expect_congr hpt, walsh_orthonormal {a} (addrProjR S)]
    by_cases h : addrProjR S = {a}
    · rw [h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [hleft, hright]
  split_ifs <;> ring

/-- Exact half-cube subset count: every coordinate `j : Fin r` lies in `2^r / 2` subsets of `Fin r`. -/
lemma sum_subsets_indicator (r : ℕ) (j : Fin r) :
    ((univ.filter (fun T : Finset (Fin r) => j ∈ T)).card : ℝ) = (2 : ℝ) ^ r / 2 := by
  let S_in := (univ : Finset (Finset (Fin r))).filter (fun T => j ∈ T)
  let S_out := (univ : Finset (Finset (Fin r))).filter (fun T => j ∉ T)
  have hcard_eq : S_in.card = S_out.card := by
    refine Finset.card_bij (fun T _ => T.erase j) ?_ ?_ ?_
    · intro T _; exact mem_filter.mpr ⟨mem_univ _, notMem_erase j T⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 := (mem_filter.mp hT₁).2
      have h2 := (mem_filter.mp hT₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro U hU
      have hjU : j ∉ U := (mem_filter.mp hU).2
      exact ⟨insert j U, mem_filter.mpr ⟨mem_univ _, mem_insert_self j U⟩, Finset.erase_insert hjU⟩
  have htot : S_in.card + S_out.card = 2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin r)))) (p := fun T => j ∈ T)
    simpa [S_in, S_out] using h
  have hreal : (S_in.card : ℝ) + (S_in.card : ℝ) = (2 : ℝ) ^ r := by
    have hnat : S_in.card + S_in.card = 2 ^ r := by omega
    exact_mod_cast hnat
  linarith

/-- **Positive-Weight Hodge √r Barrier on Addressing (`addressing_pos_hodge_sqrt_gap`):**
    For EVERY `r ≥ 1`, `A > 0`, and EVERY strictly positive weight vector `w : Fin (r + 2 ^ r) → ℝ`
    (zero symmetry assumption!), the `w`-weighted Hodge preimage suffers an unconditional `Ω(√r)`
    `L^∞` blowup over the global optimum `2 A / (r + 2)`:
    `∃ i x, A / (2 * (1 + √(r / 2))) ≤ |weightedHodge w (addrDemand r A) i x|`. -/
theorem addressing_pos_hodge_sqrt_gap {r : ℕ} (hr : 1 ≤ r) {A : ℝ} (hA : 0 < A)
    {w : Fin (r + 2 ^ r) → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ (i : Fin (r + 2 ^ r)) (x : Cube (r + 2 ^ r)),
      A / (2 * (1 + Real.sqrt ((r : ℝ) / 2))) ≤ |weightedHodge w (addrDemand r A) i x| := by
  let wz : Fin r → ℝ := fun j => w (Fin.castAdd (2 ^ r) j)
  let wy : Fin (2 ^ r) → ℝ := fun a => w (Fin.natAdd r a)
  have hwz_pos : ∀ j, 0 < wz j := fun j => hw _
  have hwy_pos : ∀ a, 0 < wy a := fun a => hw _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  set wbar : ℝ := (∑ j : Fin r, wz j) / (r : ℝ)
  have hwbar_pos : 0 < wbar := div_pos (Finset.sum_pos (fun j _ => hwz_pos j)
    ⟨⟨0, by omega⟩, mem_univ _⟩) hr_pos
  -- Pick j* maximizing wz j, so wbar ≤ wz j*
  obtain ⟨jstar, _, hjstar_max⟩ := Finset.exists_max_image (univ : Finset (Fin r)) wz ⟨⟨0, by omega⟩, mem_univ _⟩
  have hwbar_le : wbar ≤ wz jstar := by
    dsimp [wbar]; rw [div_le_iff₀ hr_pos]
    calc ∑ j : Fin r, wz j ≤ ∑ _j : Fin r, wz jstar := sum_le_sum fun j _ => hjstar_max j (mem_univ j)
      _ = wz jstar * (r : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  let xa : Fin (2 ^ r) → ℝ := fun a => wbar / wy a
  have hxa_pos : ∀ a, 0 < xa a := fun a => div_pos hwbar_pos (hwy_pos a)
  -- Helper: split ∑_{j ∈ S} w j = ∑_{j ∈ addrProjL S} wz j + ∑_{a ∈ addrProjR S} wy a
  have hsum_w_split : ∀ S : Finset (Fin (r + 2 ^ r)),
      ∑ i ∈ S, w i = (∑ j ∈ addrProjL S, wz j) + ∑ a ∈ addrProjR S, wy a := by
    intro S
    have h1 : ∀ {m : ℕ} (T : Finset (Fin m)) (f : Fin m → ℝ),
        ∑ i ∈ T, f i = ∑ i : Fin m, if i ∈ T then f i else 0 := fun T f => by
      rw [← sum_filter]; congr 1; ext i; simp
    rw [h1 S w, h1 (addrProjL S) wz, h1 (addrProjR S) wy, Fin.sum_univ_add]
    congr 1
    · refine sum_congr rfl fun j _ => by simp [addrProjL, wz]
    · refine sum_congr rfl fun a _ => by simp [addrProjR, wy]
  -- Helper: bijection between subsets S with addrProjR S = {a} and T : Finset (Fin r)
  let mkS (T : Finset (Fin r)) (a : Fin (2 ^ r)) : Finset (Fin (r + 2 ^ r)) :=
    T.map (Fin.castAddEmb (2 ^ r)) ∪ {Fin.natAdd r a}
  have hmkS_projL : ∀ T a, addrProjL (mkS T a) = T := by
    intro T a; ext j
    simp only [addrProjL, mkS, mem_filter, mem_univ, true_and, mem_union, mem_map, mem_singleton,
      Fin.castAddEmb_apply]
    constructor
    · rintro (⟨j', hj', hEq⟩ | hEq)
      · exact (Fin.castAdd_injective r (2 ^ r) hEq) ▸ hj'
      · exfalso; have := congrArg Fin.val hEq; simp at this; omega
    · intro hj; exact Or.inl ⟨j, hj, rfl⟩
  have hmkS_projR : ∀ T a, addrProjR (mkS T a) = {a} := by
    intro T a; ext b
    simp only [addrProjR, mkS, mem_filter, mem_univ, true_and, mem_union, mem_map, mem_singleton,
      Fin.castAddEmb_apply]
    constructor
    · rintro (⟨j', _, hEq⟩ | hEq)
      · exfalso; have := congrArg Fin.val hEq; simp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)
    · intro hba; exact Or.inr (by rw [hba])
  have hmkS_eq : ∀ S : Finset (Fin (r + 2 ^ r)), ∀ a : Fin (2 ^ r),
      addrProjR S = {a} → mkS (addrProjL S) a = S := by
    have hmemL : ∀ U j, j ∈ addrProjL U ↔ Fin.castAdd (2 ^ r) j ∈ U := fun U j => by
      unfold addrProjL; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have hmemR : ∀ U b, b ∈ addrProjR U ↔ Fin.natAdd r b ∈ U := fun U b => by
      unfold addrProjR; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    intro S a hR; ext x
    refine Fin.addCases (fun j => ?_) (fun b => ?_) x
    · rw [← hmemL, ← hmemL, hmkS_projL]
    · rw [← hmemR, ← hmemR, hmkS_projR, hR]
  -- PART A: Lower bound on address coordinate jstar via dictator y* and averaging over z with z jstar = false
  have hpartA : ∃ x₁ : Cube (r + 2 ^ r),
      (A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), xa a / (1 + xa a) ≤
        |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) x₁| := by
    let ystar : Cube (2 ^ r) := fun a => ((cubeEquivFin r).symm a) jstar
    let Z0 : Finset (Cube r) := univ.filter (fun z : Cube r => z jstar = false)
    have hZ0_ne : Z0.Nonempty := ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hZ0_card_pos : (0 : ℝ) < (Z0.card : ℝ) := Nat.cast_pos.mpr hZ0_ne.card_pos
    -- Exact evaluation of weightedHodge on coordinate castAdd jstar at addrJoin z ystar
    have hphi_z : ∀ z : Cube r,
        weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z ystar) =
        ∑ a : Fin (2 ^ r), ∑ T ∈ (univ : Finset (Finset (Fin r))).filter (fun T => jstar ∈ T),
          (wz jstar / ((∑ j ∈ T, wz j) + wy a)) *
            ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) *
            (walsh T z * bitSign (ystar a)) := by
      intro z
      unfold weightedHodge
      let Good := ((univ : Finset (Finset (Fin (r + 2 ^ r)))).filter (fun S => Fin.castAdd (2 ^ r) jstar ∈ S)).filter
        (fun S => ∃ a : Fin (2 ^ r), addrProjR S = {a})
      have hsub : ∑ S ∈ univ.filter (fun S : Finset (Fin (r + 2 ^ r)) => Fin.castAdd (2 ^ r) jstar ∈ S),
            (w (Fin.castAdd (2 ^ r) jstar) / ∑ j ∈ S, w j) *
              GrossLSICut.fourierCoeff (addrDemand r A) S * walsh S (addrJoin z ystar) =
          ∑ S ∈ Good,
            (w (Fin.castAdd (2 ^ r) jstar) / ∑ j ∈ S, w j) *
              GrossLSICut.fourierCoeff (addrDemand r A) S * walsh S (addrJoin z ystar) := by
        symm
        refine sum_subset (filter_subset _ _) fun S hS hnot => ?_
        have hfc0 : GrossLSICut.fourierCoeff (addrDemand r A) S = 0 := by
          rw [fourierCoeff_addrDemand]
          refine sum_eq_zero fun a _ => ?_
          split_ifs with hEq
          · exfalso; exact hnot (mem_filter.mpr ⟨hS, a, hEq⟩)
          · rfl
        rw [hfc0]; ring
      rw [hsub, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => mkS p.2 p.1) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hT⟩ := mem_product.mp hp
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, p.1, hmkS_projR p.2 p.1⟩
        exact mem_union_left _ (mem_map.mpr ⟨jstar, (mem_filter.mp hT).2, rfl⟩)
      · intro p₁ _ p₂ _ hEq
        have hL : p₁.2 = p₂.2 := by rw [← hmkS_projL p₁.2 p₁.1, ← hmkS_projL p₂.2 p₂.1, hEq]
        have hR : ({p₁.1} : Finset (Fin (2 ^ r))) = {p₂.1} := by rw [← hmkS_projR p₁.2 p₁.1, ← hmkS_projR p₂.2 p₂.1, hEq]
        exact Prod.ext (Finset.singleton_injective hR) hL
      · intro S hS
        obtain ⟨hSj, a, hRa⟩ := mem_filter.mp hS
        have hjL : jstar ∈ addrProjL S := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hSj).2⟩
        exact ⟨(a, addrProjL S), mem_product.mpr ⟨mem_univ a, mem_filter.mpr ⟨mem_univ _, hjL⟩⟩, hmkS_eq S a hRa⟩
      · intro p _
        rw [hsum_w_split, hmkS_projL, hmkS_projR, Finset.sum_singleton, fourierCoeff_addrDemand,
          hmkS_projL, hmkS_projR, Finset.sum_eq_single p.1 (fun b _ hne => by simp [hne.symm]) (fun h => absurd (mem_univ _) h)]
        rw [if_pos rfl, walsh_addr_split, hmkS_projL, hmkS_projR]
        have hleft : addrLeft (addrJoin z ystar) = z := by ext j; simp [addrLeft, addrJoin]
        have hright : addrRight (addrJoin z ystar) = ystar := by ext a; simp [addrRight, addrJoin]
        rw [hleft, hright]; simp [walsh, wz, wy]
    -- Average over z ∈ Z0: every T ≠ {jstar} averages to 0!
    have hZ0_avg : ∀ T : Finset (Fin r), jstar ∈ T →
        ∑ z ∈ Z0, walsh T z = if T = {jstar} then (Z0.card : ℝ) else 0 := by
      intro T hT
      by_cases hTs : T = {jstar}
      · subst hTs; rw [if_pos rfl]
        have h1 : ∀ z ∈ Z0, walsh ({jstar} : Finset (Fin r)) z = 1 := fun z hz => by
          simp [walsh, (mem_filter.mp hz).2, bitSign]
        rw [sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [if_neg hTs]
        have hex : ∃ k ∈ T, k ≠ jstar := by
          by_contra hall; push Not at hall
          apply hTs; ext k; simp only [mem_singleton]
          exact ⟨fun hk => hall k hk, fun h => h ▸ hT⟩
        obtain ⟨k, hkT, hkne⟩ := hex
        have hneg : ∑ z ∈ Z0, walsh T z = -∑ z ∈ Z0, walsh T z := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun z _ => flipCoord z k) ?_ ?_ ?_ ?_
          · intro z hz
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simp only [flipCoord, Function.update_of_ne hkne.symm]
            exact (mem_filter.mp hz).2
          · intro z₁ _ z₂ _ hEq
            have := congrArg (fun u => flipCoord u k) hEq
            simpa [flipCoord_involutive] using this
          · intro z hz
            refine ⟨flipCoord z k, mem_filter.mpr ⟨mem_univ _, ?_⟩, flipCoord_involutive k z⟩
            simp only [flipCoord, Function.update_of_ne hkne.symm]
            exact (mem_filter.mp hz).2
          · intro z _
            rw [walsh_flipCoord, if_pos hkT]; ring
        linarith
    have hsum_Z0 : ∑ z ∈ Z0, weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z ystar) =
        (Z0.card : ℝ) * ((A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), wz jstar / (wz jstar + wy a)) := by
      simp_rw [hphi_z]
      rw [sum_comm]
      have hinner : ∀ a : Fin (2 ^ r),
          ∑ z ∈ Z0, ∑ T ∈ (univ : Finset (Finset (Fin r))).filter (fun T => jstar ∈ T),
            (wz jstar / ((∑ j ∈ T, wz j) + wy a)) *
              ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) *
              (walsh T z * bitSign (ystar a)) =
          (Z0.card : ℝ) * ((A / (2 : ℝ) ^ r) * (wz jstar / (wz jstar + wy a))) := by
        intro a
        rw [sum_comm]
        have hT : ∀ T ∈ (univ : Finset (Finset (Fin r))).filter (fun T => jstar ∈ T),
            ∑ z ∈ Z0, (wz jstar / ((∑ j ∈ T, wz j) + wy a)) *
              ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) *
              (walsh T z * bitSign (ystar a)) =
            if T = {jstar} then (Z0.card : ℝ) * ((A / (2 : ℝ) ^ r) * (wz jstar / (wz jstar + wy a))) else 0 := by
          intro T hT
          have hpull : ∀ z ∈ Z0,
              (wz jstar / ((∑ j ∈ T, wz j) + wy a)) *
                ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) * (walsh T z * bitSign (ystar a)) =
              ((wz jstar / ((∑ j ∈ T, wz j) + wy a)) *
                ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) * bitSign (ystar a)) * walsh T z :=
            fun _ _ => by ring
          rw [sum_congr rfl hpull, ← mul_sum, hZ0_avg T (mem_filter.mp hT).2]
          split_ifs with hTs
          · subst hTs
            have hbit2 : walsh ({jstar} : Finset (Fin r)) ((cubeEquivFin r).symm a) * bitSign (ystar a) = 1 := by
              dsimp [ystar]; simp only [walsh, Finset.prod_singleton]
              cases ((cubeEquivFin r).symm a) jstar <;> simp [bitSign]
            simp only [Finset.sum_singleton]
            calc (wz jstar / (wz jstar + wy a) * (A / (2 : ℝ) ^ r * walsh {jstar} ((cubeEquivFin r).symm a)) *
                    bitSign (ystar a)) * (Z0.card : ℝ)
                = (Z0.card : ℝ) * (A / (2 : ℝ) ^ r * (wz jstar / (wz jstar + wy a))) *
                    (walsh {jstar} ((cubeEquivFin r).symm a) * bitSign (ystar a)) := by ring
              _ = (Z0.card : ℝ) * (A / (2 : ℝ) ^ r * (wz jstar / (wz jstar + wy a))) := by rw [hbit2, mul_one]
          · rw [mul_zero]
        rw [sum_congr rfl hT, Finset.sum_eq_single ({jstar} : Finset (Fin r))]
        · simp
        · intro T _ hne; simp [hne]
        · intro h; exact absurd (mem_filter.mpr ⟨mem_univ ({jstar} : Finset (Fin r)), mem_singleton_self jstar⟩) h
      rw [sum_congr rfl (fun a _ => hinner a), ← mul_sum, ← mul_sum]
    -- wz jstar / (wz jstar + wy a) ≥ wbar / (wbar + wy a) = xa a / (1 + xa a)
    have hmon : ∑ a : Fin (2 ^ r), xa a / (1 + xa a) ≤ ∑ a : Fin (2 ^ r), wz jstar / (wz jstar + wy a) := by
      refine sum_le_sum fun a _ => ?_
      have h1 : xa a / (1 + xa a) = wbar / (wbar + wy a) := by
        have hxa_a := hxa_pos a
        have hwy_a := hwy_pos a
        rw [div_eq_div_iff (by positivity) (by positivity)]
        dsimp [xa]
        field_simp [hwy_a.ne']
        ring
      rw [h1, div_le_div_iff₀ (add_pos hwbar_pos (hwy_pos a)) (add_pos (hwz_pos jstar) (hwy_pos a))]
      nlinarith [hwy_pos a]
    obtain ⟨z0, hz0, hz0_max⟩ := Finset.exists_max_image Z0
      (fun z => |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z ystar)|) hZ0_ne
    refine ⟨addrJoin z0 ystar, ?_⟩
    have havg_le : (Z0.card : ℝ) * ((A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), xa a / (1 + xa a)) ≤
        (Z0.card : ℝ) * |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z0 ystar)| := by
      calc (Z0.card : ℝ) * ((A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), xa a / (1 + xa a))
          ≤ (Z0.card : ℝ) * ((A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), wz jstar / (wz jstar + wy a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmon (by positivity)) hZ0_card_pos.le
        _ = ∑ z ∈ Z0, weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z ystar) := hsum_Z0.symm
        _ ≤ ∑ z ∈ Z0, |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z ystar)| :=
            sum_le_sum fun z _ => le_abs_self _
        _ ≤ ∑ _z ∈ Z0, |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z0 ystar)| :=
            sum_le_sum fun z hz => hz0_max z hz
        _ = (Z0.card : ℝ) * |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) (addrJoin z0 ystar)| := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left havg_le hZ0_card_pos
  -- PART B: Lower bound on data coordinates a via z = (cubeEquivFin r).symm a, y = all false + Jensen
  have hpartB : ∃ (a0 : Fin (2 ^ r)) (x₂ : Cube (r + 2 ^ r)),
      (A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), 1 / (1 + ((r : ℝ) / 2) * xa a) ≤
        |weightedHodge w (addrDemand r A) (Fin.natAdd r a0) x₂| := by
    let y0 : Cube (2 ^ r) := fun _ => false
    have hphi_y : ∀ a : Fin (2 ^ r),
        weightedHodge w (addrDemand r A) (Fin.natAdd r a) (addrJoin ((cubeEquivFin r).symm a) y0) =
        (A / (2 : ℝ) ^ r) * ∑ T : Finset (Fin r), wy a / (wy a + ∑ j ∈ T, wz j) := by
      intro a
      unfold weightedHodge
      let Good := ((univ : Finset (Finset (Fin (r + 2 ^ r)))).filter (fun S => Fin.natAdd r a ∈ S)).filter
        (fun S => addrProjR S = {a})
      have hsub : ∑ S ∈ univ.filter (fun S : Finset (Fin (r + 2 ^ r)) => Fin.natAdd r a ∈ S),
            (w (Fin.natAdd r a) / ∑ j ∈ S, w j) *
              GrossLSICut.fourierCoeff (addrDemand r A) S * walsh S (addrJoin ((cubeEquivFin r).symm a) y0) =
          ∑ S ∈ Good,
            (w (Fin.natAdd r a) / ∑ j ∈ S, w j) *
              GrossLSICut.fourierCoeff (addrDemand r A) S * walsh S (addrJoin ((cubeEquivFin r).symm a) y0) := by
        symm
        refine sum_subset (filter_subset _ _) fun S hS hnot => ?_
        have hneR : addrProjR S ≠ {a} := fun h => hnot (mem_filter.mpr ⟨hS, h⟩)
        have haR : a ∈ addrProjR S := mem_filter.mpr ⟨mem_univ a, (mem_filter.mp hS).2⟩
        have hfc0 : GrossLSICut.fourierCoeff (addrDemand r A) S = 0 := by
          rw [fourierCoeff_addrDemand]
          refine sum_eq_zero fun b _ => ?_
          split_ifs with hEq
          · exfalso
            have hab : a = b := mem_singleton.mp (hEq ▸ haR)
            exact hneR (hab ▸ hEq)
          · rfl
        rw [hfc0]; ring
      rw [hsub, mul_sum]
      symm
      refine Finset.sum_bij (fun T _ => mkS T a) ?_ ?_ ?_ ?_
      · intro T _
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_union_right _ (mem_singleton_self _)⟩, hmkS_projR T a⟩
      · intro T₁ _ T₂ _ hEq
        rw [← hmkS_projL T₁ a, ← hmkS_projL T₂ a, hEq]
      · intro S hS
        exact ⟨addrProjL S, mem_univ _, hmkS_eq S a (mem_filter.mp hS).2⟩
      · intro T _
        rw [hsum_w_split, hmkS_projL, hmkS_projR, Finset.sum_singleton, fourierCoeff_addrDemand,
          hmkS_projL, hmkS_projR, Finset.sum_eq_single a (fun b _ hne => by simp [hne.symm]) (fun h => absurd (mem_univ _) h)]
        rw [if_pos rfl, walsh_addr_split, hmkS_projL, hmkS_projR]
        have hleft : addrLeft (addrJoin ((cubeEquivFin r).symm a) y0) = (cubeEquivFin r).symm a := by
          ext j; simp [addrLeft, addrJoin]
        have hright : addrRight (addrJoin ((cubeEquivFin r).symm a) y0) = y0 := by
          ext b; simp [addrRight, addrJoin]
        rw [hleft, hright]
        have hwsq : walsh T ((cubeEquivFin r).symm a) * walsh T ((cubeEquivFin r).symm a) = 1 := by
          unfold walsh; rw [← Finset.prod_mul_distrib]
          have h1 : ∀ j ∈ T, bitSign (((cubeEquivFin r).symm a) j) * bitSign (((cubeEquivFin r).symm a) j) = 1 :=
            fun j _ => by cases ((cubeEquivFin r).symm a) j <;> simp [bitSign]
          rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
        have hwy0 : walsh ({a} : Finset (Fin (2 ^ r))) y0 = 1 := by simp [walsh, y0, bitSign]
        rw [hwy0, mul_one]
        change (A / (2 : ℝ) ^ r) * (wy a / (wy a + ∑ j ∈ T, wz j)) =
          (wy a / ((∑ j ∈ T, wz j) + wy a)) * ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) *
            walsh T ((cubeEquivFin r).symm a)
        calc (A / (2 : ℝ) ^ r) * (wy a / (wy a + ∑ j ∈ T, wz j))
            = (wy a / ((∑ j ∈ T, wz j) + wy a)) * (A / (2 : ℝ) ^ r) * 1 := by ring
          _ = (wy a / ((∑ j ∈ T, wz j) + wy a)) * (A / (2 : ℝ) ^ r) *
                (walsh T ((cubeEquivFin r).symm a) * walsh T ((cubeEquivFin r).symm a)) := by rw [hwsq]
          _ = (wy a / ((∑ j ∈ T, wz j) + wy a)) * ((A / (2 : ℝ) ^ r) * walsh T ((cubeEquivFin r).symm a)) *
                walsh T ((cubeEquivFin r).symm a) := by ring
    -- Average weight over all subsets T : Finset (Fin r) is M = (r / 2) * wbar
    set M : ℝ := ((r : ℝ) / 2) * wbar
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hsum_T_w : ∑ T : Finset (Fin r), ∑ j ∈ T, wz j = (2 : ℝ) ^ r * M := by
      have h1 : ∀ T : Finset (Fin r), ∑ j ∈ T, wz j = ∑ j : Fin r, if j ∈ T then wz j else 0 := fun T => by
        rw [← sum_filter]; congr 1; ext j; simp
      rw [sum_congr rfl (fun T _ => h1 T), sum_comm]
      have h2 : ∀ j : Fin r, ∑ T : Finset (Fin r), (if j ∈ T then wz j else 0) = ((2 : ℝ) ^ r / 2) * wz j := fun j => by
        rw [← sum_filter, Finset.sum_const, nsmul_eq_mul, sum_subsets_indicator r j]
      rw [sum_congr rfl (fun j _ => h2 j), ← mul_sum]
      dsimp [M, wbar]; field_simp [hr_pos.ne']
    -- Tangent-line Jensen for t ↦ c / (c + t) at M
    have hphi_y_ge : ∀ a : Fin (2 ^ r),
        A / (1 + ((r : ℝ) / 2) * xa a) ≤
        weightedHodge w (addrDemand r A) (Fin.natAdd r a) (addrJoin ((cubeEquivFin r).symm a) y0) := by
      intro a
      rw [hphi_y a]
      have htan : ∀ T : Finset (Fin r),
          wy a / (wy a + M) - wy a / (wy a + M) ^ 2 * ((∑ j ∈ T, wz j) - M) ≤
          wy a / (wy a + ∑ j ∈ T, wz j) := by
        intro T
        set t := ∑ j ∈ T, wz j
        have ht_nn : 0 ≤ t := sum_nonneg fun j _ => (hwz_pos j).le
        have hpos1 : 0 < wy a + t := by linarith [hwy_pos a]
        have hpos2 : 0 < wy a + M := by linarith [hwy_pos a]
        have hdiff : wy a / (wy a + t) - (wy a / (wy a + M) - wy a / (wy a + M) ^ 2 * (t - M)) =
            wy a * (t - M) ^ 2 / ((wy a + t) * (wy a + M) ^ 2) := by
          field_simp [hpos1.ne', hpos2.ne']; ring
        have hnn : 0 ≤ wy a * (t - M) ^ 2 / ((wy a + t) * (wy a + M) ^ 2) :=
          div_nonneg (mul_nonneg (hwy_pos a).le (sq_nonneg _)) (mul_nonneg hpos1.le (sq_nonneg _))
        linarith
      have hsum_ge : (2 : ℝ) ^ r * (wy a / (wy a + M)) ≤ ∑ T : Finset (Fin r), wy a / (wy a + ∑ j ∈ T, wz j) := by
        have h1 := sum_le_sum (s := (univ : Finset (Finset (Fin r)))) fun T _ => htan T
        have hlhs : ∑ T : Finset (Fin r), (wy a / (wy a + M) - wy a / (wy a + M) ^ 2 * ((∑ j ∈ T, wz j) - M)) =
            (2 : ℝ) ^ r * (wy a / (wy a + M)) := by
          rw [Finset.sum_sub_distrib, ← mul_sum, Finset.sum_sub_distrib, hsum_T_w]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hA.le h2r_pos.le)
      have hsimpl : A / (2 : ℝ) ^ r * ((2 : ℝ) ^ r * (wy a / (wy a + M))) = A / (1 + ((r : ℝ) / 2) * xa a) := by
        have hpos2 : 0 < wy a + M := by linarith [hwy_pos a]
        have hxa_a := hxa_pos a
        have hpos3 : 0 < 1 + ((r : ℝ) / 2) * xa a := by positivity
        dsimp [M, xa] at hpos2 hpos3 ⊢
        field_simp [h2r_pos.ne', (hwy_pos a).ne', hpos2.ne', hpos3.ne']
      linarith
    have h2r_ne : (univ : Finset (Fin (2 ^ r))).Nonempty := ⟨⟨0, by positivity⟩, mem_univ _⟩
    obtain ⟨a0, _, ha0_max⟩ := Finset.exists_max_image (univ : Finset (Fin (2 ^ r)))
      (fun a => |weightedHodge w (addrDemand r A) (Fin.natAdd r a) (addrJoin ((cubeEquivFin r).symm a) y0)|) h2r_ne
    refine ⟨a0, addrJoin ((cubeEquivFin r).symm a0) y0, ?_⟩
    have havg : (2 : ℝ) ^ r * ((A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), 1 / (1 + ((r : ℝ) / 2) * xa a)) ≤
        (2 : ℝ) ^ r * |weightedHodge w (addrDemand r A) (Fin.natAdd r a0) (addrJoin ((cubeEquivFin r).symm a0) y0)| := by
      calc (2 : ℝ) ^ r * ((A / (2 : ℝ) ^ r) * ∑ a : Fin (2 ^ r), 1 / (1 + ((r : ℝ) / 2) * xa a))
          = ∑ a : Fin (2 ^ r), A / (1 + ((r : ℝ) / 2) * xa a) := by
            have h1 : (2 : ℝ) ^ r * (A / (2 : ℝ) ^ r) = A := by field_simp [h2r_pos.ne']
            rw [← mul_assoc, h1, mul_sum]; exact sum_congr rfl fun a _ => by ring
        _ ≤ ∑ a : Fin (2 ^ r),
              weightedHodge w (addrDemand r A) (Fin.natAdd r a) (addrJoin ((cubeEquivFin r).symm a) y0) :=
            sum_le_sum fun a _ => hphi_y_ge a
        _ ≤ ∑ a : Fin (2 ^ r),
              |weightedHodge w (addrDemand r A) (Fin.natAdd r a) (addrJoin ((cubeEquivFin r).symm a) y0)| :=
            sum_le_sum fun a _ => le_abs_self _
        _ ≤ ∑ _a : Fin (2 ^ r),
              |weightedHodge w (addrDemand r A) (Fin.natAdd r a0) (addrJoin ((cubeEquivFin r).symm a0) y0)| :=
            sum_le_sum fun a _ => ha0_max a (mem_univ a)
        _ = (2 : ℝ) ^ r *
              |weightedHodge w (addrDemand r A) (Fin.natAdd r a0) (addrJoin ((cubeEquivFin r).symm a0) y0)| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_mul_le_mul_left havg h2r_pos
  -- PART C: Pointwise lower bound x / (1 + x) + 1 / (1 + (r / 2) * x) ≥ 1 / (1 + √(r / 2))
  set s := Real.sqrt ((r : ℝ) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (r : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hpt_lb : ∀ x : ℝ, 0 < x → 1 / (1 + s) ≤ x / (1 + x) + 1 / (1 + ((r : ℝ) / 2) * x) := by
    intro x hx
    by_cases hle : 1 / s ≤ x
    · have h1 : 1 / (1 + s) ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hxs : 1 ≤ s * x := by
          have := (div_le_iff₀ hs_pos).mp hle; linarith
        linarith
      have h2 : 0 ≤ 1 / (1 + ((r : ℝ) / 2) * x) := by positivity
      linarith
    · have hlt : x < 1 / s := not_le.mp hle
      have h1 : 1 / (1 + s) ≤ 1 / (1 + ((r : ℝ) / 2) * x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hxs : s * x < 1 := (lt_div_iff₀ hs_pos).mp hlt |> fun h => by linarith
        have hr2x : ((r : ℝ) / 2) * x ≤ s := by
          rw [← hs_sq]; nlinarith [hs_pos]
        linarith
      have h2 : 0 ≤ x / (1 + x) := by positivity
      linarith
  obtain ⟨x₁, hM₁⟩ := hpartA
  obtain ⟨a0, x₂, hM₂⟩ := hpartB
  have hsum_lb : A / (1 + s) ≤
      |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) x₁| +
      |weightedHodge w (addrDemand r A) (Fin.natAdd r a0) x₂| := by
    have hsum_x : (2 : ℝ) ^ r * (1 / (1 + s)) ≤
        ∑ a : Fin (2 ^ r), (xa a / (1 + xa a) + 1 / (1 + ((r : ℝ) / 2) * xa a)) := by
      calc (2 : ℝ) ^ r * (1 / (1 + s))
          = ∑ _a : Fin (2 ^ r), 1 / (1 + s) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ a : Fin (2 ^ r), (xa a / (1 + xa a) + 1 / (1 + ((r : ℝ) / 2) * xa a)) :=
            sum_le_sum fun a _ => hpt_lb (xa a) (hxa_pos a)
    have hmul := mul_le_mul_of_nonneg_left hsum_x (div_nonneg hA.le h2r_pos.le)
    rw [Finset.sum_add_distrib, mul_add] at hmul
    have hlhs : A / (2 : ℝ) ^ r * ((2 : ℝ) ^ r * (1 / (1 + s))) = A / (1 + s) := by
      field_simp [h2r_pos.ne']
    linarith
  by_cases hcmp : |weightedHodge w (addrDemand r A) (Fin.natAdd r a0) x₂| ≤
      |weightedHodge w (addrDemand r A) (Fin.castAdd (2 ^ r) jstar) x₁|
  · refine ⟨Fin.castAdd (2 ^ r) jstar, x₁, ?_⟩
    have hdiv2 : A / (2 * (1 + s)) = (A / (1 + s)) / 2 := by
      field_simp [(by linarith : (1 + s : ℝ) ≠ 0)]
    rw [hdiv2]; linarith
  · refine ⟨Fin.natAdd r a0, x₂, ?_⟩
    have hdiv2 : A / (2 * (1 + s)) = (A / (1 + s)) / 2 := by
      field_simp [(by linarith : (1 + s : ℝ) ≠ 0)]
    rw [hdiv2]; linarith

end Standalone.OptimalKraftMinimaxRouting

#print axioms Standalone.OptimalKraftMinimaxRouting.kraft_level_counting_bound
#print axioms Standalone.OptimalKraftMinimaxRouting.kraft_weighted_exp_sum
#print axioms Standalone.OptimalKraftMinimaxRouting.lp_kraft_fei_bound
#print axioms Standalone.OptimalKraftMinimaxRouting.lp_kraft_fei_bound_boolean
#print axioms Standalone.OptimalKraftMinimaxRouting.lp_kraft_fei_holder_cor
#print axioms Standalone.OptimalKraftMinimaxRouting.hodge_kraft_family_bound
#print axioms Standalone.OptimalKraftMinimaxRouting.hodge_quad_minimax_bound
#print axioms Standalone.OptimalKraftMinimaxRouting.optBB_le_two_physical_tail
#print axioms Standalone.OptimalKraftMinimaxRouting.addressing_exact_linf_field
#print axioms Standalone.OptimalKraftMinimaxRouting.addressing_pos_hodge_sqrt_gap
