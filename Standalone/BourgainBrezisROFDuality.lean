import Standalone.GrossLSICut

/-!
# Capacitated Bourgain–Brezis / ROF Duality, Conjunction-Gate Formula,
  Uniform Fourier-Ball Equivalence, Exponential-Tail Embedding, and Plackett–Luce Hodge
  (Self-Contained Hypercube Divergence Routing, ROF Duality, and Plackett--Luce Hodge)

This file is 100% self-contained inside `Standalone/`, importing ONLY `Standalone.GrossLSICut`,
with **0 external hypotheses**, **0 custom axioms**, and strictly standard Lean axioms.

Main verified theorems:
- **Part I — Capacitated Divergence Routing, Unique `BoxL2` ROF, & Universal Convex Optimality:**
  - `isEdgeField_iff_deriv`: equivalence between antisymmetric edge fields and discrete derivatives of unrestricted fields.
  - `boxL2_exists_unique_residual`: existence and uniqueness of the `BoxL2` residual `r* = u - edgeDiv φ*`,
    KKT edge saturation (`deriv i r* x ≠ 0 → φ* i x = C * sign (deriv i r* x)`), and the exact
    Pythagorean identity `𝔼[(r*)²] + C * ∑_i 𝔼[|D_i r*|] = 𝔼[r* u]`.
  - `boxL2_universal_convex_opt`: `φ*` simultaneously minimizes `𝔼[Ψ(u - edgeDiv φ)]` over all
    capacity-`C` edge fields for EVERY convex `Ψ : ℝ → ℝ`.
  - `optBB_eq_dual_max`: exact duality `optBB u C = sSup_{|h| ≤ 1} (𝔼[u h] - C * ∑_i 𝔼[|D_i h|]) = sSup_{IsBoolean h} (𝔼[u h] - C * I(h))`.
- **Part II — Exact Conjunction-Gate Formula & Uniform Fourier-Ball Equivalence:**
  - `conjunction_gate_opt_formula`: `optBB (conjGate E g) C = (1 / 2)^k * (a + b + |m_g - a + b|)`.
  - `fourier_ball_opt_iff_full_FEI`: exact equivalence between Full FEI (`H(f) ≤ A I(f)`) and the
    uniform Fourier-ball routing bound `optBB u C ≤ K 𝔼[u²] / log(e / λ²)`.
- **Part III — Exponential-Tail (`ExpL¹`) Dual Embedding, Sharp Spectral-`ℓ¹` FEI, & Plackett–Luce Hodge:**
  - `orlicz_psi1_optBB_zero`: `𝔼[exp(|u|/σ)] ≤ 2` (`𝔼[u] = 0`) implies `optBB u ((2 log 2) σ) = 0`.
  - `fourier_l1_sharp_FEI` & `fourier_l1_sharp_full_FEI`: sharp spectral-`ℓ¹` FEI down to `I(f) → 0`.
  - `plackett_luce_hodge_eq_expect` & `plackett_luce_hodge_bound`: exact finite Plackett–Luce
    representation of `w`-weighted Hodge preimages and sharp `L^∞` oscillation / derivative bounds.
-/

namespace Standalone.BourgainBrezisROFDuality

open Finset BigOperators Real Standalone.GrossLSICut
open scoped Classical

/-! ## Part I. Capacitated Divergence Routing, Unique `BoxL2` ROF, & Universal Convex Optimality -/

/-- A vector field on the hypercube edges, indexed by coordinate `i : Fin n` and vertex `x : Cube n`. -/
abbrev EdgeField (n : ℕ) := Fin n → Cube n → ℝ

/-- Antisymmetry condition on hypercube edges: `φ_i(x^i) = -φ_i(x)`. -/
def IsEdgeField {n : ℕ} (φ : EdgeField n) : Prop :=
  ∀ (i : Fin n) (x : Cube n), φ i (flipCoord x i) = -φ i x

/-- Uniform edge-capacity bound `‖φ_i‖_∞ ≤ C`. -/
def CapBounded {n : ℕ} (C : ℝ) (φ : EdgeField n) : Prop :=
  ∀ (i : Fin n) (x : Cube n), |φ i x| ≤ C

/-- Discrete divergence `div φ (x) = ∑_i φ_i(x)`. -/
def edgeDiv {n : ℕ} (φ : EdgeField n) (x : Cube n) : ℝ :=
  ∑ i : Fin n, φ i x

/-- Total variation `∑_i 𝔼[|D_i h|]` of a real-valued function `h : Cube n → ℝ`. -/
noncomputable def totalVar {n : ℕ} (h : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, expect (fun x => |GrossLSICut.deriv i h x|)

/-- Optimal capacity-`C` Bourgain–Brezis `L¹` routing residual
    `OPT(u; C) = inf { 𝔼[|u - div φ|] | IsEdgeField φ ∧ ‖φ_i‖_∞ ≤ C }`. -/
noncomputable def optBB {n : ℕ} (u : Cube n → ℝ) (C : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ φ : EdgeField n, IsEdgeField φ ∧ CapBounded C φ ∧
    v = expect (fun x => |u x - edgeDiv φ x|) }

/-- Equivalence between antisymmetric edge fields and coordinate derivatives of unrestricted fields:
    taking `φ_i = D_i ψ_i` is always an antisymmetric edge field preserving `‖·‖_∞ ≤ C`,
    and every antisymmetric edge field satisfies `D_i φ_i = φ_i`. -/
lemma isEdgeField_deriv {n : ℕ} (ψ : EdgeField n) :
    IsEdgeField (fun i => GrossLSICut.deriv i (ψ i)) := by
  intro i x
  unfold GrossLSICut.deriv
  dsimp only
  rw [flipCoord_involutive]
  ring

lemma capBounded_deriv {n : ℕ} {C : ℝ} {ψ : EdgeField n} (hψ : CapBounded C ψ) :
    CapBounded C (fun i => GrossLSICut.deriv i (ψ i)) := by
  intro i x
  unfold GrossLSICut.deriv
  have h1 := hψ i x
  have h2 := hψ i (flipCoord x i)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma isEdgeField_iff_deriv {n : ℕ} (φ : EdgeField n) :
    IsEdgeField φ ↔ ∀ i x, GrossLSICut.deriv i (φ i) x = φ i x := by
  constructor
  · intro hφ i x
    unfold GrossLSICut.deriv
    rw [hφ i x]; ring
  · intro h i x
    have h1 := h i x
    have h2 := h i (flipCoord x i)
    unfold GrossLSICut.deriv at h1 h2
    rw [flipCoord_involutive] at h2
    linarith

lemma expect_edgeField_zero {n : ℕ} {φ : EdgeField n} (hφ : IsEdgeField φ) (i : Fin n) :
    expect (φ i) = 0 := by
  have h1 : expect (φ i) = -expect (φ i) := by
    calc
      expect (φ i) = expect (fun x => φ i (flipCoord x i)) := (expect_flipCoord i (φ i)).symm
      _ = expect (fun x => -φ i x) := expect_congr fun x => hφ i x
      _ = -expect (φ i) := expect_neg (φ i)
  linarith

lemma expect_edgeDiv_zero {n : ℕ} {φ : EdgeField n} (hφ : IsEdgeField φ) :
    expect (edgeDiv φ) = 0 := by
  unfold edgeDiv
  rw [expect_sum]
  exact sum_eq_zero fun i _ => expect_edgeField_zero hφ i

/-- Discrete integration by parts: `𝔼[h · div φ] = ∑_i 𝔼[D_i h · φ_i]` for any antisymmetric `φ`. -/
lemma expect_mul_edgeDiv {n : ℕ} {φ : EdgeField n} (hφ : IsEdgeField φ) (h : Cube n → ℝ) :
    expect (fun x => h x * edgeDiv φ x) =
      ∑ i : Fin n, expect (fun x => GrossLSICut.deriv i h x * φ i x) := by
  unfold edgeDiv
  simp_rw [mul_sum]
  rw [expect_sum]
  refine sum_congr rfl fun i _ => ?_
  have hflip : expect (fun x => h x * φ i x) = -expect (fun x => h (flipCoord x i) * φ i x) := by
    calc
      expect (fun x => h x * φ i x)
          = expect (fun x => h (flipCoord x i) * φ i (flipCoord x i)) :=
            (expect_flipCoord i (fun x => h x * φ i x)).symm
      _ = expect (fun x => -(h (flipCoord x i) * φ i x)) :=
            expect_congr fun x => by rw [hφ i x]; ring
      _ = -expect (fun x => h (flipCoord x i) * φ i x) := expect_neg _
  have havg : expect (fun x => GrossLSICut.deriv i h x * φ i x) =
      (expect (fun x => h x * φ i x) - expect (fun x => h (flipCoord x i) * φ i x)) / 2 := by
    rw [← expect_sub, ← expect_div_const]
    refine expect_congr fun x => ?_
    unfold GrossLSICut.deriv; ring
  linarith

lemma expect_mul_edgeDiv_le {n : ℕ} {C : ℝ} {φ : EdgeField n}
    (hφ : IsEdgeField φ) (hcap : CapBounded C φ) (h : Cube n → ℝ) :
    expect (fun x => h x * edgeDiv φ x) ≤ C * totalVar h := by
  rw [expect_mul_edgeDiv hφ h]
  unfold totalVar
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← expect_const_mul]
  refine expect_mono fun x => ?_
  have h1 : GrossLSICut.deriv i h x * φ i x ≤ |GrossLSICut.deriv i h x| * |φ i x| := by
    calc
      GrossLSICut.deriv i h x * φ i x ≤ |GrossLSICut.deriv i h x * φ i x| := le_abs_self _
      _ = |GrossLSICut.deriv i h x| * |φ i x| := abs_mul _ _
  have h2 : |GrossLSICut.deriv i h x| * |φ i x| ≤ |GrossLSICut.deriv i h x| * C :=
    mul_le_mul_of_nonneg_left (hcap i x) (abs_nonneg _)
  linarith

lemma totalVar_eq_totalInfluence_of_isBoolean {n : ℕ} {h : Cube n → ℝ} (hh : IsBoolean h) :
    totalVar h = totalInfluence h := by
  unfold totalVar totalInfluence influence
  refine sum_congr rfl fun i _ => expect_congr fun x => ?_
  unfold GrossLSICut.deriv
  rcases hh x with h1 | h1 <;> rcases hh (flipCoord x i) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

lemma totalVar_nonneg {n : ℕ} (h : Cube n → ℝ) : 0 ≤ totalVar h :=
  sum_nonneg fun _ _ => expect_nonneg fun _ => abs_nonneg _

/-- Existence of a `BoxL2` minimizer over the compact convex box `{ φ | IsEdgeField φ ∧ ‖φ_i‖_∞ ≤ C }`. -/
lemma boxL2_exists_minimizer {n : ℕ} (u : Cube n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ φ : EdgeField n, IsEdgeField φ ∧ CapBounded C φ ∧
      ∀ ψ : EdgeField n, IsEdgeField ψ → CapBounded C ψ →
        expect (fun x => (u x - edgeDiv φ x) ^ 2) ≤ expect (fun x => (u x - edgeDiv ψ x) ^ 2) := by
  let K : Set (EdgeField n) := { φ | IsEdgeField φ ∧ CapBounded C φ }
  let B : Set (EdgeField n) := Set.pi Set.univ fun (_ : Fin n) => Set.pi Set.univ fun (_ : Cube n) => Set.Icc (-C) C
  let A : Set (EdgeField n) := ⋂ (i : Fin n) (x : Cube n), { φ : EdgeField n | φ i (flipCoord x i) + φ i x = 0 }
  have hK_eq : K = B ∩ A := by
    ext φ
    simp only [K, B, A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Icc, Set.mem_iInter, IsEdgeField, CapBounded]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i x => abs_le.mp (h2 i x), fun i x => by rw [h1 i x]; ring⟩
    · rintro ⟨h2, h1⟩
      exact ⟨fun i x => by linarith [h1 i x], fun i x => abs_le.mpr (h2 i x)⟩
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hA_closed : IsClosed A :=
    isClosed_iInter fun i => isClosed_iInter fun x => by
      have h1 : Continuous (fun φ : EdgeField n => φ i (flipCoord x i)) :=
        (continuous_apply (flipCoord x i)).comp (continuous_apply i)
      have h2 : Continuous (fun φ : EdgeField n => φ i x) :=
        (continuous_apply x).comp (continuous_apply i)
      exact isClosed_eq (h1.add h2) continuous_const
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact hB_compact.inter_right hA_closed
  have hK_nonempty : K.Nonempty :=
    ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ => by simpa using hC⟩
  let J : EdgeField n → ℝ := fun φ => expect (fun x => (u x - edgeDiv φ x) ^ 2)
  have hJ_cont : Continuous J := by
    unfold J GrossLSICut.expect edgeDiv
    refine Continuous.div_const ?_ _
    refine continuous_finsetSum _ fun x _ => ?_
    refine (continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply x).comp (continuous_apply i))).pow 2
  obtain ⟨φ, hφK, hφmin⟩ := hK_compact.exists_isMinOn hK_nonempty hJ_cont.continuousOn
  exact ⟨φ, hφK.1, hφK.2, fun ψ hψ1 hψ2 => hφmin ⟨hψ1, hψ2⟩⟩

/-- Predicate characterizing a `BoxL2` minimizer for `(u, C)`. -/
def IsBoxL2Min {n : ℕ} (u : Cube n → ℝ) (C : ℝ) (φ : EdgeField n) : Prop :=
  IsEdgeField φ ∧ CapBounded C φ ∧
    ∀ ψ : EdgeField n, IsEdgeField ψ → CapBounded C ψ →
      expect (fun x => (u x - edgeDiv φ x) ^ 2) ≤ expect (fun x => (u x - edgeDiv ψ x) ^ 2)

/-- **Uniqueness of the `BoxL2` residual** by strict convexity (parallelogram identity). -/
lemma boxL2_residual_unique {n : ℕ} {u : Cube n → ℝ} {C : ℝ} {φ₁ φ₂ : EdgeField n}
    (h1 : IsBoxL2Min u C φ₁) (h2 : IsBoxL2Min u C φ₂) :
    ∀ x : Cube n, u x - edgeDiv φ₁ x = u x - edgeDiv φ₂ x := by
  let φm : EdgeField n := fun i x => (φ₁ i x + φ₂ i x) / 2
  have hφm_edge : IsEdgeField φm := fun i x => by
    dsimp [φm]; rw [h1.1 i x, h2.1 i x]; ring
  have hφm_cap : CapBounded C φm := fun i x => by
    dsimp [φm]
    have ha := abs_le.mp (h1.2.1 i x)
    have hb := abs_le.mp (h2.2.1 i x)
    rw [abs_le]; constructor <;> linarith
  have hdiv_mid : ∀ x, u x - edgeDiv φm x = ((u x - edgeDiv φ₁ x) + (u x - edgeDiv φ₂ x)) / 2 := by
    intro x; unfold edgeDiv φm; rw [← sum_div, sum_add_distrib]; ring
  have hpar : expect (fun x => (u x - edgeDiv φm x) ^ 2) +
      expect (fun x => (((u x - edgeDiv φ₁ x) - (u x - edgeDiv φ₂ x)) / 2) ^ 2) =
      (expect (fun x => (u x - edgeDiv φ₁ x) ^ 2) + expect (fun x => (u x - edgeDiv φ₂ x) ^ 2)) / 2 := by
    rw [← expect_add, ← expect_add, ← expect_div_const]
    refine expect_congr fun x => by rw [hdiv_mid x]; ring
  have hle1 : expect (fun x => (u x - edgeDiv φ₁ x) ^ 2) ≤ expect (fun x => (u x - edgeDiv φm x) ^ 2) :=
    h1.2.2 φm hφm_edge hφm_cap
  have hle2 : expect (fun x => (u x - edgeDiv φ₂ x) ^ 2) ≤ expect (fun x => (u x - edgeDiv φm x) ^ 2) :=
    h2.2.2 φm hφm_edge hφm_cap
  have hsq0 : expect (fun x => (((u x - edgeDiv φ₁ x) - (u x - edgeDiv φ₂ x)) / 2) ^ 2) = 0 := by
    have hnn : 0 ≤ expect (fun x => (((u x - edgeDiv φ₁ x) - (u x - edgeDiv φ₂ x)) / 2) ^ 2) :=
      expect_nonneg fun _ => sq_nonneg _
    linarith
  unfold GrossLSICut.expect at hsq0
  have hsum0 : ∑ x : Cube n, (((u x - edgeDiv φ₁ x) - (u x - edgeDiv φ₂ x)) / 2) ^ 2 = 0 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_eq_zero_iff.mp hsq0).resolve_right h2pos.ne'
  have hall := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0
  intro x
  have hx := hall x (mem_univ x)
  have hzero : ((u x - edgeDiv φ₁ x) - (u x - edgeDiv φ₂ x)) / 2 = 0 := sq_eq_zero_iff.mp hx
  linarith

/-- **KKT Edge Saturation for `BoxL2`**:
    If `D_i r*(x) > 0` then `φ*_i(x) = C`; if `D_i r*(x) < 0` then `φ*_i(x) = -C`. -/
lemma boxL2_kkt_pos {n : ℕ} {u : Cube n → ℝ} {C : ℝ} {φ : EdgeField n}
    (hmin : IsBoxL2Min u C φ) (i : Fin n) (x : Cube n)
    (hpos : 0 < GrossLSICut.deriv i (fun y => u y - edgeDiv φ y) x) :
    φ i x = C := by
  have hcap := abs_le.mp (hmin.2.1 i x)
  by_contra hne
  have hlt : φ i x < C := lt_of_le_of_ne hcap.2 hne
  set r : Cube n → ℝ := fun y => u y - edgeDiv φ y
  set ε : ℝ := min (C - φ i x) (GrossLSICut.deriv i r x)
  have hε_pos : 0 < ε := lt_min (by linarith) hpos
  have hε_le_gap : ε ≤ C - φ i x := min_le_left _ _
  have hε_le_d : ε ≤ GrossLSICut.deriv i r x := min_le_right _ _
  have hxf_ne : flipCoord x i ≠ x := by
    intro heq
    have h1 := congrArg (fun y : Cube n => y i) heq
    simp [flipCoord] at h1
  let δ : EdgeField n := fun j y =>
    if j = i ∧ y = x then 1 else if j = i ∧ y = flipCoord x i then -1 else 0
  let ψ : EdgeField n := fun j y => φ j y + ε * δ j y
  have hψ_edge : IsEdgeField ψ := by
    intro j y
    dsimp [ψ, δ]
    rw [hmin.1 j y]
    by_cases hj : j = i
    · subst hj
      by_cases hyx : y = x
      · subst hyx
        simp [hxf_ne]; ring
      · by_cases hyf : y = flipCoord x j
        · subst hyf
          simp [flipCoord_involutive, hxf_ne]; ring
        · have h1 : flipCoord y j ≠ x := fun h => hyf (by rw [← h, flipCoord_involutive])
          have h2 : flipCoord y j ≠ flipCoord x j := fun h =>
            hyx (by have := congrArg (fun z => flipCoord z j) h; simpa using this)
          simp [hyx, hyf, h1, h2]
    · simp [hj]
  have hψ_cap : CapBounded C ψ := by
    intro j y
    dsimp [ψ, δ]
    by_cases hj : j = i
    · subst hj
      by_cases hyx : y = x
      · subst hyx
        simp only [and_self, ↓reduceIte, mul_one]
        rw [abs_le]; constructor <;> linarith
      · by_cases hyf : y = flipCoord x j
        · subst hyf
          simp only [hxf_ne, and_false, ↓reduceIte, and_self, mul_neg, mul_one]
          rw [hmin.1 j x, abs_le]; constructor <;> linarith
        · simp only [hyx, hyf, and_false, ↓reduceIte, mul_zero, add_zero]
          exact hmin.2.1 j y
    · simp only [hj, false_and, ↓reduceIte, mul_zero, add_zero]
      exact hmin.2.1 j y
  have hdiv_ψ : ∀ y : Cube n, u y - edgeDiv ψ y =
      if y = x then r x - ε else if y = flipCoord x i then r (flipCoord x i) + ε else r y := by
    intro y
    have hsum : edgeDiv ψ y = edgeDiv φ y + ε * δ i y := by
      unfold edgeDiv ψ
      rw [sum_add_distrib]
      congr 1
      rw [← add_sum_erase _ _ (mem_univ i)]
      have h0 : ∑ j ∈ univ.erase i, ε * δ j y = 0 :=
        sum_eq_zero fun j hj => by dsimp [δ]; rw [if_neg (fun h => (mem_erase.mp hj).1 h.1), if_neg (fun h => (mem_erase.mp hj).1 h.1), mul_zero]
      rw [h0, add_zero]
    rw [hsum]
    dsimp [r, δ]
    by_cases hyx : y = x
    · subst hyx; simp; ring
    · by_cases hyf : y = flipCoord x i
      · subst hyf; simp [hxf_ne]; ring
      · simp [hyx, hyf]
  have hdiff : expect (fun y => (u y - edgeDiv ψ y) ^ 2) - expect (fun y => (r y) ^ 2) =
      (-4 * ε * GrossLSICut.deriv i r x + 2 * ε ^ 2) / (2 : ℝ) ^ n := by
    rw [← expect_sub]
    unfold GrossLSICut.expect
    congr 1
    have hpt : ∀ y : Cube n, (u y - edgeDiv ψ y) ^ 2 - (r y) ^ 2 =
        (if y = x then -2 * ε * r x + ε ^ 2 else 0) +
        (if y = flipCoord x i then 2 * ε * r (flipCoord x i) + ε ^ 2 else 0) := by
      intro y; rw [hdiv_ψ y]
      by_cases hyx : y = x
      · subst hyx; simp [hxf_ne.symm]; ring
      · by_cases hyf : y = flipCoord x i
        · subst hyf; simp [hxf_ne]; ring
        · simp [hyx, hyf]
    simp_rw [hpt, sum_add_distrib, sum_ite_eq', mem_univ]
    simp only [↓reduceIte]
    unfold GrossLSICut.deriv; ring
  have hneg : (-4 * ε * GrossLSICut.deriv i r x + 2 * ε ^ 2) / (2 : ℝ) ^ n < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith
  have hle := hmin.2.2 ψ hψ_edge hψ_cap
  dsimp [r] at hdiff
  linarith

lemma boxL2_kkt_neg {n : ℕ} {u : Cube n → ℝ} {C : ℝ} {φ : EdgeField n}
    (hmin : IsBoxL2Min u C φ) (i : Fin n) (x : Cube n)
    (hneg : GrossLSICut.deriv i (fun y => u y - edgeDiv φ y) x < 0) :
    φ i x = -C := by
  have hpos : 0 < GrossLSICut.deriv i (fun y => u y - edgeDiv φ y) (flipCoord x i) := by
    unfold GrossLSICut.deriv at hneg ⊢
    rw [flipCoord_involutive]; linarith
  have h1 := boxL2_kkt_pos hmin i (flipCoord x i) hpos
  rw [hmin.1 i x] at h1
  linarith

/-- **Part I.1 (`boxL2_exists_unique_residual`)**:
    Existence and uniqueness of the `BoxL2` residual `r* = u - edgeDiv φ*`, with KKT edge saturation
    and the exact Pythagorean identity `𝔼[(r*)²] + C * ∑_i 𝔼[|D_i r*|] = 𝔼[r* · u]`. -/
theorem boxL2_exists_unique_residual {n : ℕ} (u : Cube n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ r : Cube n → ℝ,
      (∃ φ : EdgeField n, IsBoxL2Min u C φ ∧ r = fun x => u x - edgeDiv φ x) ∧
      (∀ φ : EdgeField n, IsBoxL2Min u C φ → ∀ x, u x - edgeDiv φ x = r x) ∧
      (∀ φ : EdgeField n, IsBoxL2Min u C φ → ∀ i x,
        GrossLSICut.deriv i r x ≠ 0 →
        φ i x = if 0 < GrossLSICut.deriv i r x then C else -C) ∧
      expect (fun x => (r x) ^ 2) + C * totalVar r = expect (fun x => r x * u x) := by
  obtain ⟨φ₀, h1, h2, h3⟩ := boxL2_exists_minimizer u hC
  have hmin₀ : IsBoxL2Min u C φ₀ := ⟨h1, h2, h3⟩
  let r : Cube n → ℝ := fun x => u x - edgeDiv φ₀ x
  refine ⟨r, ⟨φ₀, hmin₀, rfl⟩, fun φ hφ x => boxL2_residual_unique hφ hmin₀ x, ?_, ?_⟩
  · intro φ hφ i x hne
    have hreq : (fun y => u y - edgeDiv φ y) = r := funext (boxL2_residual_unique hφ hmin₀)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_neg (not_lt.mpr hlt.le)]
      exact boxL2_kkt_neg hφ i x (by rw [hreq]; exact hlt)
    · rw [if_pos hgt]
      exact boxL2_kkt_pos hφ i x (by rw [hreq]; exact hgt)
  · have hpair : expect (fun x => r x * edgeDiv φ₀ x) = C * totalVar r := by
      rw [expect_mul_edgeDiv h1 r]
      unfold totalVar
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← expect_const_mul]
      refine expect_congr fun x => ?_
      rcases lt_trichotomy (GrossLSICut.deriv i r x) 0 with hlt | heq | hgt
      · have hφ := boxL2_kkt_neg hmin₀ i x hlt
        rw [hφ, abs_of_neg hlt]; ring
      · rw [heq, abs_zero]; ring
      · have hφ := boxL2_kkt_pos hmin₀ i x hgt
        rw [hφ, abs_of_pos hgt]; ring
    have hsplit : expect (fun x => r x * u x) =
        expect (fun x => (r x) ^ 2) + expect (fun x => r x * edgeDiv φ₀ x) := by
      rw [← expect_add]
      refine expect_congr fun x => by dsimp [r]; ring
    linarith

/-- Every convex function `Ψ : ℝ → ℝ` admits a monotone subgradient `g : ℝ → ℝ`
    (the right-derivative infimum of forward secant slopes, zero calculus). -/
private lemma convexOn_exists_monotone_subgradient {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ Set.univ Ψ) :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∀ a b : ℝ, Ψ a + g a * (b - a) ≤ Ψ b := by
  let S : ℝ → Set ℝ := fun a => { s : ℝ | ∃ y : ℝ, a < y ∧ s = (Ψ y - Ψ a) / (y - a) }
  have hsec : ∀ {x y z : ℝ}, x < y → y < z →
      (Ψ y - Ψ x) / (y - x) ≤ (Ψ z - Ψ y) / (z - y) := by
    intro x y z hxy hyz
    have hzx : 0 < z - x := by linarith
    have hyx : 0 < y - x := by linarith
    have hzy : 0 < z - y := by linarith
    have hsum1 : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
      field_simp [hzx.ne']; ring
    have hcomb : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
      simp only [smul_eq_mul]; field_simp [hzx.ne']; ring
    have hcvx := hΨ.2 (Set.mem_univ x) (Set.mem_univ z)
      (div_nonneg hzy.le hzx.le) (div_nonneg hyx.le hzx.le) hsum1
    rw [hcomb] at hcvx
    simp only [smul_eq_mul] at hcvx
    have hmul := mul_le_mul_of_nonneg_right hcvx hzx.le
    have hlhs : ((z - y) / (z - x) * Ψ x + (y - x) / (z - x) * Ψ z) * (z - x) =
        (z - y) * Ψ x + (y - x) * Ψ z := by
      field_simp [hzx.ne']
    rw [div_le_div_iff₀ hyx hzy]
    nlinarith
  have hS_ne : ∀ a : ℝ, (S a).Nonempty := fun a =>
    ⟨(Ψ (a + 1) - Ψ a) / ((a + 1) - a), a + 1, by linarith, rfl⟩
  have hS_bdd : ∀ a : ℝ, BddBelow (S a) := fun a =>
    ⟨(Ψ a - Ψ (a - 1)) / (a - (a - 1)), by
      rintro s ⟨y, hay, rfl⟩
      exact hsec (by linarith) hay⟩
  let g : ℝ → ℝ := fun a => sInf (S a)
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine le_csInf (hS_ne b) ?_
      rintro s ⟨y, hby, rfl⟩
      have h1 : g a ≤ (Ψ b - Ψ a) / (b - a) := csInf_le (hS_bdd a) ⟨b, hlt, rfl⟩
      have h2 : (Ψ b - Ψ a) / (b - a) ≤ (Ψ y - Ψ b) / (y - b) := hsec hlt hby
      exact h1.trans h2
  · intro a b
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · have hle : (Ψ a - Ψ b) / (a - b) ≤ g a := by
        refine le_csInf (hS_ne a) ?_
        rintro s ⟨y, hay, rfl⟩
        exact hsec hlt hay
      have hab : 0 < a - b := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hab.le
      rw [div_mul_cancel₀ _ hab.ne'] at hmul
      linarith
    · linarith
    · have hle : g a ≤ (Ψ b - Ψ a) / (b - a) := csInf_le (hS_bdd a) ⟨b, hgt, rfl⟩
      have hba : 0 < b - a := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hba.le
      rw [div_mul_cancel₀ _ hba.ne'] at hmul
      linarith

/-- **Part I.2 (`boxL2_universal_convex_opt`)**:
    Any `BoxL2` minimizer `φ*` simultaneously minimizes `𝔼[Ψ(u - div φ)]` over all
    capacity-`C` antisymmetric edge fields for EVERY convex `Ψ : ℝ → ℝ`. -/
theorem boxL2_universal_convex_opt {n : ℕ} {u : Cube n → ℝ} {C : ℝ} {φstar : EdgeField n}
    (hmin : IsBoxL2Min u C φstar) {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ Set.univ Ψ)
    {φ : EdgeField n} (hφ : IsEdgeField φ) (hcap : CapBounded C φ) :
    expect (fun x => Ψ (u x - edgeDiv φstar x)) ≤ expect (fun x => Ψ (u x - edgeDiv φ x)) := by
  obtain ⟨g, hg_mono, hg_sub⟩ := convexOn_exists_monotone_subgradient hΨ
  let rstar : Cube n → ℝ := fun x => u x - edgeDiv φstar x
  let r : Cube n → ℝ := fun x => u x - edgeDiv φ x
  let h : Cube n → ℝ := fun x => g (rstar x)
  have hsub : expect (fun x => h x * (r x - rstar x)) ≤
      expect (fun x => Ψ (r x)) - expect (fun x => Ψ (rstar x)) := by
    rw [← expect_sub]
    refine expect_mono fun x => ?_
    have := hg_sub (rstar x) (r x)
    linarith
  have hdiff_eq : ∀ x, r x - rstar x = edgeDiv (fun i y => φstar i y - φ i y) x := by
    intro x; dsimp [r, rstar]; unfold edgeDiv; rw [sum_sub_distrib]; ring
  have hdiff_edge : IsEdgeField (fun i y => φstar i y - φ i y) := fun i y => by
    dsimp only; rw [hmin.1 i y, hφ i y]; ring
  have hpair_nn : 0 ≤ expect (fun x => h x * (r x - rstar x)) := by
    have heq : expect (fun x => h x * (r x - rstar x)) =
        expect (fun x => h x * edgeDiv (fun i y => φstar i y - φ i y) x) :=
      expect_congr fun x => by rw [hdiff_eq x]
    rw [heq, expect_mul_edgeDiv hdiff_edge h]
    refine sum_nonneg fun i _ => expect_nonneg fun x => ?_
    rcases lt_trichotomy (GrossLSICut.deriv i h x) 0 with hlt | heq0 | hgt
    · have hr_neg : GrossLSICut.deriv i rstar x < 0 := by
        unfold GrossLSICut.deriv at hlt ⊢
        have hglt : g (rstar x) < g (rstar (flipCoord x i)) := by dsimp [h] at hlt; linarith
        by_contra hge; push Not at hge
        have : rstar (flipCoord x i) ≤ rstar x := by linarith
        linarith [hg_mono this]
      have hφs := boxL2_kkt_neg hmin i x hr_neg
      have hφc := (abs_le.mp (hcap i x)).1
      nlinarith
    · rw [heq0, zero_mul]
    · have hr_pos : 0 < GrossLSICut.deriv i rstar x := by
        unfold GrossLSICut.deriv at hgt ⊢
        have hggt : g (rstar (flipCoord x i)) < g (rstar x) := by dsimp [h] at hgt; linarith
        by_contra hle; push Not at hle
        have : rstar x ≤ rstar (flipCoord x i) := by linarith
        linarith [hg_mono this]
      have hφs := boxL2_kkt_pos hmin i x hr_pos
      have hφc := (abs_le.mp (hcap i x)).2
      nlinarith
  linarith

lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (fun t : ℝ => |t|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ => by
    simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

/-- Any `BoxL2` minimizer achieves the exact `L¹` optimum `optBB u C`. -/
lemma optBB_eq_boxL2_l1 {n : ℕ} {u : Cube n → ℝ} {C : ℝ} {φstar : EdgeField n}
    (hmin : IsBoxL2Min u C φstar) :
    optBB u C = expect (fun x => |u x - edgeDiv φstar x|) := by
  unfold optBB
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact expect_nonneg fun _ => abs_nonneg _⟩
      ⟨φstar, hmin.1, hmin.2.1, rfl⟩
  · refine le_csInf ⟨expect (fun x => |u x - edgeDiv φstar x|), φstar, hmin.1, hmin.2.1, rfl⟩ ?_
    rintro _ ⟨φ, hφ, hcap, rfl⟩
    exact boxL2_universal_convex_opt hmin convexOn_abs_univ hφ hcap

lemma optBB_nonneg {n : ℕ} (u : Cube n → ℝ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ optBB u C := by
  obtain ⟨φ, h1, h2, h3⟩ := boxL2_exists_minimizer u hC
  rw [optBB_eq_boxL2_l1 ⟨h1, h2, h3⟩]
  exact expect_nonneg fun _ => abs_nonneg _

lemma optBB_le_expect_abs {n : ℕ} {u : Cube n → ℝ} {C : ℝ} {φ : EdgeField n}
    (hφ : IsEdgeField φ) (hcap : CapBounded C φ) :
    optBB u C ≤ expect (fun x => |u x - edgeDiv φ x|) := by
  unfold optBB
  exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact expect_nonneg fun _ => abs_nonneg _⟩
    ⟨φ, hφ, hcap, rfl⟩

/-- Weak duality: for every `h` with `|h x| ≤ 1`, `𝔼[u h] - C * totalVar h ≤ optBB u C`. -/
lemma dual_le_optBB {n : ℕ} (u : Cube n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : Cube n → ℝ) (hb : ∀ x, |h x| ≤ 1) :
    expect (fun x => u x * h x) - C * totalVar h ≤ optBB u C := by
  obtain ⟨φ, h1, h2, h3⟩ := boxL2_exists_minimizer u hC
  rw [optBB_eq_boxL2_l1 ⟨h1, h2, h3⟩]
  have hsplit : expect (fun x => u x * h x) =
      expect (fun x => (u x - edgeDiv φ x) * h x) + expect (fun x => h x * edgeDiv φ x) := by
    rw [← expect_add]
    refine expect_congr fun x => by ring
  have h1_le : expect (fun x => (u x - edgeDiv φ x) * h x) ≤ expect (fun x => |u x - edgeDiv φ x|) := by
    refine expect_mono fun x => ?_
    calc
      (u x - edgeDiv φ x) * h x ≤ |(u x - edgeDiv φ x) * h x| := le_abs_self _
      _ = |u x - edgeDiv φ x| * |h x| := abs_mul _ _
      _ ≤ |u x - edgeDiv φ x| * 1 := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
      _ = |u x - edgeDiv φ x| := mul_one _
  have h2_le : expect (fun x => h x * edgeDiv φ x) ≤ C * totalVar h :=
    expect_mul_edgeDiv_le h1 h2 h
  linarith

/-- **Part I.3 (`optBB_eq_dual_max`)**:
    Exact convex duality and Boolean threshold exactness:
    `optBB u C = sSup_{|h| ≤ 1} (𝔼[u h] - C * ∑_i 𝔼[|D_i h|]) = sSup_{IsBoolean h} (𝔼[u h] - C * I(h))`,
    and the supremum is attained by an explicit Boolean maximizer. -/
theorem optBB_eq_dual_max {n : ℕ} (u : Cube n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    optBB u C = sSup { v : ℝ | ∃ h : Cube n → ℝ, (∀ x, |h x| ≤ 1) ∧
        v = expect (fun x => u x * h x) - C * totalVar h } ∧
    optBB u C = sSup { v : ℝ | ∃ h : Cube n → ℝ, IsBoolean h ∧
        v = expect (fun x => u x * h x) - C * totalInfluence h } ∧
    ∃ h : Cube n → ℝ, IsBoolean h ∧
      optBB u C = expect (fun x => u x * h x) - C * totalInfluence h := by
  obtain ⟨φstar, h1, h2, h3⟩ := boxL2_exists_minimizer u hC
  have hmin : IsBoxL2Min u C φstar := ⟨h1, h2, h3⟩
  let r : Cube n → ℝ := fun x => u x - edgeDiv φstar x
  have hopt_eq : optBB u C = expect (fun x => |r x|) := optBB_eq_boxL2_l1 hmin
  -- Construct the explicit threshold Boolean maximizer hpos (0 ↦ +1)
  let hpos : Cube n → ℝ := fun x => if 0 ≤ r x then 1 else -1
  have hhpos_bool : IsBoolean hpos := fun x => by dsimp [hpos]; split_ifs <;> simp
  -- hpos satisfies 𝔼[r * hpos] = 𝔼[|r|] AND 𝔼[hpos * div φstar] = C * I(hpos)
  have hpos_val : expect (fun x => u x * hpos x) - C * totalInfluence hpos = expect (fun x => |r x|) := by
    rw [← totalVar_eq_totalInfluence_of_isBoolean hhpos_bool]
    have hsplit : expect (fun x => u x * hpos x) =
        expect (fun x => r x * hpos x) + expect (fun x => hpos x * edgeDiv φstar x) := by
      rw [← expect_add]; refine expect_congr fun x => by dsimp [r]; ring
    have hr_abs : expect (fun x => r x * hpos x) = expect (fun x => |r x|) := by
      refine expect_congr fun x => ?_
      dsimp [hpos]; split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · push Not at h0; rw [abs_of_neg h0]; ring
    have hsat : expect (fun x => hpos x * edgeDiv φstar x) = C * totalVar hpos := by
      rw [expect_mul_edgeDiv h1 hpos]
      unfold totalVar; rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← expect_const_mul]
      refine expect_congr fun x => ?_
      unfold GrossLSICut.deriv
      dsimp only [hpos]
      by_cases hrx : 0 ≤ r x <;> by_cases hrf : 0 ≤ r (flipCoord x i)
      · simp [hrx, hrf]
      · push Not at hrf
        have hdr : 0 < GrossLSICut.deriv i r x := by unfold GrossLSICut.deriv; linarith
        have hφ := boxL2_kkt_pos hmin i x hdr
        rw [if_pos hrx, if_neg (not_le.mpr hrf), hφ]; norm_num
      · push Not at hrx
        have hdr : GrossLSICut.deriv i r x < 0 := by unfold GrossLSICut.deriv; linarith
        have hφ := boxL2_kkt_neg hmin i x hdr
        rw [if_neg (not_le.mpr hrx), if_pos hrf, hφ]; norm_num
      · simp [hrx, hrf]
    linarith
  have hbdd_real : BddAbove { v : ℝ | ∃ h : Cube n → ℝ, (∀ x, |h x| ≤ 1) ∧
      v = expect (fun x => u x * h x) - C * totalVar h } :=
    ⟨optBB u C, by rintro _ ⟨h, hb, rfl⟩; exact dual_le_optBB u hC h hb⟩
  have hbdd_bool : BddAbove { v : ℝ | ∃ h : Cube n → ℝ, IsBoolean h ∧
      v = expect (fun x => u x * h x) - C * totalInfluence h } :=
    ⟨optBB u C, by
      rintro _ ⟨h, hh, rfl⟩
      rw [← totalVar_eq_totalInfluence_of_isBoolean hh]
      exact dual_le_optBB u hC h fun x => by rcases hh x with h1 | h1 <;> rw [h1] <;> norm_num⟩
  have hpos_mem_bool : optBB u C ∈ { v : ℝ | ∃ h : Cube n → ℝ, IsBoolean h ∧
      v = expect (fun x => u x * h x) - C * totalInfluence h } :=
    ⟨hpos, hhpos_bool, by rw [hopt_eq, hpos_val]⟩
  have hpos_mem_real : optBB u C ∈ { v : ℝ | ∃ h : Cube n → ℝ, (∀ x, |h x| ≤ 1) ∧
      v = expect (fun x => u x * h x) - C * totalVar h } :=
    ⟨hpos, fun x => by rcases hhpos_bool x with h1 | h1 <;> rw [h1] <;> norm_num,
      by rw [hopt_eq, totalVar_eq_totalInfluence_of_isBoolean hhpos_bool, hpos_val]⟩
  refine ⟨?_, ?_, ⟨hpos, hhpos_bool, by rw [hopt_eq, hpos_val]⟩⟩
  · apply le_antisymm
    · exact le_csSup hbdd_real hpos_mem_real
    · refine csSup_le ⟨optBB u C, hpos_mem_real⟩ ?_
      rintro _ ⟨h, hb, rfl⟩; exact dual_le_optBB u hC h hb
  · apply le_antisymm
    · exact le_csSup hbdd_bool hpos_mem_bool
    · refine csSup_le ⟨optBB u C, hpos_mem_bool⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      rw [← totalVar_eq_totalInfluence_of_isBoolean hh]
      exact dual_le_optBB u hC h fun x => by rcases hh x with h1 | h1 <;> rw [h1] <;> norm_num

/-! ## Part II. Exact Conjunction-Gate Residual Formula & Uniform Fourier-Ball Equivalence -/

/-! ### Part II.1 Martingale-Exposure Edge Field & Cube-Split Algebra -/

/-- Updating a single coordinate `j` to `b` averages uniformly with `!b` under `expect`. -/
lemma expect_eq_avg_update {m : ℕ} (j : Fin m) (b : Bool) (F : Cube m → ℝ) :
    expect F =
      (expect (fun y' => F (Function.update y' j b)) +
        expect (fun y' => F (Function.update y' j (!b)))) / 2 := by
  have hflip : expect F = (expect F + expect (fun y' => F (flipCoord y' j))) / 2 := by
    rw [expect_flipCoord j F]; ring
  rw [hflip, ← expect_add, ← expect_add, ← expect_div_const, ← expect_div_const]
  refine expect_congr fun y' => ?_
  have hpt : F y' + F (flipCoord y' j) =
      F (Function.update y' j b) + F (Function.update y' j (!b)) := by
    by_cases hb : y' j = b
    · have h1 : Function.update y' j b = y' := by rw [← hb, Function.update_eq_self]
      have h2 : Function.update y' j (!b) = flipCoord y' j := by rw [← hb]; rfl
      rw [h1, h2]
    · have hnb : y' j = !b := by cases h : y' j <;> cases b <;> simp_all
      have h1 : Function.update y' j (!b) = y' := by rw [← hnb, Function.update_eq_self]
      have h2 : Function.update y' j b = flipCoord y' j := by
        unfold flipCoord; rw [hnb, Bool.not_not]
      rw [h1, h2, add_comm]
  rw [hpt]

/-- Prefix conditional expectation `𝔼[w | y_{< s}]` fixing the first `s` coordinates to `y`. -/
noncomputable def condExpPrefix {m : ℕ} (s : ℕ) (w : Cube m → ℝ) (y : Cube m) : ℝ :=
  expect (fun y' : Cube m => w (fun l : Fin m => if l.val < s then y l else y' l))

lemma condExpPrefix_zero {m : ℕ} (w : Cube m → ℝ) (y : Cube m) :
    condExpPrefix 0 w y = expect w := by
  unfold condExpPrefix
  refine expect_congr fun y' => by simp

lemma condExpPrefix_full {m : ℕ} (w : Cube m → ℝ) (y : Cube m) :
    condExpPrefix m w y = w y := by
  unfold condExpPrefix
  have hpt : ∀ y' : Cube m, w (fun l : Fin m => if l.val < m then y l else y' l) = w y := fun y' => by
    congr 1; ext l; rw [if_pos l.isLt]
  rw [expect_congr hpt, GrossLSICut.expect_const]

lemma condExpPrefix_eq_avg {m : ℕ} (w : Cube m → ℝ) (j : Fin m) (y : Cube m) :
    condExpPrefix j.val w y =
      (condExpPrefix (j.val + 1) w y + condExpPrefix (j.val + 1) w (flipCoord y j)) / 2 := by
  unfold condExpPrefix
  rw [expect_eq_avg_update j (y j)]
  congr 1; congr 1
  · refine expect_congr fun y' => ?_
    congr 1; ext l
    by_cases hlt : l.val < j.val
    · have hlt1 : l.val < j.val + 1 := by omega
      rw [if_pos hlt, if_pos hlt1]
    · by_cases heq : l = j
      · subst heq; simp [Function.update]
      · have hne : l.val ≠ j.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬ l.val < j.val + 1 := by omega
        rw [if_neg hlt, if_neg hnot1, Function.update_of_ne heq]
  · refine expect_congr fun y' => ?_
    congr 1; ext l
    by_cases hlt : l.val < j.val
    · have hlt1 : l.val < j.val + 1 := by omega
      have hne : l ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      rw [if_pos hlt, if_pos hlt1, flipCoord_apply_ne y hne]
    · by_cases heq : l = j
      · subst heq; simp [Function.update, flipCoord]
      · have hne : l.val ≠ j.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬ l.val < j.val + 1 := by omega
        rw [if_neg hlt, if_neg hnot1, Function.update_of_ne heq]

/-- Martingale-exposure edge field in canonical coordinate order `0, 1, ..., m - 1`:
    `φ_j(y) = 𝔼[w | y_{≤ j}] - 𝔼[w | y_{< j}]`. -/
noncomputable def martingaleField {m : ℕ} (w : Cube m → ℝ) : EdgeField m :=
  fun j y => condExpPrefix (j.val + 1) w y - condExpPrefix j.val w y

lemma martingaleField_eq_half_diff {m : ℕ} (w : Cube m → ℝ) (j : Fin m) (y : Cube m) :
    martingaleField w j y =
      (condExpPrefix (j.val + 1) w y - condExpPrefix (j.val + 1) w (flipCoord y j)) / 2 := by
  unfold martingaleField
  rw [condExpPrefix_eq_avg w j y]; ring

lemma isEdgeField_martingaleField {m : ℕ} (w : Cube m → ℝ) :
    IsEdgeField (martingaleField w) := by
  intro j y
  rw [martingaleField_eq_half_diff, martingaleField_eq_half_diff, flipCoord_involutive]; ring

lemma edgeDiv_martingaleField {m : ℕ} (w : Cube m → ℝ) (y : Cube m) :
    edgeDiv (martingaleField w) y = w y - expect w := by
  unfold edgeDiv martingaleField
  have hsum : ∑ j : Fin m, (condExpPrefix (j.val + 1) w y - condExpPrefix j.val w y) =
      ∑ k ∈ Finset.range m, (condExpPrefix (k + 1) w y - condExpPrefix k w y) :=
    Fin.sum_univ_eq_sum_range (fun k => condExpPrefix (k + 1) w y - condExpPrefix k w y) m
  rw [hsum, Finset.sum_range_sub (fun k => condExpPrefix k w y) m,
    condExpPrefix_full, condExpPrefix_zero]

lemma martingaleField_abs_le {m : ℕ} {w : Cube m → ℝ} {C : ℝ} (hw : ∀ y, |w y| ≤ C) :
    CapBounded C (martingaleField w) := by
  intro j y
  rw [martingaleField_eq_half_diff]
  have hbound : ∀ z : Cube m, |condExpPrefix (j.val + 1) w z| ≤ C := by
    intro z
    unfold condExpPrefix
    have h1 : |expect (fun y' : Cube m => w (fun l : Fin m => if l.val < j.val + 1 then z l else y' l))| ≤
        expect (fun y' : Cube m => |w (fun l : Fin m => if l.val < j.val + 1 then z l else y' l)|) := by
      unfold GrossLSICut.expect
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    refine h1.trans ?_
    calc
      expect (fun y' : Cube m => |w (fun l : Fin m => if l.val < j.val + 1 then z l else y' l)|)
          ≤ expect (fun _ : Cube m => C) := expect_mono fun y' => hw _
      _ = C := GrossLSICut.expect_const C
  have h1 := abs_le.mp (hbound y)
  have h2 := abs_le.mp (hbound (flipCoord y j))
  rw [abs_le]; constructor <;> linarith

/-- Splitting `Cube (k + m)` into its left `Cube k` and right `Cube m` projections. -/
def cubeLeft {k m : ℕ} (x : Cube (k + m)) : Cube k := fun i => x (Fin.castAdd m i)
def cubeRight {k m : ℕ} (x : Cube (k + m)) : Cube m := fun j => x (Fin.natAdd k j)
def cubeJoin {k m : ℕ} (z : Cube k) (y : Cube m) : Cube (k + m) := Fin.addCases z y

@[simp] lemma cubeLeft_cubeJoin {k m : ℕ} (z : Cube k) (y : Cube m) :
    cubeLeft (cubeJoin z y) = z := by
  ext i; simp [cubeLeft, cubeJoin]

@[simp] lemma cubeRight_cubeJoin {k m : ℕ} (z : Cube k) (y : Cube m) :
    cubeRight (cubeJoin z y) = y := by
  ext j; simp [cubeRight, cubeJoin]

@[simp] lemma cubeJoin_left_right {k m : ℕ} (x : Cube (k + m)) :
    cubeJoin (cubeLeft x) (cubeRight x) = x := by
  ext l
  refine Fin.addCases ?_ ?_ l
  · intro i; simp [cubeJoin, cubeLeft]
  · intro j; simp [cubeJoin, cubeRight]

def cubeSplitEquiv (k m : ℕ) : Cube k × Cube m ≃ Cube (k + m) where
  toFun p := cubeJoin p.1 p.2
  invFun x := (cubeLeft x, cubeRight x)
  left_inv p := Prod.ext (cubeLeft_cubeJoin p.1 p.2) (cubeRight_cubeJoin p.1 p.2)
  right_inv x := cubeJoin_left_right x

lemma expect_cubeJoin {k m : ℕ} (F : Cube (k + m) → ℝ) :
    expect F = expect (fun z : Cube k => expect (fun y : Cube m => F (cubeJoin z y))) := by
  unfold GrossLSICut.expect
  rw [← Fintype.sum_equiv (cubeSplitEquiv k m) (fun p => F (cubeSplitEquiv k m p)) F (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [cubeSplitEquiv, Equiv.coe_fn_mk, ← sum_div, div_div, ← pow_add, add_comm]

lemma flipCoord_cubeJoin_left {k m : ℕ} (z : Cube k) (y : Cube m) (i : Fin k) :
    flipCoord (cubeJoin z y) (Fin.castAdd m i) = cubeJoin (flipCoord z i) y := by
  ext l
  refine Fin.addCases ?_ ?_ l
  · intro i'
    by_cases h : i' = i
    · subst h; simp [cubeJoin, flipCoord]
    · have hne : Fin.castAdd m i' ≠ Fin.castAdd m i := fun heq => h (Fin.castAdd_injective k m heq)
      simp [cubeJoin, flipCoord, h, hne]
  · intro j
    have hne : Fin.natAdd k j ≠ Fin.castAdd m i := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp at h1; omega
    simp [cubeJoin, flipCoord, hne]

lemma flipCoord_cubeJoin_right {k m : ℕ} (z : Cube k) (y : Cube m) (j : Fin m) :
    flipCoord (cubeJoin z y) (Fin.natAdd k j) = cubeJoin z (flipCoord y j) := by
  ext l
  refine Fin.addCases ?_ ?_ l
  · intro i
    have hne : Fin.castAdd m i ≠ Fin.natAdd k j := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp at h1; omega
    simp [cubeJoin, flipCoord, hne]
  · intro j'
    by_cases h : j' = j
    · subst h; simp [cubeJoin, flipCoord]
    · have hne : Fin.natAdd k j' ≠ Fin.natAdd k j := fun heq => h (Fin.natAdd_injective m k heq)
      simp [cubeJoin, flipCoord, h, hne]

lemma edgeDiv_add {k m : ℕ} (φ : EdgeField (k + m)) (x : Cube (k + m)) :
    edgeDiv φ x =
      (∑ i : Fin k, φ (Fin.castAdd m i) x) + (∑ j : Fin m, φ (Fin.natAdd k j) x) := by
  unfold edgeDiv
  exact Fin.sum_univ_add (fun l => φ l x)

/-- Conjunction-gated function `U(z, y) = 1_{z = E} g(y)` on `Cube (k + m)`. -/
def conjGate {k m : ℕ} (E : Cube k) (g : Cube m → ℝ) : Cube (k + m) → ℝ :=
  fun x => if cubeLeft x = E then g (cubeRight x) else 0

private lemma convexOn_max_zero_sub (t : ℝ) : ConvexOn ℝ Set.univ (fun s : ℝ => max 0 (s - t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  have h1 : a * (x - t) ≤ a * max 0 (x - t) := mul_le_mul_of_nonneg_left (le_max_right _ _) ha
  have h2 : b * (y - t) ≤ b * max 0 (y - t) := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
  have hlin : a * x + b * y - t = a * (x - t) + b * (y - t) := by
    calc
      a * x + b * y - t = a * x + b * y - (a + b) * t := by rw [hab, one_mul]
      _ = a * (x - t) + b * (y - t) := by ring
  linarith

private lemma convexOn_max_zero_neg_sub (t : ℝ) : ConvexOn ℝ Set.univ (fun s : ℝ => max 0 (-s - t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  have h1 : a * (-x - t) ≤ a * max 0 (-x - t) := mul_le_mul_of_nonneg_left (le_max_right _ _) ha
  have h2 : b * (-y - t) ≤ b * max 0 (-y - t) := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
  have hlin : -(a * x + b * y) - t = a * (-x - t) + b * (-y - t) := by
    calc
      -(a * x + b * y) - t = -(a * x + b * y) - (a + b) * t := by rw [hab, one_mul]
      _ = a * (-x - t) + b * (-y - t) := by ring
  linarith

/-- **Part II.1 (`conjunction_gate_opt_formula`)**:
    For any `k ≥ 1`, `g : Cube m → ℝ`, `C ≥ 0`, `E : Cube k`, and unique `BoxL2` residual `r` of
    `g` at capacity `C`, setting `t = k * C`, `a = 𝔼[(r - t)_+]`, `b = 𝔼[(-r - t)_+]`, `m_g = 𝔼[g]`:
    `optBB (conjGate E g) C = (1 / 2)^k * (a + b + |m_g - a + b|)`. -/
theorem conjunction_gate_opt_formula {k m : ℕ} (hk : 1 ≤ k) (E : Cube k) (g : Cube m → ℝ)
    {C : ℝ} (hC : 0 ≤ C) {φ_g : EdgeField m} (hmin : IsBoxL2Min g C φ_g) :
    let r : Cube m → ℝ := fun y => g y - edgeDiv φ_g y
    let t : ℝ := (k : ℝ) * C
    let a : ℝ := expect (fun y => max 0 (r y - t))
    let b : ℝ := expect (fun y => max 0 (-r y - t))
    let m_g : ℝ := expect g
    optBB (conjGate E g) C = (1 / 2 : ℝ) ^ k * (a + b + |m_g - a + b|) := by
  intro r t a b m_g
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_nn : 0 ≤ t := mul_nonneg hkpos.le hC
  have hq_eq : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div_pow]
  have hmean_U : expect (conjGate E g) = (1 / 2 : ℝ) ^ k * m_g := by
    rw [expect_cubeJoin]
    have hinner : ∀ z : Cube k, expect (fun y : Cube m => conjGate E g (cubeJoin z y)) =
        if z = E then m_g else 0 := by
      intro z
      unfold conjGate
      simp only [cubeLeft_cubeJoin, cubeRight_cubeJoin]
      split_ifs
      · rfl
      · exact expect_zero
    simp_rw [hinner]
    unfold GrossLSICut.expect
    rw [sum_ite_eq' univ E (fun _ => m_g), if_pos (mem_univ E), hq_eq]
    ring
  apply le_antisymm
  · -- Upper bound: construct explicit feasible field φ on Cube (k + m)
    let h : Cube m → ℝ := fun y => max (-t) (min t (r y))
    have hh_abs : ∀ y : Cube m, |h y| ≤ t := fun y => by
      dsimp [h]; rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hh_div_k_abs : ∀ y : Cube m, |h y / (k : ℝ)| ≤ C := fun y => by
      rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
      exact (hh_abs y).trans (by dsimp [t]; ring_nf; exact le_rfl)
    have hr_sub_h : ∀ y : Cube m, r y - h y = max 0 (r y - t) - max 0 (-r y - t) := fun y => by
      dsimp [h]
      rcases le_total (r y) t with hle | hge
      · rw [min_eq_right hle]
        rcases le_total (-t) (r y) with hlo | hhi
        · rw [max_eq_right hlo, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left hhi, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_left hge, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith)]; ring
    have hr_sub_h_abs : ∀ y : Cube m, |r y - h y| = max 0 (r y - t) + max 0 (-r y - t) := fun y => by
      dsimp [h]
      rcases le_total (r y) t with hle | hge
      · rw [min_eq_right hle]
        rcases le_total (-t) (r y) with hlo | hhi
        · rw [max_eq_right hlo, max_eq_left (by linarith), max_eq_left (by linarith)]; simp
        · rw [max_eq_left hhi, max_eq_left (by linarith), max_eq_right (by linarith),
            abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_left hge, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
    have hexp_h : expect h = m_g - a + b := by
      have hmr : expect r = m_g := by
        dsimp [r, m_g]; rw [expect_sub, expect_edgeDiv_zero hmin.1, sub_zero]
      have hdiff : expect r - expect h = a - b := by
        rw [← expect_sub, expect_congr hr_sub_h, expect_sub]
      linarith
    have hexp_rh_abs : expect (fun y => |r y - h y|) = a + b := by
      rw [expect_congr hr_sub_h_abs, expect_add]
    let ψ : EdgeField m := martingaleField (fun y => h y / (k : ℝ))
    have hψ_edge : IsEdgeField ψ := isEdgeField_martingaleField _
    have hψ_cap : CapBounded C ψ := martingaleField_abs_le hh_div_k_abs
    have hψ_div : ∀ y : Cube m, edgeDiv ψ y = h y / (k : ℝ) - expect h / (k : ℝ) := fun y => by
      dsimp [ψ]; rw [edgeDiv_martingaleField, expect_div_const]
    -- Define the explicit gate + data field φ on Cube (k + m)
    let φ : EdgeField (k + m) := fun l x =>
      Fin.addCases
        (fun i => if cubeLeft x = E then h (cubeRight x) / (k : ℝ)
                  else if cubeLeft x = flipCoord E i then -(h (cubeRight x) / (k : ℝ)) else 0)
        (fun j => if cubeLeft x = E then φ_g j (cubeRight x)
                  else if ∃ i : Fin k, cubeLeft x = flipCoord E i then ψ j (cubeRight x) else 0)
        l
    have hE_ne_flip : ∀ i : Fin k, E ≠ flipCoord E i := fun i heq => by
      have h1 := congrArg (fun z : Cube k => z i) heq
      simp [flipCoord] at h1
    have hflip_inj : ∀ i₁ i₂ : Fin k, flipCoord E i₁ = flipCoord E i₂ → i₁ = i₂ := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 := congrArg (fun z : Cube k => z i₁) heq
      rw [flipCoord_apply_same, flipCoord_apply_ne E hne] at h1
      cases E i₁ <;> simp at h1
    have hφ_edge : IsEdgeField φ := by
      intro l x
      rw [← cubeJoin_left_right x]
      set z := cubeLeft x
      set y := cubeRight x
      refine Fin.addCases ?_ ?_ l
      · intro i
        rw [flipCoord_cubeJoin_left]
        dsimp [φ]; simp only [Fin.addCases_left, cubeLeft_cubeJoin, cubeRight_cubeJoin]
        by_cases hzE : z = E
        · rw [hzE]; simp [(hE_ne_flip i).symm]
        · by_cases hzf : z = flipCoord E i
          · rw [hzf]; simp [flipCoord_involutive, (hE_ne_flip i).symm]
          · have h1 : flipCoord z i ≠ E := fun heq => hzf (by rw [← heq, flipCoord_involutive])
            have h2 : flipCoord z i ≠ flipCoord E i := fun heq =>
              hzE (by have := congrArg (fun w => flipCoord w i) heq; simpa using this)
            simp [hzE, hzf, h1, h2]
      · intro j
        rw [flipCoord_cubeJoin_right]
        dsimp [φ]; simp only [Fin.addCases_right, cubeLeft_cubeJoin, cubeRight_cubeJoin]
        by_cases hzE : z = E
        · rw [if_pos hzE, if_pos hzE, hmin.1 j y]
        · rw [if_neg hzE, if_neg hzE]
          by_cases hzn : ∃ i : Fin k, z = flipCoord E i
          · rw [if_pos hzn, if_pos hzn, hψ_edge j y]
          · rw [if_neg hzn, if_neg hzn, neg_zero]
    have hφ_cap : CapBounded C φ := by
      intro l x
      refine Fin.addCases ?_ ?_ l
      · intro i
        dsimp [φ]; simp only [Fin.addCases_left]
        split_ifs
        · exact hh_div_k_abs _
        · rw [abs_neg]; exact hh_div_k_abs _
        · simpa using hC
      · intro j
        dsimp [φ]; simp only [Fin.addCases_right]
        split_ifs
        · exact hmin.2.1 j _
        · exact hψ_cap j _
        · simpa using hC
    -- Evaluate expect |conjGate E g - edgeDiv φ| face by face!
    refine (optBB_le_expect_abs hφ_edge hφ_cap).trans (le_of_eq ?_)
    rw [expect_cubeJoin]
    have hface : ∀ z : Cube k,
        expect (fun y : Cube m => |conjGate E g (cubeJoin z y) - edgeDiv φ (cubeJoin z y)|) =
          if z = E then a + b
          else if ∃ i : Fin k, z = flipCoord E i then |m_g - a + b| / (k : ℝ) else 0 := by
      intro z
      by_cases hzE : z = E
      · rw [hzE, if_pos rfl]
        have hpt : ∀ y : Cube m, |conjGate E g (cubeJoin E y) - edgeDiv φ (cubeJoin E y)| =
            |r y - h y| := by
          intro y
          rw [edgeDiv_add]
          have hgate : ∑ i : Fin k, φ (Fin.castAdd m i) (cubeJoin E y) = h y := by
            dsimp [φ]; simp only [Fin.addCases_left, cubeLeft_cubeJoin, cubeRight_cubeJoin, ↓reduceIte]
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hkpos.ne']
          have hdata : ∑ j : Fin m, φ (Fin.natAdd k j) (cubeJoin E y) = edgeDiv φ_g y := by
            dsimp [φ]; simp only [Fin.addCases_right, cubeLeft_cubeJoin, cubeRight_cubeJoin, ↓reduceIte]; rfl
          rw [hgate, hdata]
          unfold conjGate; simp only [cubeLeft_cubeJoin, cubeRight_cubeJoin, ↓reduceIte]
          dsimp [r]; ring_nf
        rw [expect_congr hpt, hexp_rh_abs]
      · rw [if_neg hzE]
        by_cases hzn : ∃ i : Fin k, z = flipCoord E i
        · rw [if_pos hzn]
          obtain ⟨i₀, rfl⟩ := hzn
          have hpt : ∀ y : Cube m,
              |conjGate E g (cubeJoin (flipCoord E i₀) y) - edgeDiv φ (cubeJoin (flipCoord E i₀) y)| =
                |m_g - a + b| / (k : ℝ) := by
            intro y
            rw [edgeDiv_add]
            have hgate : ∑ i : Fin k, φ (Fin.castAdd m i) (cubeJoin (flipCoord E i₀) y) =
                -(h y / (k : ℝ)) := by
              rw [← add_sum_erase _ _ (mem_univ i₀)]
              have h0 : ∑ i ∈ univ.erase i₀, φ (Fin.castAdd m i) (cubeJoin (flipCoord E i₀) y) = 0 :=
                sum_eq_zero fun i hi => by
                  dsimp [φ]; simp only [Fin.addCases_left, cubeLeft_cubeJoin, cubeRight_cubeJoin]
                  rw [if_neg hzE, if_neg (fun heq => (mem_erase.mp hi).1 (hflip_inj i₀ i heq).symm)]
              rw [h0, add_zero]
              dsimp [φ]; simp only [Fin.addCases_left, cubeLeft_cubeJoin, cubeRight_cubeJoin]
              rw [if_neg hzE]; simp only [↓reduceIte]
            have hdata : ∑ j : Fin m, φ (Fin.natAdd k j) (cubeJoin (flipCoord E i₀) y) = edgeDiv ψ y := by
              dsimp [φ]; simp only [Fin.addCases_right, cubeLeft_cubeJoin, cubeRight_cubeJoin]
              have hex : ∃ i : Fin k, flipCoord E i₀ = flipCoord E i := ⟨i₀, rfl⟩
              simp_rw [if_neg hzE, if_pos hex]; rfl
            rw [hgate, hdata, hψ_div y]
            unfold conjGate; simp only [cubeLeft_cubeJoin, cubeRight_cubeJoin, if_neg hzE]
            have hsimp : (0 : ℝ) - (-(h y / (k : ℝ)) + (h y / (k : ℝ) - expect h / (k : ℝ))) =
                expect h / (k : ℝ) := by ring
            rw [hsimp, hexp_h, abs_div, abs_of_pos hkpos]
          rw [expect_congr hpt, GrossLSICut.expect_const]
        · rw [if_neg hzn]
          have hpt : ∀ y : Cube m, |conjGate E g (cubeJoin z y) - edgeDiv φ (cubeJoin z y)| = 0 := by
            intro y
            rw [edgeDiv_add]
            have hgate : ∑ i : Fin k, φ (Fin.castAdd m i) (cubeJoin z y) = 0 :=
              sum_eq_zero fun i _ => by
                dsimp [φ]; simp only [Fin.addCases_left, cubeLeft_cubeJoin]
                rw [if_neg hzE, if_neg (fun heq => hzn ⟨i, heq⟩)]
            have hdata : ∑ j : Fin m, φ (Fin.natAdd k j) (cubeJoin z y) = 0 :=
              sum_eq_zero fun j _ => by
                dsimp [φ]; simp only [Fin.addCases_right, cubeLeft_cubeJoin]
                rw [if_neg hzE, if_neg hzn]
            rw [hgate, hdata]
            unfold conjGate; simp [cubeLeft_cubeJoin, hzE]
          rw [expect_congr hpt, expect_zero]
    simp_rw [hface]
    unfold GrossLSICut.expect
    have hsum_faces : ∑ z : Cube k,
        (if z = E then a + b
          else if ∃ i : Fin k, z = flipCoord E i then |m_g - a + b| / (k : ℝ) else 0) =
        a + b + |m_g - a + b| := by
      rw [← add_sum_erase _ _ (mem_univ E), if_pos rfl]
      congr 1
      let N : Finset (Cube k) := univ.image (fun i : Fin k => flipCoord E i)
      have hNsub : N ⊆ univ.erase E := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨(hE_ne_flip i).symm, mem_univ _⟩
      have hsum_N : ∑ z ∈ univ.erase E,
          (if z = E then a + b
            else if ∃ i : Fin k, z = flipCoord E i then |m_g - a + b| / (k : ℝ) else 0) =
          ∑ z ∈ N, (|m_g - a + b| / (k : ℝ)) := by
        rw [← sum_subset hNsub]
        · refine sum_congr rfl fun z hz => ?_
          obtain ⟨i, _, rfl⟩ := mem_image.mp hz
          rw [if_neg (hE_ne_flip i).symm, if_pos ⟨i, rfl⟩]
        · intro z hz hzN
          rw [if_neg (mem_erase.mp hz).1, if_neg]
          rintro ⟨i, rfl⟩
          exact hzN (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
      rw [hsum_N, sum_const, nsmul_eq_mul]
      have hNcard : N.card = k := by
        dsimp [N]
        rw [card_image_of_injective _ (fun i₁ i₂ h => hflip_inj i₁ i₂ h), card_univ, Fintype.card_fin]
      rw [hNcard, mul_div_cancel₀ _ hkpos.ne']
    rw [hsum_faces, hq_eq]; ring
  · -- Lower bound: every feasible field φ gives 𝔼|R| ≥ (1/2)^k (a + b + |m_g - a + b|)
    obtain ⟨φ, h1, h2, h3⟩ := boxL2_exists_minimizer (conjGate E g) hC
    rw [optBB_eq_boxL2_l1 ⟨h1, h2, h3⟩]
    let R : Cube (k + m) → ℝ := fun x => conjGate E g x - edgeDiv φ x
    let P : ℝ := expect (fun x => max 0 (R x))
    let N : ℝ := expect (fun x => max 0 (-R x))
    have hP_add_N : expect (fun x => |R x|) = P + N := by
      dsimp [P, N]; rw [← expect_add]
      refine expect_congr fun x => ?_
      rcases le_total 0 (R x) with h | h
      · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (by linarith), zero_add]
    have hP_sub_N : P - N = (1 / 2 : ℝ) ^ k * m_g := by
      dsimp [P, N]; rw [← expect_sub]
      have hpt : ∀ x, max 0 (R x) - max 0 (-R x) = R x := fun x => by
        rcases le_total 0 (R x) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [expect_congr hpt]
      dsimp [R]; rw [expect_sub, expect_edgeDiv_zero h1, sub_zero, hmean_U]
    -- Restrict φ to the data coordinates on face E
    let φ_E : EdgeField m := fun j y => φ (Fin.natAdd k j) (cubeJoin E y)
    have hφE_edge : IsEdgeField φ_E := fun j y => by
      dsimp [φ_E]; rw [← flipCoord_cubeJoin_right, h1 (Fin.natAdd k j) (cubeJoin E y)]
    have hφE_cap : CapBounded C φ_E := fun j y => h2 (Fin.natAdd k j) (cubeJoin E y)
    let G : Cube m → ℝ := fun y => ∑ i : Fin k, φ (Fin.castAdd m i) (cubeJoin E y)
    have hG_abs : ∀ y : Cube m, |G y| ≤ t := fun y => by
      calc
        |G y| ≤ ∑ i : Fin k, |φ (Fin.castAdd m i) (cubeJoin E y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, C := sum_le_sum fun i _ => h2 (Fin.castAdd m i) (cubeJoin E y)
        _ = t := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hRE : ∀ y : Cube m, R (cubeJoin E y) = (g y - edgeDiv φ_E y) - G y := fun y => by
      dsimp [R, G, φ_E]; unfold conjGate
      simp only [cubeLeft_cubeJoin, cubeRight_cubeJoin, ↓reduceIte]
      rw [edgeDiv_add]; unfold edgeDiv; ring
    have hP_ge : (1 / 2 : ℝ) ^ k * a ≤ P := by
      have ha_le : a ≤ expect (fun y => max 0 (R (cubeJoin E y))) := by
        have hcvx := boxL2_universal_convex_opt hmin (convexOn_max_zero_sub t) hφE_edge hφE_cap
        refine hcvx.trans (expect_mono fun y => ?_)
        rw [hRE y]
        have hG := (abs_le.mp (hG_abs y)).2
        exact max_le_max_left 0 (by linarith)
      dsimp [P]; rw [expect_cubeJoin]
      have hsingle : (1 / 2 : ℝ) ^ k * expect (fun y => max 0 (R (cubeJoin E y))) ≤
          expect (fun z : Cube k => expect (fun y : Cube m => max 0 (R (cubeJoin z y)))) := by
        unfold GrossLSICut.expect
        rw [hq_eq, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact single_le_sum
          (f := fun z : Cube k => (∑ y : Cube m, max 0 (R (cubeJoin z y))) / (2 : ℝ) ^ m)
          (fun z _ => div_nonneg (sum_nonneg fun _ _ => le_max_left (0 : ℝ) _) (by positivity))
          (mem_univ E)
      have hmul := mul_le_mul_of_nonneg_left ha_le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
      linarith
    have hN_ge : (1 / 2 : ℝ) ^ k * b ≤ N := by
      have hb_le : b ≤ expect (fun y => max 0 (-R (cubeJoin E y))) := by
        have hcvx := boxL2_universal_convex_opt hmin (convexOn_max_zero_neg_sub t) hφE_edge hφE_cap
        refine hcvx.trans (expect_mono fun y => ?_)
        rw [hRE y]
        have hG := (abs_le.mp (hG_abs y)).1
        exact max_le_max_left 0 (by linarith)
      dsimp [N]; rw [expect_cubeJoin]
      have hsingle : (1 / 2 : ℝ) ^ k * expect (fun y => max 0 (-R (cubeJoin E y))) ≤
          expect (fun z : Cube k => expect (fun y : Cube m => max 0 (-R (cubeJoin z y)))) := by
        unfold GrossLSICut.expect
        rw [hq_eq, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact single_le_sum
          (f := fun z : Cube k => (∑ y : Cube m, max 0 (-R (cubeJoin z y))) / (2 : ℝ) ^ m)
          (fun z _ => div_nonneg (sum_nonneg fun _ _ => le_max_left (0 : ℝ) _) (by positivity))
          (mem_univ E)
      have hmul := mul_le_mul_of_nonneg_left hb_le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
      linarith
    rw [hP_add_N]
    rcases le_total 0 (m_g - a + b) with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith
    · rw [abs_of_nonpos hneg]; linarith

/-! ### Part II.2 Uniform Fourier-Ball Equivalence -/

/-- `m`-fold disjoint tensor power `F(x) = ∏_{j=1}^m f(x^{(j)})` on `Cube (m * n)`. -/
def tensorPow {n : ℕ} (m : ℕ) (f : Cube n → ℝ) : Cube (m * n) → ℝ :=
  fun x => ∏ j : Fin m, f (fun i : Fin n => x (finProdFinEquiv (j, i)))

private lemma isBoolean_tensorPow {n : ℕ} (m : ℕ) {f : Cube n → ℝ} (hf : IsBoolean f) :
    IsBoolean (tensorPow m f) := by
  intro x; unfold tensorPow
  have hsq : (∏ j : Fin m, f (fun i : Fin n => x (finProdFinEquiv (j, i)))) ^ 2 = 1 := by
    rw [← prod_pow]
    exact prod_eq_one fun j _ => by rcases hf _ with h | h <;> rw [h] <;> norm_num
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Equivalence `(Fin m → Cube n) ≃ Cube (m * n)` via `finProdFinEquiv`. -/
private def blockCubeEquiv (m n : ℕ) : (Fin m → Cube n) ≃ Cube (m * n) where
  toFun xs l := xs (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  invFun x j i := x (finProdFinEquiv (j, i))
  left_inv xs := by ext j i; dsimp only; rw [Equiv.symm_apply_apply]
  right_inv x := by ext l; dsimp only; rw [Equiv.apply_symm_apply]

/-- Equivalence `(Fin m → Finset (Fin n)) ≃ Finset (Fin (m * n))` via `finProdFinEquiv`. -/
private def blockFinsetEquiv (m n : ℕ) : (Fin m → Finset (Fin n)) ≃ Finset (Fin (m * n)) where
  toFun σ := univ.filter fun l : Fin (m * n) => (finProdFinEquiv.symm l).2 ∈ σ (finProdFinEquiv.symm l).1
  invFun T j := univ.filter fun i : Fin n => finProdFinEquiv (j, i) ∈ T
  left_inv σ := by ext j i; simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  right_inv T := by
    ext l; simp only [mem_filter, mem_univ, true_and]
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

private def blockEmbed (m n : ℕ) (j : Fin m) : Fin n ↪ Fin (m * n) where
  toFun i := finProdFinEquiv (j, i)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

@[simp] private lemma blockEmbed_apply (m n : ℕ) (j : Fin m) (i : Fin n) :
    blockEmbed m n j i = finProdFinEquiv (j, i) := rfl

private lemma blockFinsetEquiv_eq_biUnion {m n : ℕ} (σ : Fin m → Finset (Fin n)) :
    blockFinsetEquiv m n σ = univ.biUnion fun j : Fin m => (σ j).map (blockEmbed m n j) := by
  ext l
  simp only [blockFinsetEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and, mem_biUnion,
    mem_map, blockEmbed_apply]
  constructor
  · intro h
    exact ⟨(finProdFinEquiv.symm l).1, (finProdFinEquiv.symm l).2, h,
      by rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  · rintro ⟨j, i, hi, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hi

private lemma blockFinsetEquiv_disjoint {m n : ℕ} (σ : Fin m → Finset (Fin n)) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) fun j : Fin m => (σ j).map (blockEmbed m n j) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l h1 h2
  obtain ⟨i₁, _, rfl⟩ := mem_map.mp h1
  obtain ⟨i₂, _, heq⟩ := mem_map.mp h2
  exact hne (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm

private lemma card_blockFinsetEquiv {m n : ℕ} (σ : Fin m → Finset (Fin n)) :
    (blockFinsetEquiv m n σ).card = ∑ j : Fin m, (σ j).card := by
  rw [blockFinsetEquiv_eq_biUnion, card_biUnion (blockFinsetEquiv_disjoint σ)]
  refine sum_congr rfl fun j _ => card_map _

private lemma walsh_blockFinsetEquiv {m n : ℕ} (σ : Fin m → Finset (Fin n)) (xs : Fin m → Cube n) :
    walsh (blockFinsetEquiv m n σ) (blockCubeEquiv m n xs) = ∏ j : Fin m, walsh (σ j) (xs j) := by
  unfold walsh
  rw [blockFinsetEquiv_eq_biUnion, prod_biUnion (blockFinsetEquiv_disjoint σ)]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_map]
  refine prod_congr rfl fun i _ => ?_
  simp only [blockEmbed_apply, blockCubeEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private lemma fourierCoeff_tensorPow {m n : ℕ} (f : Cube n → ℝ) (σ : Fin m → Finset (Fin n)) :
    fourierCoeff (tensorPow m f) (blockFinsetEquiv m n σ) =
      ∏ j : Fin m, fourierCoeff f (σ j) := by
  unfold GrossLSICut.fourierCoeff GrossLSICut.expect
  rw [← Fintype.sum_equiv (blockCubeEquiv m n)
    (fun xs => tensorPow m f (blockCubeEquiv m n xs) * walsh (blockFinsetEquiv m n σ) (blockCubeEquiv m n xs))
    (fun x => tensorPow m f x * walsh (blockFinsetEquiv m n σ) x) (fun _ => rfl)]
  have hpt : ∀ xs : Fin m → Cube n,
      tensorPow m f (blockCubeEquiv m n xs) * walsh (blockFinsetEquiv m n σ) (blockCubeEquiv m n xs) =
        ∏ j : Fin m, (f (xs j) * walsh (σ j) (xs j)) := by
    intro xs
    rw [walsh_blockFinsetEquiv]
    unfold tensorPow
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    congr 1; congr 1; ext i
    dsimp only [blockCubeEquiv, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_apply]
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun j x => f x * walsh (σ j) x), prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

private lemma totalInfluence_tensorPow {m n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    totalInfluence (tensorPow m f) = (m : ℝ) * totalInfluence f := by
  rw [totalInfluence_eq_sum_card_mul_sq]
  rw [← Fintype.sum_equiv (blockFinsetEquiv m n)
    (fun σ => ((blockFinsetEquiv m n σ).card : ℝ) * (fourierCoeff (tensorPow m f) (blockFinsetEquiv m n σ)) ^ 2)
    (fun T => (T.card : ℝ) * (fourierCoeff (tensorPow m f) T) ^ 2) (fun _ => rfl)]
  simp_rw [card_blockFinsetEquiv, fourierCoeff_tensorPow, Nat.cast_sum, ← prod_pow, sum_mul]
  rw [sum_comm]
  have heach : ∀ j : Fin m,
      ∑ σ : Fin m → Finset (Fin n), ((σ j).card : ℝ) * ∏ l : Fin m, (fourierCoeff f (σ l)) ^ 2 =
        totalInfluence f := by
    intro j
    have hfactor : ∀ σ : Fin m → Finset (Fin n),
        ((σ j).card : ℝ) * ∏ l : Fin m, (fourierCoeff f (σ l)) ^ 2 =
          ∏ l : Fin m, (if l = j then ((σ l).card : ℝ) * (fourierCoeff f (σ l)) ^ 2
                        else (fourierCoeff f (σ l)) ^ 2) := by
      intro σ
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), if_pos rfl, mul_assoc]
      congr 2
      exact prod_congr rfl fun l hl => by rw [if_neg (mem_erase.mp hl).1]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun l S => if l = j then (S.card : ℝ) * (fourierCoeff f S) ^ 2
          else (fourierCoeff f S) ^ 2)]
    rw [← mul_prod_erase _ _ (mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∏ l ∈ univ.erase j, ∑ S : Finset (Fin n),
        (if l = j then (S.card : ℝ) * (fourierCoeff f S) ^ 2 else (fourierCoeff f S) ^ 2) = 1 := by
      refine prod_eq_one fun l hl => ?_
      simp_rw [if_neg (mem_erase.mp hl).1]
      exact parseval_boolean hf
    rw [hrest, mul_one, totalInfluence_eq_sum_card_mul_sq]
  simp_rw [heach]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Part II.2 (`fourier_ball_opt_iff_full_FEI`)**:
    Full Fourier–Entropy–Influence (`∃ A > 0, ∀ f Boolean, H(f) ≤ A I(f)`) is 100% equivalent
    to the uniform Fourier-ball capacitated routing bound
    `∃ C K > 0, ∀ mean-zero u with ‖û‖_∞ ≤ λ ∈ (0, 1], optBB u C ≤ K 𝔼[u²] / log(e / λ²)`. -/
theorem fourier_ball_opt_iff_full_FEI :
    (∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (f : Cube n → ℝ), IsBoolean f →
      fourierEntropy f ≤ A * totalInfluence f) ↔
    (∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (u : Cube n → ℝ) (lam : ℝ),
        0 < lam → lam ≤ 1 → expect u = 0 →
        (∀ S : Finset (Fin n), |fourierCoeff u S| ≤ lam) →
        optBB u C ≤ K * expect (fun x => (u x) ^ 2) / Real.log (Real.exp 1 / lam ^ 2)) := by
  constructor
  · -- Forward direction: FEI (constant A) => Fourier-ball bound with C = 1 + A / 2, K = 1
    rintro ⟨A, hApos, hFEI⟩
    refine ⟨1 + A / 2, by linarith, 1, zero_lt_one, ?_⟩
    intro n u lam hlam_pos hlam_le1 hmean hub
    set L : ℝ := Real.log (Real.exp 1 / lam ^ 2)
    have hL_eq : L = 1 + 2 * Real.log (1 / lam) := by
      dsimp [L]
      rw [Real.log_div (Real.exp_pos 1).ne' (sq_pos_of_pos hlam_pos).ne', Real.log_exp,
        Real.log_pow, Real.log_div one_ne_zero hlam_pos.ne', Real.log_one]
      push_cast; ring
    have hL_ge1 : 1 ≤ L := by
      rw [hL_eq]
      have : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam_pos).mpr hlam_le1)
      linarith
    have hL_pos : 0 < L := by linarith
    obtain ⟨h, hh_bool, hopt_eq⟩ := (optBB_eq_dual_max u (by linarith : (0 : ℝ) ≤ 1 + A / 2)).2.2
    rw [hopt_eq, one_mul, plancherel u h]
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
    have hu0 : fourierCoeff u ∅ = 0 := by rw [fourierCoeff_empty, hmean]
    rw [hu0, zero_mul, zero_add]
    have hpt : ∀ S ∈ (univ : Finset (Finset (Fin n))).erase ∅,
        fourierCoeff u S * fourierCoeff h S ≤
          (fourierCoeff u S) ^ 2 / L + (fourierCoeff h S) ^ 2 +
            (1 / 2 : ℝ) * eta ((fourierCoeff h S) ^ 2) := by
      intro S _
      set p : ℝ := (fourierCoeff h S) ^ 2
      have hp_nn : 0 ≤ p := sq_nonneg _
      have hp_le1 : p ≤ 1 := by
        have hpv := parseval_boolean hh_bool
        exact (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ S)).trans hpv.le
      have heta_nn : 0 ≤ eta p := by
        rcases eq_or_lt_of_le hp_nn with h0 | hppos
        · rw [← h0, eta_zero]
        · unfold eta
          have hlog : Real.log p ≤ 0 := Real.log_nonpos hp_nn hp_le1
          nlinarith
      have habs_h : |fourierCoeff h S| = Real.sqrt p := by dsimp [p]; exact (Real.sqrt_sq_eq_abs _).symm
      have hprod_le : fourierCoeff u S * fourierCoeff h S ≤ |fourierCoeff u S| * Real.sqrt p := by
        rw [← habs_h, ← abs_mul]; exact le_abs_self _
      rcases eq_or_lt_of_le hp_nn with hp0 | hppos
      · have hh0 : fourierCoeff h S = 0 := sq_eq_zero_iff.mp hp0.symm
        rw [hh0, mul_zero, ← hp0, eta_zero]
        positivity
      · by_cases hge : lam ≤ p
        · have h1 : |fourierCoeff u S| * Real.sqrt p ≤ lam * Real.sqrt p :=
            mul_le_mul_of_nonneg_right (hub S) (Real.sqrt_nonneg p)
          have hsqp : Real.sqrt p ≤ 1 := by rw [Real.sqrt_le_one]; exact hp_le1
          have h2 : lam * Real.sqrt p ≤ p := by nlinarith [Real.mul_self_sqrt hp_nn]
          have h3 : 0 ≤ (fourierCoeff u S) ^ 2 / L := by positivity
          linarith
        · push Not at hge
          -- AM-GM: |u_S| * sqrt(p) ≤ u_S^2 / L + (L / 4) * p
          have hamgm : |fourierCoeff u S| * Real.sqrt p ≤ (fourierCoeff u S) ^ 2 / L + (L / 4) * p := by
            have hsq : 0 ≤ (|fourierCoeff u S| / Real.sqrt L - (Real.sqrt L / 2) * Real.sqrt p) ^ 2 :=
              sq_nonneg _
            have hLsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
            have hpsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_nn
            have hsq_exp : (|fourierCoeff u S| / Real.sqrt L - (Real.sqrt L / 2) * Real.sqrt p) ^ 2 =
                (fourierCoeff u S) ^ 2 / L - |fourierCoeff u S| * Real.sqrt p + (L / 4) * p := by
              have hne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
              have habssq : |fourierCoeff u S| ^ 2 = (fourierCoeff u S) ^ 2 := sq_abs _
              have h1 : (|fourierCoeff u S| / Real.sqrt L) ^ 2 = (fourierCoeff u S) ^ 2 / L := by
                rw [div_pow, habssq, Real.sq_sqrt hL_pos.le]
              have h2 : ((Real.sqrt L / 2) * Real.sqrt p) ^ 2 = (L / 4) * p := by
                rw [mul_pow, div_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hp_nn]; ring
              have h3 : 2 * (|fourierCoeff u S| / Real.sqrt L) * ((Real.sqrt L / 2) * Real.sqrt p) =
                  |fourierCoeff u S| * Real.sqrt p := by
                field_simp [hne]
              linarith [show (|fourierCoeff u S| / Real.sqrt L - (Real.sqrt L / 2) * Real.sqrt p) ^ 2 =
                (|fourierCoeff u S| / Real.sqrt L) ^ 2 -
                2 * (|fourierCoeff u S| / Real.sqrt L) * ((Real.sqrt L / 2) * Real.sqrt p) +
                ((Real.sqrt L / 2) * Real.sqrt p) ^ 2 by ring]
            linarith
          have hL_le : L ≤ 1 + 2 * Real.log (1 / p) := by
            rw [hL_eq]
            have hlog : Real.log (1 / lam) ≤ Real.log (1 / p) :=
              Real.log_le_log (one_div_pos.mpr hlam_pos) (one_div_le_one_div_of_le hppos hge.le)
            linarith
          have hLp_le : (L / 4) * p ≤ p / 4 + (1 / 2 : ℝ) * eta p := by
            have h1 : (L / 4) * p ≤ ((1 + 2 * Real.log (1 / p)) / 4) * p :=
              mul_le_mul_of_nonneg_right (by linarith) hp_nn
            have h2 : ((1 + 2 * Real.log (1 / p)) / 4) * p = p / 4 + (1 / 2 : ℝ) * eta p := by
              unfold eta
              rw [Real.log_div one_ne_zero hppos.ne', Real.log_one]; ring
            linarith
          linarith
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum] at hsum
    have hparseval_u : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff u S) ^ 2 ≤
        expect (fun x => (u x) ^ 2) := by
      rw [← parseval u]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hsum_h_le : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff h S) ^ 2 ≤
        totalInfluence h := by
      rw [totalInfluence_eq_sum_card_mul_sq]
      calc
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff h S) ^ 2
            ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (S.card : ℝ) * (fourierCoeff h S) ^ 2 := by
              refine sum_le_sum fun S hS => ?_
              have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
                exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
              nlinarith [sq_nonneg (fourierCoeff h S)]
        _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff h S) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    have hsum_eta_le : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, eta ((fourierCoeff h S) ^ 2) ≤
        fourierEntropy h := by
      unfold fourierEntropy
      refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun S _ _ => ?_
      have hp_le1 : (fourierCoeff h S) ^ 2 ≤ 1 :=
        (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ S)).trans (parseval_boolean hh_bool).le
      rcases eq_or_lt_of_le (sq_nonneg (fourierCoeff h S)) with h0 | hppos
      · rw [← h0, eta_zero]
      · unfold eta; nlinarith [Real.log_nonpos (sq_nonneg (fourierCoeff h S)) hp_le1]
    have hFEI_h := hFEI n h hh_bool
    have hdiv_le : (∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff u S) ^ 2) / L ≤
        expect (fun x => (u x) ^ 2) / L :=
      div_le_div_of_nonneg_right hparseval_u hL_pos.le
    linarith
  · -- Converse direction: Fourier-ball bound (C, K) => FEI with A = 4 * C * K
    rintro ⟨C, hCpos, K, hKpos, hBB⟩
    refine ⟨4 * C * K, by positivity, ?_⟩
    intro n f hf
    set H : ℝ := fourierEntropy f
    rcases le_or_gt H 0 with hH0 | hHpos
    · exact hH0.trans (mul_nonneg (by positivity) (totalInfluence_nonneg f))
    · -- Prove H - ε ≤ 4 * C * K * I(f) for every 0 < ε < H
      suffices hε : ∀ ε : ℝ, 0 < ε → ε < H → H - ε ≤ 4 * C * K * totalInfluence f by
        by_contra hlt; push Not at hlt
        set ε : ℝ := min (H / 2) ((H - 4 * C * K * totalInfluence f) / 2)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        have hε_lt : ε < H := (min_le_left _ _).trans_lt (by linarith)
        have hε_le : ε ≤ (H - 4 * C * K * totalInfluence f) / 2 := min_le_right _ _
        linarith [hε ε hε_pos hε_lt]
      intro ε hε_pos hε_lt
      set c : ℝ := H - ε
      have hc_pos : 0 < c := by dsimp [c]; linarith
      set a : ℝ := c / (2 * K)
      have ha_pos : 0 < a := by dsimp [a]; positivity
      -- Spectral probability law p(S) = f̂(S)^2 and surprise X(S) = -log p(S)
      let p : Finset (Fin n) → ℝ := fun S => (fourierCoeff f S) ^ 2
      have hp_nn : ∀ S, 0 ≤ p S := fun S => sq_nonneg _
      have hp_sum : ∑ S : Finset (Fin n), p S = 1 := parseval_boolean hf
      have hp0_lt1 : p ∅ < 1 := by
        have hp0_le1 : p ∅ ≤ 1 := (single_le_sum (f := p) (fun _ _ => hp_nn _) (mem_univ ∅)).trans hp_sum.le
        rcases lt_or_eq_of_le hp0_le1 with hlt | heq
        · exact hlt
        · exfalso
          have hsum_er : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, p S = 0 := by
            rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))] at hp_sum; linarith
          have hall0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => hp_nn _)).mp hsum_er
          have hH_zero : H = 0 := by
            dsimp [H]; unfold fourierEntropy
            rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
            have h1 : eta (p ∅) = 0 := by rw [heq, eta_one]
            have h2 : ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, eta (p S) = 0 :=
              sum_eq_zero fun S hS => by rw [hall0 S hS, eta_zero]
            exact by dsimp [p] at h1 h2; linarith
          linarith
      let X : Finset (Fin n) → ℝ := fun S => if p S = 0 then 0 else -Real.log (p S)
      have hEX : ∑ S : Finset (Fin n), p S * X S = H := by
        dsimp [H]; unfold fourierEntropy
        refine sum_congr rfl fun S _ => ?_
        dsimp [X, p]; split_ifs with h0
        · rw [h0, eta_zero, zero_mul]
        · unfold eta; ring
      have hEY0 : ∑ S : Finset (Fin n), p S * (X S - H) = 0 := by
        have h1 : ∀ S, p S * (X S - H) = p S * X S - p S * H := fun _ => by ring
        simp_rw [h1, sum_sub_distrib, ← sum_mul, hEX, hp_sum]; ring
      set v2 : ℝ := ∑ S : Finset (Fin n), p S * (X S - H) ^ 2
      have hv2_nn : 0 ≤ v2 := sum_nonneg fun S _ => mul_nonneg (hp_nn S) (sq_nonneg _)
      -- Show a - C * I(f) ≤ K * a^2 / c + δ for every δ > 0 by picking concrete large m!
      suffices hδ : ∀ δ : ℝ, 0 < δ → a - C * totalInfluence f ≤ K * a ^ 2 / c + δ by
        have hkey : a - C * totalInfluence f ≤ K * a ^ 2 / c := by
          by_contra hlt; push Not at hlt
          linarith [hδ ((a - C * totalInfluence f - K * a ^ 2 / c) / 2) (by linarith)]
        have hsubs : a - K * a ^ 2 / c = c / (4 * K) := by
          dsimp [a]; field_simp [hKpos.ne', hc_pos.ne']; ring
        have hstep : c / (4 * K) ≤ C * totalInfluence f := by linarith
        have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ 4 * K)
        rw [div_mul_cancel₀ _ (by positivity : (4 * K : ℝ) ≠ 0)] at hmul
        dsimp [c] at hmul; linarith
      intro δ hδ_pos
      -- Choose small tolerance η > 0 and concrete large m : ℕ
      set η : ℝ := min (c / 2) (min (1 / 2) (δ / (2 * a + 4 * K * a ^ 2 / c ^ 2 + 1)))
      have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
      have hη_le_c2 : η ≤ c / 2 := min_le_left _ _
      have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hη_le_δ : η * (2 * a + 4 * K * a ^ 2 / c ^ 2 + 1) ≤ δ := by
        have h1 : η ≤ δ / (2 * a + 4 * K * a ^ 2 / c ^ 2 + 1) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hpos : 0 < 2 * a + 4 * K * a ^ 2 / c ^ 2 + 1 := by positivity
        exact (le_div_iff₀ hpos).mp h1
      set B : ℝ := max 1 (max (16 * a / c ^ 2)
        (max (16 * a / η ^ 2) (max (2 / ((1 - p ∅) * η)) (2 * v2 / (ε ^ 2 * η)))))
      obtain ⟨m, hm_gt⟩ := exists_nat_gt B
      have hm1 : (1 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm_ge1 : 1 ≤ m := by exact_mod_cast hm1.le
      have hm_lam : 16 * a / c ^ 2 < (m : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm_gt
      have hm_log : 16 * a / η ^ 2 < (m : ℝ) :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hm_gt
      have hm_p0 : 2 / ((1 - p ∅) * η) < (m : ℝ) :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans_lt hm_gt
      have hm_v2 : 2 * v2 / (ε ^ 2 * η) < (m : ℝ) :=
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans_lt hm_gt
      -- Define product measure P(σ) = ∏_j p(σ j) and Good set on Fin m → Finset (Fin n)
      let P : (Fin m → Finset (Fin n)) → ℝ := fun σ => ∏ j : Fin m, p (σ j)
      have hP_nn : ∀ σ, 0 ≤ P σ := fun σ => prod_nonneg fun j _ => hp_nn (σ j)
      have hP_sum : ∑ σ : Fin m → Finset (Fin n), P σ = 1 := by
        dsimp [P]; rw [← Fintype.prod_sum (fun (_ : Fin m) S => p S)]
        simp [hp_sum]
      -- Variance of sum of independent surprises: ∑_σ P(σ) * (∑_j (X(σ j) - H))^2 = m * v2
      have hvar_sum : ∑ σ : Fin m → Finset (Fin n),
          P σ * (∑ j : Fin m, (X (σ j) - H)) ^ 2 = (m : ℝ) * v2 := by
        have hsq_exp : ∀ σ : Fin m → Finset (Fin n),
            P σ * (∑ j : Fin m, (X (σ j) - H)) ^ 2 =
              ∑ j : Fin m, ∑ l : Fin m, P σ * ((X (σ j) - H) * (X (σ l) - H)) := by
          intro σ; rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => by rw [mul_sum]
        simp_rw [hsq_exp]
        rw [sum_comm]
        have hswap : ∑ j : Fin m, ∑ σ : Fin m → Finset (Fin n),
              ∑ l : Fin m, P σ * ((X (σ j) - H) * (X (σ l) - H)) =
            ∑ j : Fin m, ∑ l : Fin m, ∑ σ : Fin m → Finset (Fin n),
              P σ * ((X (σ j) - H) * (X (σ l) - H)) :=
          sum_congr rfl fun j _ => sum_comm
        rw [hswap]
        have hjl : ∀ j l : Fin m,
            ∑ σ : Fin m → Finset (Fin n), P σ * ((X (σ j) - H) * (X (σ l) - H)) =
              if j = l then v2 else 0 := by
          intro j l
          by_cases h : j = l
          · subst h
            have hfac : ∀ σ : Fin m → Finset (Fin n),
                P σ * ((X (σ j) - H) * (X (σ j) - H)) =
                  ∏ r : Fin m, (if r = j then p (σ r) * (X (σ r) - H) ^ 2 else p (σ r)) := by
              intro σ; dsimp [P]
              rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), if_pos rfl]
              have hrest : ∏ r ∈ univ.erase j, (if r = j then p (σ r) * (X (σ r) - H) ^ 2 else p (σ r)) =
                  ∏ r ∈ univ.erase j, p (σ r) :=
                prod_congr rfl fun r hr => by rw [if_neg (mem_erase.mp hr).1]
              rw [hrest]; ring
            simp_rw [hfac]
            rw [← Fintype.prod_sum (fun r S => if r = j then p S * (X S - H) ^ 2 else p S),
              ← mul_prod_erase _ _ (mem_univ j)]
            have h1 : ∏ r ∈ univ.erase j, ∑ S : Finset (Fin n),
                (if r = j then p S * (X S - H) ^ 2 else p S) = 1 :=
              prod_eq_one fun r hr => by simp_rw [if_neg (mem_erase.mp hr).1]; exact hp_sum
            rw [h1, mul_one]; simp only [↓reduceIte]; rfl
          · rw [if_neg h]
            have hfac : ∀ σ : Fin m → Finset (Fin n),
                P σ * ((X (σ j) - H) * (X (σ l) - H)) =
                  ∏ r : Fin m, (if r = j ∨ r = l then p (σ r) * (X (σ r) - H) else p (σ r)) := by
              intro σ; dsimp [P]
              have hl_mem : l ∈ (univ : Finset (Fin m)).erase j := mem_erase.mpr ⟨Ne.symm h, mem_univ l⟩
              rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ hl_mem,
                ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ hl_mem,
                if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
              have hrest : ∏ r ∈ (univ.erase j).erase l,
                  (if r = j ∨ r = l then p (σ r) * (X (σ r) - H) else p (σ r)) =
                  ∏ r ∈ (univ.erase j).erase l, p (σ r) :=
                prod_congr rfl fun r hr => by
                  rw [if_neg]; rintro (rfl | rfl)
                  · exact (mem_erase.mp (mem_erase.mp hr).2).1 rfl
                  · exact (mem_erase.mp hr).1 rfl
              rw [hrest]; ring
            simp_rw [hfac]
            rw [← Fintype.prod_sum (fun r S => if r = j ∨ r = l then p S * (X S - H) else p S)]
            exact prod_eq_zero (mem_univ j) (by simp only [true_or, ↓reduceIte]; exact hEY0)
        simp_rw [hjl, sum_ite_eq]
        simp only [mem_univ, ↓reduceIte]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      -- Define Good_m = { σ | (∀ j, p(σ j) > 0) ∧ (∑ j, X(σ j) ≥ m * c) ∧ (∃ j, σ j ≠ ∅) }
      let Good : Finset (Fin m → Finset (Fin n)) :=
        univ.filter fun σ => (∀ j : Fin m, 0 < p (σ j)) ∧
          (m : ℝ) * c ≤ ∑ j : Fin m, X (σ j) ∧ ∃ j : Fin m, σ j ≠ ∅
      set M : ℝ := ∑ σ ∈ Good, P σ
      have hM_le1 : M ≤ 1 := by
        rw [← hP_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ Good) (fun σ _ _ => hP_nn σ)
      -- Lower bound M ≥ 1 - η via Chebyshev + Bernoulli!
      have hM_ge : 1 - η ≤ M := by
        have hcomp : 1 - M = ∑ σ ∈ univ \ Good, P σ := by
          have := sum_sdiff (subset_univ Good) (f := P)
          rw [hP_sum] at this; dsimp [M]; linarith
        -- Split bad set into: zero-weight, all-empty, and low-surprise
        let BadLow : Finset (Fin m → Finset (Fin n)) :=
          univ.filter fun σ => ∑ j : Fin m, X (σ j) < (m : ℝ) * c
        have hbad_le : ∑ σ ∈ univ \ Good, P σ ≤ P (fun _ => ∅) + ∑ σ ∈ BadLow, P σ := by
          calc
            ∑ σ ∈ univ \ Good, P σ
                ≤ ∑ σ ∈ insert (fun _ : Fin m => (∅ : Finset (Fin n))) BadLow, P σ := by
                  have hsub : ∀ σ ∈ univ \ Good, P σ ≠ 0 →
                      σ ∈ insert (fun _ : Fin m => (∅ : Finset (Fin n))) BadLow := by
                    intro σ hσ hPne
                    have hpos_all : ∀ j : Fin m, 0 < p (σ j) := by
                      intro j
                      rcases eq_or_lt_of_le (hp_nn (σ j)) with h0 | hgt
                      · exfalso; apply hPne; dsimp [P]
                        exact prod_eq_zero (mem_univ j) h0.symm
                      · exact hgt
                    have hnotG : ¬ ((∀ j, 0 < p (σ j)) ∧ (m : ℝ) * c ≤ ∑ j, X (σ j) ∧ ∃ j, σ j ≠ ∅) := by
                      simpa [Good, mem_sdiff] using hσ
                    by_cases hlow : ∑ j : Fin m, X (σ j) < (m : ℝ) * c
                    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hlow⟩)
                    · push Not at hlow
                      have hall_empty : ∀ j : Fin m, σ j = ∅ := by
                        by_contra hne; push Not at hne
                        obtain ⟨j, hj⟩ := hne
                        exact hnotG ⟨hpos_all, hlow, j, nonempty_iff_ne_empty.mp hj⟩
                      exact mem_insert.mpr (Or.inl (funext hall_empty))
                  have h1 : ∑ σ ∈ univ \ Good, P σ =
                      ∑ σ ∈ (univ \ Good).filter (fun σ => P σ ≠ 0), P σ := by
                    rw [sum_filter]; refine sum_congr rfl fun σ _ => by split_ifs with h <;> [rfl; (push Not at h; exact h)]
                  rw [h1]
                  refine sum_le_sum_of_subset_of_nonneg ?_ (fun σ _ _ => hP_nn σ)
                  intro σ hσ
                  exact hsub σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2
            _ ≤ P (fun _ => ∅) + ∑ σ ∈ BadLow, P σ := by
                  by_cases hm : (fun _ : Fin m => (∅ : Finset (Fin n))) ∈ BadLow
                  · rw [insert_eq_of_mem hm]; linarith [hP_nn (fun _ => ∅)]
                  · rw [sum_insert hm]
        have hp0_pow_le : P (fun _ => ∅) ≤ η / 2 := by
          have hPeq : P (fun _ => ∅) = (p ∅) ^ m := by dsimp [P]; simp
          rw [hPeq]
          rcases eq_or_lt_of_le (hp_nn ∅) with hp00 | hp0pos
          · rw [← hp00, zero_pow (by omega : m ≠ 0)]; linarith
          · have h1mp : 0 < 1 - p ∅ := by linarith
            have hbern : 1 + (m : ℝ) * ((1 - p ∅) / p ∅) ≤ (1 / p ∅) ^ m := by
              have hrew : 1 / p ∅ = 1 + (1 - p ∅) / p ∅ := by field_simp [hp0pos.ne']; ring
              rw [hrew]
              have hge_neg2 : (-2 : ℝ) ≤ (1 - p ∅) / p ∅ := by
                linarith [div_nonneg h1mp.le hp0pos.le]
              exact one_add_mul_le_pow hge_neg2 m
            have hinv : (1 / p ∅) ^ m = 1 / (p ∅) ^ m := by rw [one_div_pow]
            rw [hinv] at hbern
            have h2 : (m : ℝ) * (1 - p ∅) ≤ (m : ℝ) * ((1 - p ∅) / p ∅) := by
              have hdiv_ge : 1 - p ∅ ≤ (1 - p ∅) / p ∅ := by
                rw [le_div_iff₀ hp0pos]
                have := mul_le_mul_of_nonneg_left hp0_lt1.le h1mp.le
                linarith
              exact mul_le_mul_of_nonneg_left hdiv_ge hm_pos.le
            have hlb : 2 / η < 1 / (p ∅) ^ m := by
              have h3 : 2 / η < (m : ℝ) * (1 - p ∅) := by
                have hmul := (div_lt_iff₀ (mul_pos h1mp hη_pos)).mp hm_p0
                rw [div_lt_iff₀ hη_pos]
                have hring : (m : ℝ) * ((1 - p ∅) * η) = (m : ℝ) * (1 - p ∅) * η := by ring
                linarith
              linarith
            have hp0m_pos : 0 < (p ∅) ^ m := pow_pos hp0pos m
            have h4 := (div_lt_div_iff₀ hη_pos hp0m_pos).mp hlb
            linarith
        have hcheb : ∑ σ ∈ BadLow, P σ ≤ η / 2 := by
          have hmul_le : ((m : ℝ) * ε) ^ 2 * ∑ σ ∈ BadLow, P σ ≤ (m : ℝ) * v2 := by
            rw [mul_sum, ← hvar_sum]
            refine (sum_le_sum fun σ hσ => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (subset_univ BadLow)
                (fun σ _ _ => mul_nonneg (hP_nn σ) (sq_nonneg _)))
            have hlt : ∑ j : Fin m, X (σ j) < (m : ℝ) * c := (mem_filter.mp hσ).2
            have hsum_sub : ∑ j : Fin m, (X (σ j) - H) = (∑ j : Fin m, X (σ j)) - (m : ℝ) * H := by
              rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hgap : (m : ℝ) * ε ≤ -(∑ j : Fin m, (X (σ j) - H)) := by
              rw [hsum_sub]; dsimp [c] at hlt; linarith
            have hsq : ((m : ℝ) * ε) ^ 2 ≤ (∑ j : Fin m, (X (σ j) - H)) ^ 2 := by
              have h1 := mul_le_mul hgap hgap (mul_pos hm_pos hε_pos).le (by linarith [mul_pos hm_pos hε_pos])
              have hr1 : (-(∑ j : Fin m, (X (σ j) - H))) * (-(∑ j : Fin m, (X (σ j) - H))) =
                  (∑ j : Fin m, (X (σ j) - H)) ^ 2 := by ring
              have hr2 : ((m : ℝ) * ε) * ((m : ℝ) * ε) = ((m : ℝ) * ε) ^ 2 := by ring
              linarith
            have := mul_le_mul_of_nonneg_left hsq (hP_nn σ)
            linarith
          have hdiv : ∑ σ ∈ BadLow, P σ ≤ v2 / ((m : ℝ) * ε ^ 2) := by
            rw [le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos hε_pos))]
            have hrew : ((m : ℝ) * ε) ^ 2 * ∑ σ ∈ BadLow, P σ =
                (m : ℝ) * ((∑ σ ∈ BadLow, P σ) * ((m : ℝ) * ε ^ 2)) := by ring
            rw [hrew] at hmul_le
            exact le_of_mul_le_mul_left hmul_le hm_pos
          have hlt2 : v2 / ((m : ℝ) * ε ^ 2) ≤ η / 2 := by
            rw [div_le_iff₀ (mul_pos hm_pos (sq_pos_of_pos hε_pos))]
            have hmul := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hε_pos) hη_pos)).mp hm_v2
            have hring : (m : ℝ) * (ε ^ 2 * η) = 2 * ((η / 2) * ((m : ℝ) * ε ^ 2)) := by ring
            linarith
          linarith
        linarith
      -- Construct test function u_m = (a * m) * g_m on Cube (m * n)
      let F : Cube (m * n) → ℝ := tensorPow m f
      have hF_bool : IsBoolean F := isBoolean_tensorPow m hf
      let Gsets : Finset (Finset (Fin (m * n))) := Good.image (blockFinsetEquiv m n)
      let g_m : Cube (m * n) → ℝ := fun x => ∑ T ∈ Gsets, fourierCoeff F T * walsh T x
      let u_m : Cube (m * n) → ℝ := fun x => (a * (m : ℝ)) * g_m x
      have hg_coeff : ∀ T : Finset (Fin (m * n)),
          fourierCoeff g_m T = if T ∈ Gsets then fourierCoeff F T else 0 := by
        intro T
        unfold GrossLSICut.fourierCoeff
        dsimp [g_m]
        simp_rw [sum_mul, expect_sum]
        have hterm : ∀ S ∈ Gsets, expect (fun x => fourierCoeff F S * walsh S x * walsh T x) =
            if S = T then fourierCoeff F S else 0 := by
          intro S _
          have heq : expect (fun x => fourierCoeff F S * walsh S x * walsh T x) =
              fourierCoeff F S * expect (fun x => walsh S x * walsh T x) := by
            rw [← expect_const_mul]; refine expect_congr fun x => by ring
          rw [heq, walsh_orthonormal]; split_ifs <;> ring
        rw [sum_congr rfl hterm, sum_ite_eq']; rfl
      have hu_coeff : ∀ T : Finset (Fin (m * n)),
          fourierCoeff u_m T = if T ∈ Gsets then (a * (m : ℝ)) * fourierCoeff F T else 0 := by
        intro T
        dsimp [u_m]; rw [fourierCoeff_const_mul, hg_coeff T]; split_ifs <;> ring
      have hempty_not_G : (∅ : Finset (Fin (m * n))) ∉ Gsets := by
        intro hmem
        obtain ⟨σ, hσG, hσeq⟩ := mem_image.mp hmem
        obtain ⟨j, hjne⟩ := (mem_filter.mp hσG).2.2.2
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hjne
        have hmem_l : finProdFinEquiv (j, i) ∈ blockFinsetEquiv m n σ := by
          simp only [blockFinsetEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and,
            Equiv.symm_apply_apply]
          exact hi
        rw [hσeq] at hmem_l
        exact notMem_empty _ hmem_l
      have hu_mean : expect u_m = 0 := by
        rw [← fourierCoeff_empty, hu_coeff, if_neg hempty_not_G]
      -- Compute 𝔼[u_m^2] = (a * m)^2 * M and 𝔼[u_m * F] = (a * m) * M
      have hM_Gsets : ∑ T ∈ Gsets, (fourierCoeff F T) ^ 2 = M := by
        dsimp [Gsets, M]
        rw [sum_image (fun σ₁ _ σ₂ _ h => (blockFinsetEquiv m n).injective h)]
        refine sum_congr rfl fun σ _ => ?_
        dsimp [F, P, p]; rw [fourierCoeff_tensorPow, ← prod_pow]
      have hu_L2 : expect (fun x => (u_m x) ^ 2) = (a * (m : ℝ)) ^ 2 * M := by
        rw [← parseval u_m]
        simp_rw [hu_coeff]
        have h3 : ∑ T : Finset (Fin (m * n)),
            (if T ∈ Gsets then (a * (m : ℝ)) * fourierCoeff F T else 0) ^ 2 =
            ∑ T : Finset (Fin (m * n)),
              if T ∈ Gsets then (a * (m : ℝ)) ^ 2 * (fourierCoeff F T) ^ 2 else 0 :=
          sum_congr rfl fun T _ => by split_ifs <;> simp [mul_pow]
        rw [h3, ← sum_filter]
        have hfeq : univ.filter (fun T : Finset (Fin (m * n)) => T ∈ Gsets) = Gsets := by ext T; simp
        rw [hfeq, ← mul_sum, hM_Gsets]
      have hu_pair : expect (fun x => u_m x * F x) = (a * (m : ℝ)) * M := by
        rw [plancherel u_m F]
        simp_rw [hu_coeff]
        have h1 : ∑ T : Finset (Fin (m * n)),
            (if T ∈ Gsets then (a * (m : ℝ)) * fourierCoeff F T else 0) * fourierCoeff F T =
            ∑ T : Finset (Fin (m * n)),
              if T ∈ Gsets then (a * (m : ℝ)) * (fourierCoeff F T) ^ 2 else 0 :=
          sum_congr rfl fun T _ => by split_ifs <;> ring
        rw [h1, ← sum_filter]
        have hfeq : univ.filter (fun T : Finset (Fin (m * n)) => T ∈ Gsets) = Gsets := by ext T; simp
        rw [hfeq, ← mul_sum, hM_Gsets]
      -- Bound |û_m(T)| ≤ lam_m := (a * m) * exp(-m * c / 2) ≤ 1
      set lam_m : ℝ := (a * (m : ℝ)) * Real.exp (-((m : ℝ) * c / 2))
      have hlam_pos : 0 < lam_m := by dsimp [lam_m]; positivity
      have hlam_le1 : lam_m ≤ 1 := by
        -- Use exp(y) ≥ y^2 / 4 for y ≥ 0 (from exp(y/2) ≥ y/2 + 1 ≥ y/2)
        have hexp_ge : ((m : ℝ) * c / 2) ^ 2 / 4 ≤ Real.exp ((m : ℝ) * c / 2) := by
          have hnn : 0 ≤ (m : ℝ) * c / 4 := by positivity
          have h1 : (m : ℝ) * c / 4 ≤ Real.exp ((m : ℝ) * c / 4) := by
            linarith [Real.add_one_le_exp ((m : ℝ) * c / 4)]
          have h2 : Real.exp ((m : ℝ) * c / 2) =
              Real.exp ((m : ℝ) * c / 4) * Real.exp ((m : ℝ) * c / 4) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 := mul_le_mul h1 h1 hnn (Real.exp_pos _).le
          have hring : ((m : ℝ) * c / 2) ^ 2 / 4 = ((m : ℝ) * c / 4) * ((m : ℝ) * c / 4) := by ring
          linarith
        have hquad : a * (m : ℝ) ≤ ((m : ℝ) * c / 2) ^ 2 / 4 := by
          have h1 := (div_lt_iff₀ (sq_pos_of_pos hc_pos)).mp hm_lam
          have h2 := mul_le_mul_of_nonneg_left h1.le hm_pos.le
          have hring : (m : ℝ) * ((m : ℝ) * c ^ 2) = 16 * (((m : ℝ) * c / 2) ^ 2 / 4) := by ring
          have hring2 : (m : ℝ) * (16 * a) = 16 * (a * (m : ℝ)) := by ring
          linarith
        dsimp [lam_m]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have hu_ball : ∀ T : Finset (Fin (m * n)), |fourierCoeff u_m T| ≤ lam_m := by
        intro T
        rw [hu_coeff T]
        split_ifs with hT
        · obtain ⟨σ, hσG, rfl⟩ := mem_image.mp hT
          have hpos_all := (mem_filter.mp hσG).2.1
          have hsum_ge := (mem_filter.mp hσG).2.2.1
          have hP_eq : (fourierCoeff F (blockFinsetEquiv m n σ)) ^ 2 =
              Real.exp (-(∑ j : Fin m, X (σ j))) := by
            dsimp [F]; rw [fourierCoeff_tensorPow, ← prod_pow]
            have hpt : ∀ j : Fin m, (fourierCoeff f (σ j)) ^ 2 = Real.exp (-(X (σ j))) := by
              intro j
              have hjpos : 0 < p (σ j) := hpos_all j
              dsimp [X]; rw [if_neg hjpos.ne', neg_neg, Real.exp_log hjpos]
            simp_rw [hpt, ← Real.exp_sum, sum_neg_distrib]
          have hsq_le : (fourierCoeff F (blockFinsetEquiv m n σ)) ^ 2 ≤ Real.exp (-((m : ℝ) * c)) := by
            rw [hP_eq]; exact Real.exp_le_exp.mpr (by linarith)
          have habs_le : |fourierCoeff F (blockFinsetEquiv m n σ)| ≤ Real.exp (-((m : ℝ) * c / 2)) := by
            have h1 : (Real.exp (-((m : ℝ) * c / 2))) ^ 2 = Real.exp (-((m : ℝ) * c)) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [← h1] at hsq_le
            have h2 := Real.sqrt_le_sqrt hsq_le
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.exp_pos _).le] at h2
          rw [abs_mul, abs_of_pos (mul_pos ha_pos hm_pos)]
          exact mul_le_mul_of_nonneg_left habs_le (mul_pos ha_pos hm_pos).le
        · rw [abs_zero]; exact hlam_pos.le
      -- Combine weak duality on F with Fourier-ball upper bound on (u_m, lam_m)!
      have hlow : a * (m : ℝ) * M - C * ((m : ℝ) * totalInfluence f) ≤ optBB u_m C := by
        have hd := dual_le_optBB u_m hCpos.le F (fun x => by rcases hF_bool x with h | h <;> rw [h] <;> norm_num)
        rw [totalVar_eq_totalInfluence_of_isBoolean hF_bool, totalInfluence_tensorPow hf, hu_pair] at hd
        exact hd
      have hupp := hBB (m * n) u_m lam_m hlam_pos hlam_le1 hu_mean hu_ball
      rw [hu_L2] at hupp
      -- Lower bound log(e / lam_m^2) = 1 + m * c - 2 * log(a * m) ≥ m * (c - η)
      have hlog_ge : (m : ℝ) * (c - η) ≤ Real.log (Real.exp 1 / lam_m ^ 2) := by
        have hlam_sq : lam_m ^ 2 = (a * (m : ℝ)) ^ 2 * Real.exp (-((m : ℝ) * c)) := by
          dsimp [lam_m]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2; ring
        have hlog_eq : Real.log (Real.exp 1 / lam_m ^ 2) =
            1 + (m : ℝ) * c - 2 * Real.log (a * (m : ℝ)) := by
          rw [hlam_sq, Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
            Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
          push_cast; ring
        rw [hlog_eq]
        -- 2 * log(a * m) = 4 * log(√(a * m)) ≤ 4 * √(a * m) ≤ m * η
        have h2log : 2 * Real.log (a * (m : ℝ)) ≤ (m : ℝ) * η := by
          have hsq : Real.log (a * (m : ℝ)) = 2 * Real.log (Real.sqrt (a * (m : ℝ))) := by
            rw [Real.log_sqrt (mul_pos ha_pos hm_pos).le]; ring
          have hle1 : Real.log (Real.sqrt (a * (m : ℝ))) ≤ Real.sqrt (a * (m : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (mul_pos ha_pos hm_pos))
          have h4 : 4 * Real.sqrt (a * (m : ℝ)) ≤ (m : ℝ) * η := by
            have hsq_le : (4 * Real.sqrt (a * (m : ℝ))) ^ 2 ≤ ((m : ℝ) * η) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_pos ha_pos hm_pos).le]
              have h1 := (div_lt_iff₀ (sq_pos_of_pos hη_pos)).mp hm_log
              have h2 := mul_le_mul_of_nonneg_left h1.le hm_pos.le
              have hr1 : (m : ℝ) * (16 * a) = (4 : ℝ) ^ 2 * (a * (m : ℝ)) := by ring
              have hr2 : (m : ℝ) * ((m : ℝ) * η ^ 2) = ((m : ℝ) * η) ^ 2 := by ring
              linarith
            have hrt := Real.sqrt_le_sqrt hsq_le
            rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg hm_pos.le hη_pos.le)] at hrt
          linarith
        linarith
      have hcmη_pos : 0 < c - η := by linarith
      have hlog_pos : 0 < Real.log (Real.exp 1 / lam_m ^ 2) := lt_of_lt_of_le (mul_pos hm_pos hcmη_pos) hlog_ge
      have hM_nn : 0 ≤ M := sum_nonneg fun σ _ => hP_nn σ
      have hdiv_le : K * ((a * (m : ℝ)) ^ 2 * M) / Real.log (Real.exp 1 / lam_m ^ 2) ≤
          (m : ℝ) * (K * a ^ 2 / (c - η)) := by
        have h1 : K * ((a * (m : ℝ)) ^ 2 * M) ≤ K * ((a * (m : ℝ)) ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le1 (sq_nonneg _)) hKpos.le
        have h2 : K * ((a * (m : ℝ)) ^ 2 * 1) / Real.log (Real.exp 1 / lam_m ^ 2) ≤
            K * ((a * (m : ℝ)) ^ 2 * 1) / ((m : ℝ) * (c - η)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hm_pos hcmη_pos) hlog_ge
        have h3 : K * ((a * (m : ℝ)) ^ 2 * 1) / ((m : ℝ) * (c - η)) =
            (m : ℝ) * (K * a ^ 2 / (c - η)) := by
          field_simp [hm_pos.ne', hcmη_pos.ne']
        have h4 : K * ((a * (m : ℝ)) ^ 2 * M) / Real.log (Real.exp 1 / lam_m ^ 2) ≤
            K * ((a * (m : ℝ)) ^ 2 * 1) / Real.log (Real.exp 1 / lam_m ^ 2) :=
          div_le_div_of_nonneg_right h1 hlog_pos.le
        linarith
      have hcomb : (m : ℝ) * (a * M - C * totalInfluence f) ≤ (m : ℝ) * (K * a ^ 2 / (c - η)) := by
        linarith
      have hdivm : a * M - C * totalInfluence f ≤ K * a ^ 2 / (c - η) :=
        le_of_mul_le_mul_left hcomb hm_pos
      -- Bound K * a^2 / (c - η) - K * a^2 / c = K * a^2 * η / (c * (c - η)) ≤ 2 * K * a^2 * η / c^2
      have hfrac_gap : K * a ^ 2 / (c - η) - K * a ^ 2 / c ≤ 2 * K * a ^ 2 * η / c ^ 2 := by
        have hdiff : K * a ^ 2 / (c - η) - K * a ^ 2 / c = K * a ^ 2 * η / (c * (c - η)) := by
          field_simp [hc_pos.ne', hcmη_pos.ne']; ring
        rw [hdiff]
        have hden : c ^ 2 / 2 ≤ c * (c - η) := by
          have h1 : c / 2 ≤ c - η := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
          have hring : c * (c / 2) = c ^ 2 / 2 := by ring
          linarith
        have h1 : K * a ^ 2 * η / (c * (c - η)) ≤ K * a ^ 2 * η / (c ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have h2 : K * a ^ 2 * η / (c ^ 2 / 2) = 2 * K * a ^ 2 * η / c ^ 2 := by
          field_simp [hc_pos.ne']
        linarith
      have ha_gap : a - a * M ≤ a * η := by
        have h1 : 1 - M ≤ η := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
        have hring : a * (1 - M) = a - a * M := by ring
        linarith
      have hfinal_gap : a * η + 2 * K * a ^ 2 * η / c ^ 2 ≤ δ := by
        have hrew : a * η + 2 * K * a ^ 2 * η / c ^ 2 = η * (a + 2 * K * a ^ 2 / c ^ 2) := by ring
        have hle2 : a + 2 * K * a ^ 2 / c ^ 2 ≤ 2 * a + 4 * K * a ^ 2 / c ^ 2 + 1 := by
          have hnn : 0 ≤ 2 * K * a ^ 2 / c ^ 2 := by positivity
          have hr : 4 * K * a ^ 2 / c ^ 2 = 2 * (2 * K * a ^ 2 / c ^ 2) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hle2 hη_pos.le
        linarith
      linarith

/-! ## Part III. Exponential-Tail (`ExpL¹`) Dual Embedding, Sharp Spectral-`ℓ¹` FEI, & Plackett–Luce Hodge -/

/-! ### Part III.1 Exponential-Tail (`ExpL¹`) Dual Embedding -/

private lemma expect_abs_indicator_le_of_psi1 {n : ℕ} {u : Cube n → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hpsi1 : expect (fun x => Real.exp (|u x| / σ)) ≤ 2)
    (S : Finset (Cube n)) (hq_le : (S.card : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2) :
    expect (fun x => if x ∈ S then |u x| else 0) ≤
      2 * σ * eta ((S.card : ℝ) / (2 : ℝ) ^ n) := by
  set q : ℝ := (S.card : ℝ) / (2 : ℝ) ^ n
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  rcases eq_or_lt_of_le hq_nn with hq0 | hqpos
  · have hScard0 : S.card = 0 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : (S.card : ℝ) = 0 := by
        have := (div_eq_zero_iff.mp hq0.symm).resolve_right h2pos.ne'
        exact this
      exact_mod_cast h1
    have hSe : S = ∅ := card_eq_zero.mp hScard0
    rw [hSe, ← hq0, eta_zero, mul_zero]
    have h0 : expect (fun x : Cube n => if x ∈ (∅ : Finset (Cube n)) then |u x| else 0) = 0 := by
      simp [expect_zero]
    rw [h0]
  · -- Pointwise: |u x|/σ - log(2/q) + 1 ≤ (q/2) * exp(|u x|/σ) via add_one_le_exp
    have hpt : ∀ x : Cube n,
        (if x ∈ S then |u x| / σ - Real.log (2 / q) + 1 else 0) ≤
          (q / 2) * Real.exp (|u x| / σ) := by
      intro x
      split_ifs
      · have h1 := Real.add_one_le_exp (|u x| / σ - Real.log (2 / q))
        have h2 : Real.exp (|u x| / σ - Real.log (2 / q)) = (q / 2) * Real.exp (|u x| / σ) := by
          rw [Real.exp_sub, Real.exp_log (div_pos two_pos hqpos)]
          field_simp [hqpos.ne']
        linarith
      · positivity
    have hexp_le := expect_mono hpt
    rw [expect_const_mul] at hexp_le
    have hlhs : expect (fun x : Cube n => if x ∈ S then |u x| / σ - Real.log (2 / q) + 1 else 0) =
        expect (fun x : Cube n => if x ∈ S then |u x| else 0) / σ - q * Real.log (2 / q) + q := by
      unfold GrossLSICut.expect
      have hsum : ∑ x : Cube n, (if x ∈ S then |u x| / σ - Real.log (2 / q) + 1 else 0) =
          (∑ x : Cube n, if x ∈ S then |u x| else 0) / σ -
            (S.card : ℝ) * Real.log (2 / q) + (S.card : ℝ) := by
        rw [← sum_filter, ← sum_filter]
        have hfeq : univ.filter (fun x : Cube n => x ∈ S) = S := by ext x; simp
        rw [hfeq, sum_add_distrib, sum_sub_distrib, sum_div, sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul, mul_one]
      rw [hsum]; dsimp [q]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2ne, hσ.ne']
    rw [hlhs] at hexp_le
    have hrhs_le : (q / 2) * expect (fun x => Real.exp (|u x| / σ)) ≤ q := by
      have := mul_le_mul_of_nonneg_left hpsi1 (by linarith : 0 ≤ q / 2)
      linarith
    have hdiv_le : expect (fun x => if x ∈ S then |u x| else 0) / σ ≤ q * Real.log (2 / q) := by
      linarith
    have hmul_le : expect (fun x => if x ∈ S then |u x| else 0) ≤ σ * (q * Real.log (2 / q)) := by
      have := mul_le_mul_of_nonneg_left hdiv_le hσ.le
      rwa [mul_div_cancel₀ _ hσ.ne'] at this
    -- Since q ≤ 1/2, 2 ≤ 1/q, so log(2/q) ≤ 2 log(1/q)
    have hlog2q : Real.log (2 / q) ≤ 2 * Real.log (1 / q) := by
      have h2le : (2 : ℝ) ≤ 1 / q := (le_div_iff₀ hqpos).mpr (by linarith)
      have hlog2 : Real.log 2 ≤ Real.log (1 / q) := Real.log_le_log two_pos h2le
      have hsplit : Real.log (2 / q) = Real.log 2 + Real.log (1 / q) := by
        rw [Real.log_div two_ne_zero hqpos.ne', Real.log_div one_ne_zero hqpos.ne', Real.log_one]; ring
      linarith
    have heta_eq : q * Real.log (1 / q) = eta q := by
      unfold eta; rw [Real.log_div one_ne_zero hqpos.ne', Real.log_one]; ring
    have hfinal : σ * (q * Real.log (2 / q)) ≤ 2 * σ * eta q := by
      have h1 := mul_le_mul_of_nonneg_left hlog2q hqpos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hσ.le
      rw [← heta_eq]; linarith
    linarith

/-- **Part III.1 (`orlicz_psi1_optBB_zero`)**:
    If `u : Cube n → ℝ` has mean zero and `𝔼[exp(|u| / σ)] ≤ 2` (`σ > 0`), then
    `optBB u ((2 * log 2) * σ) = 0` (exact capacity `(2 log 2) σ` routing with zero residual!). -/
theorem orlicz_psi1_optBB_zero {n : ℕ} {u : Cube n → ℝ} {σ : ℝ}
    (hmean : expect u = 0) (hσ : 0 < σ)
    (hpsi1 : expect (fun x => Real.exp (|u x| / σ)) ≤ 2) :
    optBB u ((2 * Real.log 2) * σ) = 0 := by
  have hC_nn : 0 ≤ (2 * Real.log 2) * σ := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  apply le_antisymm _ (optBB_nonneg u hC_nn)
  obtain ⟨h, hh_bool, hopt_eq⟩ := (optBB_eq_dual_max u hC_nn).2.2
  rw [hopt_eq]
  -- Partition Cube n into A = {h = 1} and B = {h = -1}
  let A : Finset (Cube n) := univ.filter fun x => h x = 1
  let B : Finset (Cube n) := univ.filter fun x => h x = -1
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun x _ h1 h2 => by linarith
  have hunion : A ∪ B = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, A, B]
    exact hh_bool x
  have hcard_sum : (A.card : ℝ) / (2 : ℝ) ^ n + (B.card : ℝ) / (2 : ℝ) ^ n = 1 := by
    have h1 : A.card + B.card = 2 ^ n := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, card_cube]
    have h2 : (A.card : ℝ) + (B.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast h1
    rw [← add_div, h2, div_self (by positivity : (2 : ℝ) ^ n ≠ 0)]
  have hexp_h : expect h = (A.card : ℝ) / (2 : ℝ) ^ n - (B.card : ℝ) / (2 : ℝ) ^ n := by
    unfold GrossLSICut.expect
    rw [← sub_div]; congr 1
    rw [← hunion, sum_union hdisj]
    have hA : ∑ x ∈ A, h x = (A.card : ℝ) := by
      have : ∀ x ∈ A, h x = 1 := fun x hx => (mem_filter.mp hx).2
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ x ∈ B, h x = -(B.card : ℝ) := by
      have : ∀ x ∈ B, h x = -1 := fun x hx => (mem_filter.mp hx).2
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; ring
  have hpB_eq : (B.card : ℝ) / (2 : ℝ) ^ n = (1 - expect h) / 2 := by linarith
  have hpA_eq : (A.card : ℝ) / (2 : ℝ) ^ n = (1 + expect h) / 2 := by linarith
  have hinf_neg : totalInfluence (fun x => -h x) = totalInfluence h := by
    rw [totalInfluence_eq_sum_card_mul_sq, totalInfluence_eq_sum_card_mul_sq]
    refine sum_congr rfl fun S _ => by rw [fourierCoeff_neg, neg_sq]
  rcases le_total ((A.card : ℝ) / (2 : ℝ) ^ n) (1 / 2) with hpA_le | hpA_ge
  · -- Case pA ≤ 1/2: use indicator of A and edge isoperimetry on -h
    have hpair : expect (fun x => u x * h x) ≤ 2 * expect (fun x => if x ∈ A then |u x| else 0) := by
      have hpt : ∀ x : Cube n, u x * h x = 2 * (if x ∈ A then u x else 0) - u x := by
        intro x; rcases hh_bool x with hx | hx
        · have hm : x ∈ A := mem_filter.mpr ⟨mem_univ x, hx⟩
          rw [if_pos hm, hx]; ring
        · have hnm : x ∉ A := fun hm => by linarith [(mem_filter.mp hm).2]
          rw [if_neg hnm, hx]; ring
      rw [expect_congr hpt, expect_sub, hmean, sub_zero, expect_const_mul]
      refine mul_le_mul_of_nonneg_left (expect_mono fun x => ?_) zero_le_two
      split_ifs
      · exact le_abs_self _
      · exact le_rfl
    have horl := expect_abs_indicator_le_of_psi1 hσ hpsi1 A hpA_le
    have hneg_bool : IsBoolean (fun x => -h x) := fun x => by rcases hh_bool x with hx | hx <;> simp [hx]
    have hiso := hypercube_edge_isoperimetry hneg_bool
    rw [expect_neg, hinf_neg, sub_neg_eq_add, ← hpA_eq] at hiso
    have hmul := mul_le_mul_of_nonneg_left hiso (by linarith : (0 : ℝ) ≤ 2 * σ)
    linarith
  · -- Case pB ≤ 1/2: use indicator of B and edge isoperimetry on h
    have hpB_le : (B.card : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 := by linarith
    have hpair : expect (fun x => u x * h x) ≤ 2 * expect (fun x => if x ∈ B then |u x| else 0) := by
      have hpt : ∀ x : Cube n, u x * h x = u x - 2 * (if x ∈ B then u x else 0) := by
        intro x; rcases hh_bool x with hx | hx
        · have hnm : x ∉ B := fun hm => by linarith [(mem_filter.mp hm).2]
          rw [if_neg hnm, hx]; ring
        · have hm : x ∈ B := mem_filter.mpr ⟨mem_univ x, hx⟩
          rw [if_pos hm, hx]; ring
      rw [expect_congr hpt, expect_sub, hmean, zero_sub, expect_const_mul]
      have hneg_le : -(2 * expect (fun x => if x ∈ B then u x else 0)) =
          2 * expect (fun x => if x ∈ B then -u x else 0) := by
        rw [← neg_mul, ← expect_const_mul, ← expect_const_mul]
        refine expect_congr fun x => by split_ifs <;> ring
      rw [hneg_le]
      refine mul_le_mul_of_nonneg_left (expect_mono fun x => ?_) zero_le_two
      split_ifs
      · exact neg_le_abs _
      · exact le_rfl
    have horl := expect_abs_indicator_le_of_psi1 hσ hpsi1 B hpB_le
    have hiso := hypercube_edge_isoperimetry hh_bool
    rw [← hpB_eq] at hiso
    have hmul := mul_le_mul_of_nonneg_left hiso (by linarith : (0 : ℝ) ≤ 2 * σ)
    linarith

/-! ### Part III.2 Sharp Spectral-`ℓ¹` FEI  -/

/-- Nonempty Fourier entropy `H'(f) = ∑_{S ≠ ∅} η(f̂(S)²)`. -/
noncomputable def fourierEntropyNonempty {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, eta ((fourierCoeff f S) ^ 2)

private lemma sum_eta_sq_le_two_mul_log_div {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hV : 0 < ∑ x ∈ s, (a x) ^ 2) :
    ∑ x ∈ s, eta ((a x) ^ 2) ≤
      2 * (∑ x ∈ s, (a x) ^ 2) * Real.log ((∑ x ∈ s, a x) / (∑ x ∈ s, (a x) ^ 2)) := by
  set V := ∑ x ∈ s, (a x) ^ 2
  set L := ∑ x ∈ s, a x
  have hLpos : 0 < L := by
    by_contra hle; push Not at hle
    have hL0 : L = 0 := le_antisymm hle (sum_nonneg ha)
    have hall := (sum_eq_zero_iff_of_nonneg ha).mp hL0
    have hV0 : V = 0 := sum_eq_zero fun x hx => by rw [hall x hx]; norm_num
    linarith
  have hpt : ∀ x ∈ s, eta ((a x) ^ 2) - 2 * (a x) ^ 2 * Real.log (L / V) ≤
      2 * (a x) ^ 2 * (V / (L * a x) - 1) := by
    intro x hx
    rcases eq_or_lt_of_le (ha x hx) with h0 | hpos
    · rw [← h0]; simp [eta_zero]
    · unfold eta
      rw [Real.log_pow, Real.log_div hLpos.ne' hV.ne']; push_cast
      have hlog : -(a x) ^ 2 * (2 * Real.log (a x)) - 2 * (a x) ^ 2 * (Real.log L - Real.log V) =
          2 * (a x) ^ 2 * Real.log (V / (L * a x)) := by
        rw [Real.log_div hV.ne' (mul_pos hLpos hpos).ne', Real.log_mul hLpos.ne' hpos.ne']; ring
      rw [hlog]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hV (mul_pos hLpos hpos))) (by positivity)
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← sum_mul] at hsum
  have hrhs : ∑ x ∈ s, 2 * (a x) ^ 2 * (V / (L * a x) - 1) = 0 := by
    have hterm : ∀ x ∈ s, 2 * (a x) ^ 2 * (V / (L * a x) - 1) = (2 * V / L) * a x - 2 * (a x) ^ 2 := by
      intro x hx
      rcases eq_or_lt_of_le (ha x hx) with h0 | hpos
      · rw [← h0]; ring
      · field_simp [hLpos.ne', hpos.ne']
    rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum]
    change (2 * V / L) * L - 2 * V = 0
    rw [div_mul_cancel₀ _ hLpos.ne', sub_self]
  have hsum_V : ∑ x ∈ s, 2 * (a x) ^ 2 = 2 * V := by rw [← mul_sum]
  rw [hrhs, hsum_V] at hsum
  linarith

private lemma eta_variance_le_two_log2_inf {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    eta (1 - (fourierCoeff f ∅) ^ 2) ≤ 2 * Real.log 2 * totalInfluence f := by
  set v : ℝ := 1 - (fourierCoeff f ∅) ^ 2
  have hv_nn : 0 ≤ v := by
    have hp := parseval_boolean hf
    have hle := single_le_sum (f := fun S : Finset (Fin n) => (fourierCoeff f S) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ ∅)
    linarith
  rcases eq_or_lt_of_le hv_nn with hv0 | hvpos
  · rw [← hv0, eta_zero]
    exact mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) (totalInfluence_nonneg f)
  · set q := min ((1 - expect f) / 2) ((1 + expect f) / 2)
    have hmu_le1 : expect f ≤ 1 := by
      calc expect f ≤ expect (fun _ => (1 : ℝ)) :=
            expect_mono fun x => by rcases hf x with h | h <;> linarith
        _ = 1 := GrossLSICut.expect_const 1
    have hmu_ge : -1 ≤ expect f := by
      calc (-1 : ℝ) = expect (fun _ => (-1 : ℝ)) := (GrossLSICut.expect_const (-1)).symm
        _ ≤ expect f := expect_mono fun x => by rcases hf x with h | h <;> linarith
    have hq_nn : 0 ≤ q := le_min (by linarith) (by linarith)
    have hq_half : q ≤ 1 / 2 := by
      dsimp [q]; cases le_total ((1 - expect f) / 2) ((1 + expect f) / 2) with
      | inl h => rw [min_eq_left h]; linarith
      | inr h => rw [min_eq_right h]; linarith
    have hv_eq : v = 4 * q * (1 - q) := by
      dsimp [v, q]; rw [fourierCoeff_empty]
      cases le_total ((1 - expect f) / 2) ((1 + expect f) / 2) with
      | inl h => rw [min_eq_left h]; ring
      | inr h => rw [min_eq_right h]; ring
    have hiso : 2 * eta q ≤ Real.log 2 * totalInfluence f := by
      have h1 := hypercube_edge_isoperimetry hf
      have hneg_bool : IsBoolean (fun x => -f x) := fun x => by rcases hf x with h | h <;> simp [h]
      have h2 := hypercube_edge_isoperimetry hneg_bool
      have hinf_neg : totalInfluence (fun x => -f x) = totalInfluence f := by
        rw [totalInfluence_eq_sum_card_mul_sq, totalInfluence_eq_sum_card_mul_sq]
        refine sum_congr rfl fun S _ => by rw [fourierCoeff_neg, neg_sq]
      rw [expect_neg, hinf_neg] at h2
      dsimp [q]
      cases le_total ((1 - expect f) / 2) ((1 + expect f) / 2) with
      | inl h => rw [min_eq_left h]; exact h1
      | inr h => rw [min_eq_right h]; simpa [sub_neg_eq_add] using h2
    have hq_pos : 0 < q := by
      by_contra hle; push Not at hle
      have hq0 : q = 0 := le_antisymm hle hq_nn
      rw [hq0] at hv_eq; linarith
    have hv_ge_q : q ≤ v := by rw [hv_eq]; nlinarith
    have hv_le_4q : v ≤ 4 * q := by rw [hv_eq]; nlinarith
    have hv_le1 : v ≤ 1 := by dsimp [v]; linarith [sq_nonneg (fourierCoeff f ∅)]
    have heta_le_4 : eta v ≤ 4 * eta q := by
      unfold eta
      have hlog1 : Real.log (1 / v) ≤ Real.log (1 / q) :=
        Real.log_le_log (one_div_pos.mpr hvpos) (one_div_le_one_div_of_le hq_pos hv_ge_q)
      have hlog_nn : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hvpos).mpr hv_le1)
      rw [Real.log_div one_ne_zero hvpos.ne', Real.log_one, zero_sub] at hlog1 hlog_nn
      rw [Real.log_div one_ne_zero hq_pos.ne', Real.log_one, zero_sub] at hlog1
      nlinarith
    linarith

/-- **Part III.2 (`fourier_l1_sharp_FEI`)**:
    For every Boolean `f : Cube n → ℝ` (uniformly down to `I(f) → 0`),
    `H'(f) ≤ (2 * log (∑_S |f̂(S)|) + 4 * log 2) * I(f)`. -/
theorem fourier_l1_sharp_FEI {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    fourierEntropyNonempty f ≤
      (2 * Real.log (∑ S : Finset (Fin n), |fourierCoeff f S|) + 4 * Real.log 2) *
        totalInfluence f := by
  have hl1_ge1 : 1 ≤ ∑ S : Finset (Fin n), |fourierCoeff f S| := by
    rw [← parseval_boolean hf]
    refine sum_le_sum fun S _ => ?_
    have hle1 : (fourierCoeff f S) ^ 2 ≤ 1 :=
      (single_le_sum (f := fun T : Finset (Fin n) => (fourierCoeff f T) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ S)).trans (parseval_boolean hf).le
    have habs_le1 : |fourierCoeff f S| ≤ 1 := by
      have h := Real.sqrt_le_sqrt hle1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at h
    nlinarith [sq_abs (fourierCoeff f S), abs_nonneg (fourierCoeff f S)]
  have hlog_l1_nn : 0 ≤ Real.log (∑ S : Finset (Fin n), |fourierCoeff f S|) :=
    Real.log_nonneg hl1_ge1
  set s := (univ : Finset (Finset (Fin n))).erase ∅
  set V : ℝ := ∑ S ∈ s, (fourierCoeff f S) ^ 2
  have hV_eq : V = 1 - (fourierCoeff f ∅) ^ 2 := by
    have hp := parseval_boolean hf
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))] at hp
    dsimp [V, s]; linarith
  have hV_nn : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hV_le_I : V ≤ totalInfluence f := by
    rw [totalInfluence_eq_sum_card_mul_sq]
    calc
      V ≤ ∑ S ∈ s, (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
            refine sum_le_sum fun S hS => ?_
            have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
            nlinarith [sq_nonneg (fourierCoeff f S)]
      _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
  · have hall0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hV0.symm
    have hH0 : fourierEntropyNonempty f = 0 :=
      sum_eq_zero fun S hS => by rw [hall0 S hS, eta_zero]
    rw [hH0]
    exact mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) (totalInfluence_nonneg f)
  · set L : ℝ := ∑ S ∈ s, |fourierCoeff f S|
    have hLpos : 0 < L := by
      by_contra hle; push Not at hle
      have hL0 : L = 0 := le_antisymm hle (sum_nonneg fun _ _ => abs_nonneg _)
      have hall0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hL0
      have hV0 : V = 0 := sum_eq_zero fun S hS => by
        have := abs_eq_zero.mp (hall0 S hS); rw [this]; norm_num
      linarith
    have hL_le : L ≤ ∑ S : Finset (Fin n), |fourierCoeff f S| :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)
    have hjen := sum_eta_sq_le_two_mul_log_div s (fun S => |fourierCoeff f S|)
      (fun _ _ => abs_nonneg _) (by simpa [sq_abs] using hVpos)
    simp only [sq_abs] at hjen
    have hsplit : 2 * V * Real.log (L / V) = 2 * V * Real.log L + 2 * eta V := by
      unfold eta; rw [Real.log_div hLpos.ne' hVpos.ne']; ring
    have hlogL_le : Real.log L ≤ Real.log (∑ S : Finset (Fin n), |fourierCoeff f S|) :=
      Real.log_le_log hLpos hL_le
    have hterm1 : 2 * V * Real.log L ≤
        2 * Real.log (∑ S : Finset (Fin n), |fourierCoeff f S|) * totalInfluence f := by
      have h1 := mul_le_mul_of_nonneg_left hlogL_le (by linarith : (0 : ℝ) ≤ 2 * V)
      have h2 := mul_le_mul_of_nonneg_right hV_le_I (by linarith : (0 : ℝ) ≤ 2 * Real.log (∑ S, |fourierCoeff f S|))
      linarith
    have hterm2 : eta V ≤ 2 * Real.log 2 * totalInfluence f := by
      rw [hV_eq]; exact eta_variance_le_two_log2_inf hf
    unfold fourierEntropyNonempty
    linarith

/-- **Part III.2 Full-Entropy Corollary (`fourier_l1_sharp_full_FEI`)**:
    For every Boolean `f : Cube n → ℝ`,
    `H(f) ≤ (2 * log (∑_S |f̂(S)|) + 4 * log 2 + 1) * I(f)`. -/
theorem fourier_l1_sharp_full_FEI {n : ℕ} {f : Cube n → ℝ} (hf : IsBoolean f) :
    fourierEntropy f ≤
      (2 * Real.log (∑ S : Finset (Fin n), |fourierCoeff f S|) + 4 * Real.log 2 + 1) *
        totalInfluence f := by
  have hH_split : fourierEntropy f = eta ((fourierCoeff f ∅) ^ 2) + fourierEntropyNonempty f := by
    unfold fourierEntropy fourierEntropyNonempty
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
  have heta0_le : eta ((fourierCoeff f ∅) ^ 2) ≤ totalInfluence f := by
    set p0 := (fourierCoeff f ∅) ^ 2
    have hp0_nn : 0 ≤ p0 := sq_nonneg _
    have hp0_le1 : p0 ≤ 1 :=
      (single_le_sum (f := fun S : Finset (Fin n) => (fourierCoeff f S) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ ∅)).trans (parseval_boolean hf).le
    have h1mp0_le : 1 - p0 ≤ totalInfluence f := by
      have hp := parseval_boolean hf
      rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))] at hp
      rw [totalInfluence_eq_sum_card_mul_sq]
      have h1 : 1 - p0 = ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2 := by
        dsimp [p0]; linarith
      rw [h1]
      calc
        ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff f S) ^ 2
            ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
              refine sum_le_sum fun S hS => ?_
              have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
                exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
              nlinarith [sq_nonneg (fourierCoeff f S)]
        _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    rcases eq_or_lt_of_le hp0_nn with h0 | hp0_pos
    · rw [← h0, eta_zero]; exact totalInfluence_nonneg f
    · have hle : eta p0 ≤ 1 - p0 := by
        unfold eta
        have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp0_pos)
        rw [Real.log_div one_ne_zero hp0_pos.ne', Real.log_one, zero_sub] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hp0_pos.le
        have hrhs : p0 * (1 / p0 - 1) = 1 - p0 := by field_simp [hp0_pos.ne']
        linarith
      linarith
  have h1 := fourier_l1_sharp_FEI hf
  linarith

/-! ### Part III.3 Plackett–Luce Weighted Hodge Representation & Pointwise Bounds  -/

/-- `w`-weighted Hodge preimage `φ^{(w)}_i(x) = ∑_{S ∋ i} (w_i / ∑_{j ∈ S} w_j) û(S) χ_S(x)`. -/
noncomputable def weightedHodge {n : ℕ} (w : Fin n → ℝ) (u : Cube n → ℝ) : EdgeField n :=
  fun i x => ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S),
    (w i / (∑ j ∈ S, w j)) * fourierCoeff u S * walsh S x

lemma isEdgeField_weightedHodge {n : ℕ} (w : Fin n → ℝ) (u : Cube n → ℝ) :
    IsEdgeField (weightedHodge w u) := by
  intro i x
  unfold weightedHodge
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [walsh_flipCoord, if_pos (mem_filter.mp hS).2]; ring

lemma edgeDiv_weightedHodge {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {u : Cube n → ℝ} (hmean : expect u = 0) (x : Cube n) :
    edgeDiv (weightedHodge w u) x = u x := by
  unfold edgeDiv weightedHodge
  simp_rw [sum_filter]
  rw [sum_comm]
  have hpt : ∀ S : Finset (Fin n),
      ∑ i : Fin n, (if i ∈ S then (w i / (∑ j ∈ S, w j)) * fourierCoeff u S * walsh S x else 0) =
        fourierCoeff u S * walsh S x := by
    intro S
    by_cases hS : S = ∅
    · subst hS
      simp only [notMem_empty, ↓reduceIte, sum_const_zero]
      rw [fourierCoeff_empty, hmean, zero_mul]
    · rw [← sum_filter]
      have hfeq : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hfeq, ← sum_mul, ← sum_mul, ← sum_div]
      obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hS
      have hpos : 0 < ∑ j ∈ S, w j :=
        lt_of_lt_of_le (hw i₀) (single_le_sum (fun j _ => (hw j).le) hi₀)
      rw [div_self hpos.ne', one_mul]
  simp_rw [hpt]
  exact walsh_inversion u x

/-- Suffix conditional expectation under permutation `τ`: fixes coordinates `l` with `s ≤ (τ.symm l).val`. -/
noncomputable def condExpSuffix {n : ℕ} (τ : Equiv.Perm (Fin n)) (s : ℕ)
    (u : Cube n → ℝ) (x : Cube n) : ℝ :=
  expect (fun y' : Cube n => u (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l))

/-- Martingale-exposure edge field in reverse permutation order (`τ(n-1)` revealed first, `τ(0)` last). -/
noncomputable def martingaleFieldPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Cube n → ℝ) : EdgeField n :=
  fun i x => condExpSuffix τ (τ.symm i).val u x - condExpSuffix τ ((τ.symm i).val + 1) u x

private lemma condExpSuffix_eq_avg {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Cube n → ℝ)
    (i : Fin n) (x : Cube n) :
    condExpSuffix τ ((τ.symm i).val + 1) u x =
      (condExpSuffix τ (τ.symm i).val u x + condExpSuffix τ (τ.symm i).val u (flipCoord x i)) / 2 := by
  unfold condExpSuffix
  rw [expect_eq_avg_update i (x i)]
  congr 1; congr 1
  · refine expect_congr fun y' => ?_
    congr 1; ext l
    by_cases hge : (τ.symm i).val + 1 ≤ (τ.symm l).val
    · have hge0 : (τ.symm i).val ≤ (τ.symm l).val := by omega
      rw [if_pos hge, if_pos hge0]
    · by_cases hli : l = i
      · subst hli; simp [Function.update]
      · have hne : (τ.symm l).val ≠ (τ.symm i).val := fun h =>
          hli (τ.symm.injective (Fin.ext h))
        have hnot0 : ¬ (τ.symm i).val ≤ (τ.symm l).val := by omega
        rw [if_neg hge, if_neg hnot0, Function.update_of_ne hli]
  · refine expect_congr fun y' => ?_
    congr 1; ext l
    by_cases hge : (τ.symm i).val + 1 ≤ (τ.symm l).val
    · have hge0 : (τ.symm i).val ≤ (τ.symm l).val := by omega
      have hli : l ≠ i := fun h => by subst h; omega
      rw [if_pos hge, if_pos hge0, flipCoord_apply_ne x hli]
    · by_cases hli : l = i
      · subst hli; simp [Function.update, flipCoord]
      · have hne : (τ.symm l).val ≠ (τ.symm i).val := fun h =>
          hli (τ.symm.injective (Fin.ext h))
        have hnot0 : ¬ (τ.symm i).val ≤ (τ.symm l).val := by omega
        rw [if_neg hge, if_neg hnot0, Function.update_of_ne hli]

lemma martingaleFieldPerm_eq_half_diff {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Cube n → ℝ)
    (i : Fin n) (x : Cube n) :
    martingaleFieldPerm τ u i x =
      (condExpSuffix τ (τ.symm i).val u x - condExpSuffix τ (τ.symm i).val u (flipCoord x i)) / 2 := by
  unfold martingaleFieldPerm
  rw [condExpSuffix_eq_avg τ u i x]; ring

lemma martingaleFieldPerm_eq_expect_deriv {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Cube n → ℝ)
    (i : Fin n) (x : Cube n) :
    martingaleFieldPerm τ u i x =
      expect (fun y' : Cube n =>
        GrossLSICut.deriv i u (fun l : Fin n => if (τ.symm i).val ≤ (τ.symm l).val then x l else y' l)) := by
  rw [martingaleFieldPerm_eq_half_diff]
  unfold condExpSuffix
  rw [← expect_sub, ← expect_div_const]
  refine expect_congr fun y' => ?_
  unfold GrossLSICut.deriv
  have hflip_arg : (fun l : Fin n => if (τ.symm i).val ≤ (τ.symm l).val then flipCoord x i l else y' l) =
      flipCoord (fun l : Fin n => if (τ.symm i).val ≤ (τ.symm l).val then x l else y' l) i := by
    ext l
    by_cases hli : l = i
    · subst hli; simp [flipCoord]
    · simp only [flipCoord_apply_ne _ hli]
  rw [hflip_arg]

lemma martingaleFieldPerm_walsh_expansion {n : ℕ} (τ : Equiv.Perm (Fin n)) (u : Cube n → ℝ)
    (i : Fin n) (x : Cube n) :
    martingaleFieldPerm τ u i x =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ ∀ j ∈ S, τ.symm i ≤ τ.symm j),
        fourierCoeff u S * walsh S x := by
  have hwalsh_cond : ∀ (s : ℕ) (S : Finset (Fin n)),
      expect (fun y' : Cube n => walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l)) =
        if ∀ j ∈ S, s ≤ (τ.symm j).val then walsh S x else 0 := by
    intro s S
    by_cases hall : ∀ j ∈ S, s ≤ (τ.symm j).val
    · rw [if_pos hall]
      have hpt : ∀ y' : Cube n, walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l) =
          walsh S x := fun y' => prod_congr rfl fun j hj => by dsimp only; rw [if_pos (hall j hj)]
      rw [expect_congr hpt, GrossLSICut.expect_const]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨j₀, hj₀S, hj₀lt⟩ := hall
      have hneg : expect (fun y' : Cube n => walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l)) =
          -expect (fun y' : Cube n => walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l)) := by
        calc
          expect (fun y' : Cube n => walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l))
              = expect (fun y' : Cube n => walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else flipCoord y' j₀ l)) :=
                (expect_flipCoord j₀ _).symm
          _ = expect (fun y' : Cube n => -walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l)) := by
                refine expect_congr fun y' => ?_
                have hfn : (fun l : Fin n => if s ≤ (τ.symm l).val then x l else flipCoord y' j₀ l) =
                    flipCoord (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l) j₀ := by
                  ext l
                  by_cases hlj : l = j₀
                  · subst hlj
                    have hnot : ¬ s ≤ (τ.symm l).val := by omega
                    simp [flipCoord, hnot]
                  · simp [flipCoord_apply_ne _ hlj]
                rw [hfn, walsh_flipCoord, if_pos hj₀S]
          _ = -expect (fun y' : Cube n => walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l)) :=
                expect_neg _
      linarith
  have hcond_exp : ∀ s : ℕ, condExpSuffix τ s u x =
      ∑ S : Finset (Fin n),
        if ∀ j ∈ S, s ≤ (τ.symm j).val then fourierCoeff u S * walsh S x else 0 := by
    intro s
    unfold condExpSuffix
    have hinv : ∀ y' : Cube n,
        u (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l) =
          ∑ S : Finset (Fin n), fourierCoeff u S *
            walsh S (fun l : Fin n => if s ≤ (τ.symm l).val then x l else y' l) :=
      fun y' => (walsh_inversion u _).symm
    rw [expect_congr hinv, expect_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [expect_const_mul, hwalsh_cond s S]
    split_ifs <;> ring
  unfold martingaleFieldPerm
  rw [hcond_exp, hcond_exp, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hle : ∀ j ∈ S, τ.symm i ≤ τ.symm j
  · have hle_val : ∀ j ∈ S, (τ.symm i).val ≤ (τ.symm j).val := fun j hj => hle j hj
    rw [if_pos hle_val]
    by_cases hiS : i ∈ S
    · have hnot : ¬ ∀ j ∈ S, (τ.symm i).val + 1 ≤ (τ.symm j).val := fun h => by
        have := h i hiS; omega
      rw [if_neg hnot, if_pos ⟨hiS, hle⟩, sub_zero]
    · have hgt : ∀ j ∈ S, (τ.symm i).val + 1 ≤ (τ.symm j).val := fun j hj => by
        have h1 := hle_val j hj
        have hne : (τ.symm j).val ≠ (τ.symm i).val := fun h =>
          hiS (by have := τ.symm.injective (Fin.ext h); rwa [← this])
        omega
      rw [if_pos hgt, if_neg (fun h => hiS h.1), sub_self]
  · have hnot1 : ¬ ∀ j ∈ S, (τ.symm i).val ≤ (τ.symm j).val := fun h => hle (fun j hj => h j hj)
    have hnot2 : ¬ ∀ j ∈ S, (τ.symm i).val + 1 ≤ (τ.symm j).val := fun h =>
      hnot1 (fun j hj => by have := h j hj; omega)
    rw [if_neg hnot1, if_neg hnot2, if_neg (fun h => hle h.2), sub_self]

/-- Finite Plackett–Luce probability weight on `Equiv.Perm (Fin n)`:
    `plWeight w τ = ∏_{k : Fin n} w(τ k) / (∑_{r ≥ k} w(τ r))`. -/
noncomputable def plWeight {n : ℕ} (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ k : Fin n, w (τ k) / ∑ r ∈ univ.filter (fun r : Fin n => k ≤ r), w (τ r)

lemma plWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (τ : Equiv.Perm (Fin n)) :
    0 ≤ plWeight w τ := by
  unfold plWeight
  refine prod_nonneg fun k _ => div_nonneg (hw _).le (sum_nonneg fun _ _ => (hw _).le)

private def swapSucc {n : ℕ} (l : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  Equiv.swap (0 : Fin (n + 1)) l j.succ

private lemma swapSucc_injective {n : ℕ} (l : Fin (n + 1)) :
    Function.Injective (swapSucc l) :=
  (Equiv.swap (0 : Fin (n + 1)) l).injective.comp (Fin.succ_injective n)

private lemma exists_swapSucc_eq {n : ℕ} {l j : Fin (n + 1)} (hne : j ≠ l) :
    ∃ j' : Fin n, swapSucc l j' = j := by
  have hne0 : Equiv.swap (0 : Fin (n + 1)) l j ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrArg (Equiv.swap (0 : Fin (n + 1)) l) h0
    simpa [Equiv.swap_apply_left] using h1
  rcases Fin.eq_zero_or_eq_succ (Equiv.swap (0 : Fin (n + 1)) l j) with h0 | ⟨j', hj'⟩
  · exact absurd h0 hne0
  · refine ⟨j', ?_⟩
    unfold swapSucc
    rw [← hj', Equiv.swap_apply_self]

private lemma plWeight_decomposeFin_symm {n : ℕ} (w : Fin (n + 1) → ℝ)
    (l : Fin (n + 1)) (τ' : Equiv.Perm (Fin n)) :
    plWeight w (Equiv.Perm.decomposeFin.symm (l, τ')) =
      (w l / ∑ r : Fin (n + 1), w r) * plWeight (fun j : Fin n => w (swapSucc l j)) τ' := by
  unfold plWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · have h0 : Equiv.Perm.decomposeFin.symm (l, τ') 0 = l := by simp
    have hfilt : univ.filter (fun r : Fin (n + 1) => (0 : Fin (n + 1)) ≤ r) = univ := by
      ext r; simp
    rw [h0, hfilt]
    congr 1
    exact Fintype.sum_equiv (Equiv.Perm.decomposeFin.symm (l, τ')) _ w (fun _ => rfl)
  · refine prod_congr rfl fun k _ => ?_
    have hsk : Equiv.Perm.decomposeFin.symm (l, τ') k.succ = swapSucc l (τ' k) := by
      simp [swapSucc, Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [hsk]
    congr 1
    have hfilt_eq : univ.filter (fun r : Fin (n + 1) => k.succ ≤ r) =
        (univ.filter (fun r' : Fin n => k ≤ r')).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hle
        refine Fin.cases ?_ ?_ r hle
        · intro h0; exfalso; exact absurd h0 (not_le.mpr (Fin.succ_pos k))
        · intro r' hr'; exact ⟨r', Fin.succ_le_succ_iff.mp hr', rfl⟩
      · rintro ⟨r', hr', rfl⟩
        exact Fin.succ_le_succ_iff.mpr hr'
    rw [hfilt_eq, sum_map]
    refine sum_congr rfl fun r' _ => ?_
    simp [swapSucc, Equiv.Perm.decomposeFin_symm_apply_succ]

lemma sum_plWeight : ∀ {n : ℕ} {w : Fin n → ℝ}, (∀ i, 0 < w i) →
    ∑ τ : Equiv.Perm (Fin n), plWeight w τ = 1
  | 0, w, _ => by
      have hu : (univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
        ext τ; simp only [mem_univ, mem_singleton, true_iff]; ext i; exact Fin.elim0 i
      rw [hu, sum_singleton]; simp [plWeight]
  | n + 1, w, hw => by
      rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
        (fun p => plWeight w (Equiv.Perm.decomposeFin.symm p)) (plWeight w) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ l : Fin (n + 1),
          ∑ τ' : Equiv.Perm (Fin n), plWeight w (Equiv.Perm.decomposeFin.symm (l, τ')) =
            w l / ∑ r : Fin (n + 1), w r := by
        intro l
        simp_rw [plWeight_decomposeFin_symm w l, ← mul_sum]
        rw [sum_plWeight (fun j => hw (swapSucc l j)), mul_one]
      simp_rw [hinner, ← sum_div]
      have hWpos : 0 < ∑ r : Fin (n + 1), w r :=
        lt_of_lt_of_le (hw 0) (single_le_sum (fun r _ => (hw r).le) (mem_univ 0))
      exact div_self hWpos.ne'

/-- **Exact Plackett–Luce Minimum-Index Identity (Pure Finite Induction, Zero Integrals)**:
    For every `S : Finset (Fin n)` and `i ∈ S`, the Plackett–Luce probability that `i` appears
    first among `S` in `τ` equals `w i / ∑_{j ∈ S} w j`. -/
lemma sum_plWeight_first_in_set :
    ∀ {n : ℕ} {w : Fin n → ℝ}, (∀ i, 0 < w i) →
      ∀ (S : Finset (Fin n)) (i : Fin n), i ∈ S →
        ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ j ∈ S, τ.symm i ≤ τ.symm j),
          plWeight w τ = w i / ∑ j ∈ S, w j
  | 0, _, _, _, i, _ => Fin.elim0 i
  | n + 1, w, hw, S, i, hiS => by
      rw [sum_filter]
      rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
        (fun p => if ∀ j ∈ S, (Equiv.Perm.decomposeFin.symm p).symm i ≤
            (Equiv.Perm.decomposeFin.symm p).symm j then
          plWeight w (Equiv.Perm.decomposeFin.symm p) else 0)
        (fun τ => if ∀ j ∈ S, τ.symm i ≤ τ.symm j then plWeight w τ else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      set W : ℝ := ∑ r : Fin (n + 1), w r
      have hWpos : 0 < W := lt_of_lt_of_le (hw 0) (single_le_sum (fun r _ => (hw r).le) (mem_univ 0))
      have hSpos : 0 < ∑ j ∈ S, w j :=
        lt_of_lt_of_le (hw i) (single_le_sum (fun j _ => (hw j).le) hiS)
      have hbranch : ∀ l : Fin (n + 1),
          ∑ τ' : Equiv.Perm (Fin n),
            (if ∀ j ∈ S, (Equiv.Perm.decomposeFin.symm (l, τ')).symm i ≤
                (Equiv.Perm.decomposeFin.symm (l, τ')).symm j then
              plWeight w (Equiv.Perm.decomposeFin.symm (l, τ')) else 0) =
            if l = i then w i / W
            else if l ∈ S then 0
            else (w l / W) * (w i / ∑ j ∈ S, w j) := by
        intro l
        by_cases hli : l = i
        · subst hli
          rw [if_pos rfl]
          have htrue : ∀ (τ' : Equiv.Perm (Fin n)) (j : Fin (n + 1)),
              (Equiv.Perm.decomposeFin.symm (l, τ')).symm l ≤
                (Equiv.Perm.decomposeFin.symm (l, τ')).symm j := by
            intro τ' j
            have h0 : (Equiv.Perm.decomposeFin.symm (l, τ')).symm l = 0 := by
              rw [Equiv.symm_apply_eq]; simp
            rw [h0]; exact Fin.zero_le _
          have hpt : ∀ τ' : Equiv.Perm (Fin n),
              (if ∀ j ∈ S, (Equiv.Perm.decomposeFin.symm (l, τ')).symm l ≤
                  (Equiv.Perm.decomposeFin.symm (l, τ')).symm j then
                plWeight w (Equiv.Perm.decomposeFin.symm (l, τ')) else 0) =
                (w l / W) * plWeight (fun j => w (swapSucc l j)) τ' := fun τ' => by
            rw [if_pos (fun j _ => htrue τ' j), plWeight_decomposeFin_symm]
          simp_rw [hpt, ← mul_sum, sum_plWeight (fun j => hw (swapSucc l j)), mul_one]
        · rw [if_neg hli]
          by_cases hlS : l ∈ S
          · rw [if_pos hlS]
            refine sum_eq_zero fun τ' _ => ?_
            rw [if_neg]; intro hall
            have hle := hall l hlS
            have h0 : (Equiv.Perm.decomposeFin.symm (l, τ')).symm l = 0 := by
              rw [Equiv.symm_apply_eq]; simp
            rw [h0] at hle
            have hi0 : (Equiv.Perm.decomposeFin.symm (l, τ')).symm i = 0 :=
              le_antisymm hle (Fin.zero_le _)
            have heq : i = l := by
              have := Equiv.symm_apply_eq (Equiv.Perm.decomposeFin.symm (l, τ')) |>.mp hi0
              simpa using this
            exact hli heq.symm
          · rw [if_neg hlS]
            let S' : Finset (Fin n) := univ.filter fun j' : Fin n => swapSucc l j' ∈ S
            obtain ⟨i', hi'eq⟩ := exists_swapSucc_eq (Ne.symm hli)
            have hi'S' : i' ∈ S' := mem_filter.mpr ⟨mem_univ i', by rwa [hi'eq]⟩
            have hsumS' : ∑ j' ∈ S', w (swapSucc l j') = ∑ j ∈ S, w j := by
              have himg : S'.image (swapSucc l) = S := by
                ext j; simp only [S', mem_image, mem_filter, mem_univ, true_and]
                constructor
                · rintro ⟨j', hj', rfl⟩; exact hj'
                · intro hjS
                  have hne : j ≠ l := fun h => hlS (h ▸ hjS)
                  obtain ⟨j', rfl⟩ := exists_swapSucc_eq hne
                  exact ⟨j', hjS, rfl⟩
              rw [← himg, sum_image (fun _ _ _ _ h => swapSucc_injective l h)]
            have hiff : ∀ τ' : Equiv.Perm (Fin n),
                (∀ j ∈ S, (Equiv.Perm.decomposeFin.symm (l, τ')).symm i ≤
                  (Equiv.Perm.decomposeFin.symm (l, τ')).symm j) ↔
                (∀ j' ∈ S', τ'.symm i' ≤ τ'.symm j') := by
              intro τ'
              have hsymm_succ : ∀ j' : Fin n,
                  (Equiv.Perm.decomposeFin.symm (l, τ')).symm (swapSucc l j') = (τ'.symm j').succ := by
                intro j'
                rw [Equiv.symm_apply_eq]
                simp [swapSucc, Equiv.Perm.decomposeFin_symm_apply_succ]
              constructor
              · intro hall j' hj'
                have h1 := hall (swapSucc l j') (mem_filter.mp hj').2
                rw [← hi'eq, hsymm_succ i', hsymm_succ j'] at h1
                exact Fin.succ_le_succ_iff.mp h1
              · intro hall j hj
                have hne : j ≠ l := fun h => hlS (h ▸ hj)
                obtain ⟨j', rfl⟩ := exists_swapSucc_eq hne
                rw [← hi'eq, hsymm_succ i', hsymm_succ j']
                exact Fin.succ_le_succ_iff.mpr (hall j' (mem_filter.mpr ⟨mem_univ j', hj⟩))
            have hpt : ∀ τ' : Equiv.Perm (Fin n),
                (if ∀ j ∈ S, (Equiv.Perm.decomposeFin.symm (l, τ')).symm i ≤
                    (Equiv.Perm.decomposeFin.symm (l, τ')).symm j then
                  plWeight w (Equiv.Perm.decomposeFin.symm (l, τ')) else 0) =
                  (w l / W) * (if ∀ j' ∈ S', τ'.symm i' ≤ τ'.symm j' then
                    plWeight (fun j' => w (swapSucc l j')) τ' else 0) := fun τ' => by
              rw [if_congr (hiff τ') rfl rfl, plWeight_decomposeFin_symm]
              split_ifs <;> ring
            simp_rw [hpt, ← mul_sum, ← sum_filter]
            rw [sum_plWeight_first_in_set (fun j' => hw (swapSucc l j')) S' i' hi'S', hsumS', hi'eq]
      simp_rw [hbranch]
      have hsplit : ∑ l : Fin (n + 1),
            (if l = i then w i / W else if l ∈ S then 0 else (w l / W) * (w i / ∑ j ∈ S, w j)) =
          w i / W + ((W - ∑ j ∈ S, w j) / W) * (w i / ∑ j ∈ S, w j) := by
        rw [← add_sum_erase _ _ (mem_univ i), if_pos rfl]
        congr 1
        have h1 : ∑ l ∈ univ.erase i,
              (if l = i then w i / W else if l ∈ S then 0 else (w l / W) * (w i / ∑ j ∈ S, w j)) =
            ∑ l ∈ univ \ S, (w l / W) * (w i / ∑ j ∈ S, w j) := by
          have hsub : univ \ S ⊆ univ.erase i := fun l hl =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp hl).2 (h ▸ hiS), mem_univ l⟩
          rw [← sum_subset hsub]
          · refine sum_congr rfl fun l hl => ?_
            have hne : l ≠ i := fun h => (mem_sdiff.mp hl).2 (h ▸ hiS)
            rw [if_neg hne, if_neg (mem_sdiff.mp hl).2]
          · intro l hl hns
            have hne : l ≠ i := (mem_erase.mp hl).1
            have hlS : l ∈ S := by
              by_contra hnot; exact hns (mem_sdiff.mpr ⟨mem_univ l, hnot⟩)
            rw [if_neg hne, if_pos hlS]
        rw [h1, ← sum_mul, ← sum_div]
        have hsdiff : ∑ l ∈ univ \ S, w l = W - ∑ j ∈ S, w j := by
          have := sum_sdiff (subset_univ S) (f := w)
          dsimp [W]; linarith
        rw [hsdiff]
      rw [hsplit]
      field_simp [hWpos.ne', hSpos.ne']; ring

/-- **Part III.3a (`plackett_luce_hodge_eq_expect`)**:
    For every `w : Fin n → ℝ` (`w_i > 0`) and every `u : Cube n → ℝ`, the `w`-weighted Hodge
    preimage equals the exact Plackett–Luce expectation of Martingale-Exposure fields:
    `weightedHodge w u i x = ∑_{τ ∈ S_n} plWeight w τ * martingaleFieldPerm τ u i x`. -/
theorem plackett_luce_hodge_eq_expect {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (u : Cube n → ℝ) (i : Fin n) (x : Cube n) :
    weightedHodge w u i x =
      ∑ τ : Equiv.Perm (Fin n), plWeight w τ * martingaleFieldPerm τ u i x := by
  simp_rw [martingaleFieldPerm_walsh_expansion, sum_filter, mul_sum]
  rw [sum_comm]
  unfold weightedHodge
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hiS : i ∈ S
  · rw [if_pos hiS]
    have hpt : ∀ τ : Equiv.Perm (Fin n),
        plWeight w τ * (if i ∈ S ∧ ∀ j ∈ S, τ.symm i ≤ τ.symm j then fourierCoeff u S * walsh S x else 0) =
          (if ∀ j ∈ S, τ.symm i ≤ τ.symm j then plWeight w τ else 0) * (fourierCoeff u S * walsh S x) :=
      fun τ => by by_cases h : ∀ j ∈ S, τ.symm i ≤ τ.symm j <;> simp [hiS, h]
    simp_rw [hpt, ← sum_mul, ← sum_filter]
    rw [sum_plWeight_first_in_set hw S i hiS]; ring
  · rw [if_neg hiS]
    symm
    exact sum_eq_zero fun τ _ => by simp [hiS]

/-- **Part III.3b (`plackett_luce_hodge_bound`)**:
    For every `w : Fin n → ℝ` (`w_i > 0`), every mean-zero `u : Cube n → ℝ`, every `i : Fin n`,
    and every `x : Cube n`:
    1. `|weightedHodge w u i x| ≤ (sSup (Set.range u) - sInf (Set.range u)) / 2`, and
    2. `|weightedHodge w u i x| ≤ sSup (Set.range (fun y => |GrossLSICut.deriv i u y|))`. -/
theorem plackett_luce_hodge_bound {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {u : Cube n → ℝ} (hmean : expect u = 0) (i : Fin n) (x : Cube n) :
    IsEdgeField (weightedHodge w u) ∧
    edgeDiv (weightedHodge w u) x = u x ∧
    |weightedHodge w u i x| ≤ (sSup (Set.range u) - sInf (Set.range u)) / 2 ∧
    |weightedHodge w u i x| ≤ sSup (Set.range (fun y => |GrossLSICut.deriv i u y|)) := by
  refine ⟨isEdgeField_weightedHodge w u, edgeDiv_weightedHodge hw hmean x, ?_, ?_⟩
  · -- Oscillation bound via Plackett-Luce convex combination
    have hbdd_u_above : BddAbove (Set.range u) := (Set.finite_range u).bddAbove
    have hbdd_u_below : BddBelow (Set.range u) := (Set.finite_range u).bddBelow
    have hperm_osc : ∀ τ : Equiv.Perm (Fin n),
        |martingaleFieldPerm τ u i x| ≤ (sSup (Set.range u) - sInf (Set.range u)) / 2 := by
      intro τ
      rw [martingaleFieldPerm_eq_half_diff]
      have hcond_bounds : ∀ z : Cube n,
          sInf (Set.range u) ≤ condExpSuffix τ (τ.symm i).val u z ∧
            condExpSuffix τ (τ.symm i).val u z ≤ sSup (Set.range u) := by
        intro z; unfold condExpSuffix
        constructor
        · calc sInf (Set.range u) = expect (fun _ => sInf (Set.range u)) := (GrossLSICut.expect_const _).symm
            _ ≤ _ := expect_mono fun y' => csInf_le hbdd_u_below ⟨_, rfl⟩
        · calc _ ≤ expect (fun _ => sSup (Set.range u)) := expect_mono fun y' => le_csSup hbdd_u_above ⟨_, rfl⟩
            _ = sSup (Set.range u) := GrossLSICut.expect_const _
      have h1 := hcond_bounds x
      have h2 := hcond_bounds (flipCoord x i)
      rw [abs_le]; constructor <;> linarith
    rw [plackett_luce_hodge_eq_expect hw u i x]
    calc
      |∑ τ : Equiv.Perm (Fin n), plWeight w τ * martingaleFieldPerm τ u i x|
          ≤ ∑ τ : Equiv.Perm (Fin n), |plWeight w τ * martingaleFieldPerm τ u i x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ : Equiv.Perm (Fin n), plWeight w τ * |martingaleFieldPerm τ u i x| :=
            sum_congr rfl fun τ _ => by rw [abs_mul, abs_of_nonneg (plWeight_nonneg hw τ)]
      _ ≤ ∑ τ : Equiv.Perm (Fin n), plWeight w τ * ((sSup (Set.range u) - sInf (Set.range u)) / 2) :=
            sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hperm_osc τ) (plWeight_nonneg hw τ)
      _ = (sSup (Set.range u) - sInf (Set.range u)) / 2 := by
            rw [← sum_mul, sum_plWeight hw, one_mul]
  · -- Derivative L^∞ contraction bound via Plackett-Luce convex combination
    have hbdd_d : BddAbove (Set.range (fun y => |GrossLSICut.deriv i u y|)) :=
      (Set.finite_range _).bddAbove
    have hperm_deriv : ∀ τ : Equiv.Perm (Fin n),
        |martingaleFieldPerm τ u i x| ≤ sSup (Set.range (fun y => |GrossLSICut.deriv i u y|)) := by
      intro τ
      rw [martingaleFieldPerm_eq_expect_deriv]
      have habs : |expect (fun y' : Cube n =>
            GrossLSICut.deriv i u (fun l : Fin n => if (τ.symm i).val ≤ (τ.symm l).val then x l else y' l))| ≤
          expect (fun y' : Cube n =>
            |GrossLSICut.deriv i u (fun l : Fin n => if (τ.symm i).val ≤ (τ.symm l).val then x l else y' l)|) := by
        unfold GrossLSICut.expect
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      refine habs.trans ?_
      calc
        expect (fun y' : Cube n =>
              |GrossLSICut.deriv i u (fun l : Fin n => if (τ.symm i).val ≤ (τ.symm l).val then x l else y' l)|)
            ≤ expect (fun _ => sSup (Set.range (fun y => |GrossLSICut.deriv i u y|))) :=
              expect_mono fun y' => le_csSup hbdd_d ⟨_, rfl⟩
        _ = sSup (Set.range (fun y => |GrossLSICut.deriv i u y|)) := GrossLSICut.expect_const _
    rw [plackett_luce_hodge_eq_expect hw u i x]
    calc
      |∑ τ : Equiv.Perm (Fin n), plWeight w τ * martingaleFieldPerm τ u i x|
          ≤ ∑ τ : Equiv.Perm (Fin n), |plWeight w τ * martingaleFieldPerm τ u i x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ : Equiv.Perm (Fin n), plWeight w τ * |martingaleFieldPerm τ u i x| :=
            sum_congr rfl fun τ _ => by rw [abs_mul, abs_of_nonneg (plWeight_nonneg hw τ)]
      _ ≤ ∑ τ : Equiv.Perm (Fin n), plWeight w τ * sSup (Set.range (fun y => |GrossLSICut.deriv i u y|)) :=
            sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hperm_deriv τ) (plWeight_nonneg hw τ)
      _ = sSup (Set.range (fun y => |GrossLSICut.deriv i u y|)) := by
            rw [← sum_mul, sum_plWeight hw, one_mul]

/-! ## Axiom Verification (Parts I–III) -/
#print axioms Standalone.BourgainBrezisROFDuality.boxL2_exists_unique_residual
#print axioms Standalone.BourgainBrezisROFDuality.boxL2_universal_convex_opt
#print axioms Standalone.BourgainBrezisROFDuality.optBB_eq_dual_max
#print axioms Standalone.BourgainBrezisROFDuality.conjunction_gate_opt_formula
#print axioms Standalone.BourgainBrezisROFDuality.fourier_ball_opt_iff_full_FEI
#print axioms Standalone.BourgainBrezisROFDuality.orlicz_psi1_optBB_zero
#print axioms Standalone.BourgainBrezisROFDuality.fourier_l1_sharp_FEI
#print axioms Standalone.BourgainBrezisROFDuality.fourier_l1_sharp_full_FEI
#print axioms Standalone.BourgainBrezisROFDuality.plackett_luce_hodge_eq_expect
#print axioms Standalone.BourgainBrezisROFDuality.plackett_luce_hodge_bound

end Standalone.BourgainBrezisROFDuality
