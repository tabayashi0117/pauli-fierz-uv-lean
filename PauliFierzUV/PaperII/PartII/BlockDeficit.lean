import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PauliFierzUV.PaperII.PartII.LevelMargin

/-!
# Paper II, Section 11 and Appendix F: Block deficits, (T1)/(T2), and design constants

Paper II is arXiv:2610.34125. This module formalizes the deterministic analytic and
combinatorial lemmas of Section 11 (`sec:constructive`) and Appendix F (`app:core`):

* **Lemma 11.2** (`lem:AMGM`): the block AM–GM identity and its two lower bounds `(a)` and `(b)`.
* **Appendix F, Step c2**: the high-branch deficit `Δ^hi_Q`, its identity with ceiling loss
  `h_Q^2 / (2 u_b)`, and the matching lower bounds `(a)` and `(b)` for `η ≤ 3 + 2√3`.
* **Lemma 11.3** (`lem:avg`, algebraic core): extraction of `E₁[φ] ≤ (1 + 2 t_*) F[1]` and
  `avg_t ∑ Δ_Q ≤ 2 t_* F` under `ε₁ + E_loss / F ≤ t_* / 4`, `0 ≤ t_* ≤ 1`, together with
  dimensionless volume constants `C^(a)_Δ`, `C^(b)_Δ` (carrying the `R_*⁻³` conversion factor).
* **Lemma F.2** (`lem:T1T2`): core indicator properties `(T1)` (with strict `>`) and `(T2)` for
  any probability measure (e.g. the normalized core kernel), plus scale-invariance of `u_s / u'_s`.
* **Lemma 11.4** (`lem:levelw`): level-`κ` indicator lower bound `f_w = θ_w / (2 c_τ)`.
* **Condition `(L0)`** and **Lemma 11.5** (`lem:design`): feasibility of `(L0)` via the core-level
  constant `C_g`, existence of `L₀ > 0`, and perturbative stability as `(t_*, s / R_*, r_w) → (0, 0, 0)`.
-/

open MeasureTheory Set Filter Topology Real

namespace PauliFierzUV.PaperII

/-! ### Lemma 11.2 (`lem:AMGM`) and Appendix F Step c2 (high-branch deficit) -/

/-- The low-branch AM–GM deficit `(h / √(8u) - √(xu))²` of Paper II, Lemma 11.2. -/
noncomputable def lowDeficit (h u x : ℝ) : ℝ :=
  (h / Real.sqrt (8 * u) - Real.sqrt (x * u)) ^ 2

/-- **Paper II, Lemma 11.2** (`lem:AMGM`), identity:
`h²/(8u) + x u = h √(x/2) + (h/√(8u) - √(xu))²` for `u > 0`, `x ≥ 0`. -/
theorem amgm_identity {h u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    h ^ 2 / (8 * u) + x * u = h * Real.sqrt (x / 2) + lowDeficit h u x := by
  unfold lowDeficit
  have h8u : 0 < 8 * u := by positivity
  have hxu : 0 ≤ x * u := mul_nonneg hx hu.le
  have hsq1 : Real.sqrt (8 * u) ^ 2 = 8 * u := Real.sq_sqrt h8u.le
  have hsq2 : Real.sqrt (x * u) ^ 2 = x * u := Real.sq_sqrt hxu
  have hcross : 2 * (h / Real.sqrt (8 * u)) * Real.sqrt (x * u) = h * Real.sqrt (x / 2) := by
    have hsqrt8u : Real.sqrt (8 * u) = 2 * Real.sqrt 2 * Real.sqrt u := by
      have h1 : 8 * u = (4 * 2) * u := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    have hsqrtxu : Real.sqrt (x * u) = Real.sqrt x * Real.sqrt u := Real.sqrt_mul hx u
    have hsqrtx2 : Real.sqrt (x / 2) = Real.sqrt x / Real.sqrt 2 := Real.sqrt_div hx 2
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [hsqrt8u, hsqrtxu, hsqrtx2]
    field_simp [hsu, hs2]
  have hexp : (h / Real.sqrt (8 * u) - Real.sqrt (x * u)) ^ 2 =
      h ^ 2 / (Real.sqrt (8 * u)) ^ 2 - 2 * (h / Real.sqrt (8 * u)) * Real.sqrt (x * u) +
        Real.sqrt (x * u) ^ 2 := by ring
  rw [hexp, hsq1, hsq2, hcross]
  ring

lemma lowDeficit_nonneg (h u x : ℝ) : 0 ≤ lowDeficit h u x := sq_nonneg _

/-- **Paper II, Lemma 11.2(a)** (`lem:AMGM`):
if `0 < u ≤ u_s` and `0 ≤ x ≤ x_s / 4` where `x_s = h² / (8 u_s²)`, then
`lowDeficit h u x ≥ h² / (32 u_s)`. -/
theorem lowDeficit_lower_a {h u x u_s : ℝ} (hh : 0 ≤ h) (hu : 0 < u) (hu_le : u ≤ u_s)
    (_hx0 : 0 ≤ x) (hx_le : x ≤ h ^ 2 / (8 * u_s ^ 2) / 4) :
    h ^ 2 / (32 * u_s) ≤ lowDeficit h u x := by
  have hus : 0 < u_s := lt_of_lt_of_le hu hu_le
  have h1 : h / Real.sqrt (8 * u_s) ≤ h / Real.sqrt (8 * u) := by
    refine div_le_div_of_nonneg_left hh (Real.sqrt_pos.2 (by positivity)) ?_
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (x * u) ≤ h / (2 * Real.sqrt (8 * u_s)) := by
    have hxu : x * u ≤ (h / (2 * Real.sqrt (8 * u_s))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hmul : x * u ≤ (h ^ 2 / (8 * u_s ^ 2) / 4) * u_s :=
        mul_le_mul hx_le hu_le hu.le (by positivity)
      have heq : (h ^ 2 / (8 * u_s ^ 2) / 4) * u_s = h ^ 2 / (2 ^ 2 * (8 * u_s)) := by
        field_simp [hus.ne']
        ring
      linarith
    exact Real.sqrt_le_iff.2 ⟨by positivity, hxu⟩
  have hdiff : h / (2 * Real.sqrt (8 * u_s)) ≤ h / Real.sqrt (8 * u) - Real.sqrt (x * u) := by
    have hhalf : h / Real.sqrt (8 * u_s) - h / (2 * Real.sqrt (8 * u_s)) =
        h / (2 * Real.sqrt (8 * u_s)) := by
      have hs : Real.sqrt (8 * u_s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp [hs]
      ring
    linarith
  have hsq : (h / (2 * Real.sqrt (8 * u_s))) ^ 2 ≤ lowDeficit h u x :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hval : (h / (2 * Real.sqrt (8 * u_s))) ^ 2 = h ^ 2 / (32 * u_s) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  linarith

/-- **Paper II, Lemma 11.2(b)** (`lem:AMGM`):
if `0 < u_s ≤ u` and `x ≥ (1 + η) x_s` where `x_s = h² / (8 u_s²)` and `η ≥ 0`, then
`lowDeficit h u x ≥ (h² / (8 u_s)) (√(1 + η) - 1)²`. -/
theorem lowDeficit_lower_b {h u x u_s η : ℝ} (hh : 0 ≤ h) (hus : 0 < u_s) (hu_ge : u_s ≤ u)
    (hη : 0 ≤ η) (hx_ge : (1 + η) * (h ^ 2 / (8 * u_s ^ 2)) ≤ x) :
    h ^ 2 / (8 * u_s) * (Real.sqrt (1 + η) - 1) ^ 2 ≤ lowDeficit h u x := by
  have hu : 0 < u := lt_of_lt_of_le hus hu_ge
  have h1 : h / Real.sqrt (8 * u) ≤ h / Real.sqrt (8 * u_s) := by
    refine div_le_div_of_nonneg_left hh (Real.sqrt_pos.2 (by positivity)) ?_
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (1 + η) * (h / Real.sqrt (8 * u_s)) ≤ Real.sqrt (x * u) := by
    have hsq : (Real.sqrt (1 + η) * (h / Real.sqrt (8 * u_s))) ^ 2 ≤ x * u := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
      have h1η : 0 < 1 + η := by linarith
      have hx0 : 0 ≤ x := (mul_nonneg h1η.le (by positivity)).trans hx_ge
      have hmul : (1 + η) * (h ^ 2 / (8 * u_s ^ 2)) * u_s ≤ x * u :=
        mul_le_mul hx_ge hu_ge hus.le hx0
      have heq : (1 + η) * (h ^ 2 / (8 * u_s ^ 2)) * u_s =
          (1 + η) * (h ^ 2 / (8 * u_s)) := by
        field_simp [hus.ne']
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hdiff_nn : 0 ≤ (Real.sqrt (1 + η) - 1) * (h / Real.sqrt (8 * u_s)) := by
    have hge1 : 1 ≤ Real.sqrt (1 + η) := by
      nth_rewrite 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact mul_nonneg (sub_nonneg.2 hge1) (by positivity)
  have hdiff : (Real.sqrt (1 + η) - 1) * (h / Real.sqrt (8 * u_s)) ≤
      Real.sqrt (x * u) - h / Real.sqrt (8 * u) := by
    linarith
  have hsq : ((Real.sqrt (1 + η) - 1) * (h / Real.sqrt (8 * u_s))) ^ 2 ≤
      (Real.sqrt (x * u) - h / Real.sqrt (8 * u)) ^ 2 :=
    pow_le_pow_left₀ hdiff_nn hdiff 2
  have hsym : (Real.sqrt (x * u) - h / Real.sqrt (8 * u)) ^ 2 = lowDeficit h u x := by
    unfold lowDeficit; ring
  have hval : ((Real.sqrt (1 + η) - 1) * (h / Real.sqrt (8 * u_s))) ^ 2 =
      h ^ 2 / (8 * u_s) * (Real.sqrt (1 + η) - 1) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    ring
  linarith

/-- The high-branch deficit `Δ^hi_Q` of Paper II, Appendix F Step c2 (`appC_core.tex:45`). -/
noncomputable def highDeficit (h u u_b x : ℝ) : ℝ :=
  u_b * (Real.sqrt x - h / (2 * Real.sqrt 2 * u_b)) ^ 2 +
    3 * h ^ 2 / (8 * u_b) + h ^ 2 / (8 * u)

/-- **Paper II, Appendix F Step c2**: high-branch completing-the-square identity with ceiling loss
`h² / (2 u_b)`. -/
theorem highDeficit_identity {h u u_b x : ℝ} (hu : 0 < u) (hub : 0 < u_b) (hx : 0 ≤ x) :
    h ^ 2 / (8 * u) + x * u_b =
      h * Real.sqrt (x / 2) + highDeficit h u u_b x - h ^ 2 / (2 * u_b) := by
  unfold highDeficit
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsqrtx2 : Real.sqrt (x / 2) = Real.sqrt x / Real.sqrt 2 := Real.sqrt_div hx 2
  rw [hsqrtx2]
  have h1 : u_b * (Real.sqrt x - h / (2 * Real.sqrt 2 * u_b)) ^ 2 =
      u_b * Real.sqrt x ^ 2 - h * (Real.sqrt x / Real.sqrt 2) +
        h ^ 2 / (4 * Real.sqrt 2 ^ 2 * u_b) := by
    field_simp [hs2, hub.ne']
    ring
  rw [h1, hsqx, hsq2]
  field_simp [hu.ne', hub.ne']
  ring

lemma highDeficit_nonneg {h u u_b x : ℝ} (hu : 0 < u) (hub : 0 < u_b) :
    0 ≤ highDeficit h u u_b x := by
  unfold highDeficit
  positivity

/-- **Paper II, Appendix F Step c2, bound (a)**:
if `0 < u ≤ u_t` and `0 < u_b`, then `highDeficit h u u_b x ≥ h² / (32 u_t)`. -/
theorem highDeficit_lower_a {h u u_b x u_t : ℝ} (hu : 0 < u) (hub : 0 < u_b) (hu_le : u ≤ u_t) :
    h ^ 2 / (32 * u_t) ≤ highDeficit h u u_b x := by
  unfold highDeficit
  have h1 : 0 ≤ u_b * (Real.sqrt x - h / (2 * Real.sqrt 2 * u_b)) ^ 2 := by positivity
  have h2 : 0 ≤ 3 * h ^ 2 / (8 * u_b) := by positivity
  have h3 : h ^ 2 / (32 * u_t) ≤ h ^ 2 / (8 * u) :=
    div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
  linarith

/-- Auxiliary algebraic bound: for `0 ≤ η ≤ 3 + 2√3`, `(√(1 + η) - 1)² ≤ 3`. -/
lemma sqrt_one_add_sub_one_sq_le_three {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 3 + 2 * Real.sqrt 3) :
    (Real.sqrt (1 + η) - 1) ^ 2 ≤ 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle : 1 + η ≤ (1 + Real.sqrt 3) ^ 2 := by nlinarith
  have hsle : Real.sqrt (1 + η) ≤ 1 + Real.sqrt 3 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hle⟩
  have hsge : 1 ≤ Real.sqrt (1 + η) := by
    nth_rewrite 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsub : 0 ≤ Real.sqrt (1 + η) - 1 := sub_nonneg.2 hsge
  have hsub_le : Real.sqrt (1 + η) - 1 ≤ Real.sqrt 3 := by linarith
  calc
    (Real.sqrt (1 + η) - 1) ^ 2 ≤ Real.sqrt 3 ^ 2 := pow_le_pow_left₀ hsub hsub_le 2
    _ = 3 := hsq3

/-- **Paper II, Appendix F Step c2, bound (b)**:
if `0 ≤ η ≤ 3 + 2√3` and `x ≥ (1 + η) h² / (8 u_t²)`, then
`highDeficit h u u_b x ≥ (h² / (8 u_t)) (√(1 + η) - 1)²`. -/
theorem highDeficit_lower_b {h u u_b x u_t η : ℝ} (hh : 0 ≤ h) (hu : 0 < u) (hub : 0 < u_b)
    (hut : 0 < u_t) (hη0 : 0 ≤ η) (hη : η ≤ 3 + 2 * Real.sqrt 3)
    (hx_ge : (1 + η) * (h ^ 2 / (8 * u_t ^ 2)) ≤ x) :
    h ^ 2 / (8 * u_t) * (Real.sqrt (1 + η) - 1) ^ 2 ≤ highDeficit h u u_b x := by
  unfold highDeficit
  by_cases hcmp : u_t ≤ u_b
  · -- Branch `u_b ≥ u_t`: use the first (squared) term
    have h23 : 0 ≤ 3 * h ^ 2 / (8 * u_b) + h ^ 2 / (8 * u) := by positivity
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrtx : Real.sqrt (1 + η) * (h / (2 * Real.sqrt 2 * u_t)) ≤ Real.sqrt x := by
      have hsq : (Real.sqrt (1 + η) * (h / (2 * Real.sqrt 2 * u_t))) ^ 2 ≤ x := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by linarith)]
        have hden : (2 * Real.sqrt 2 * u_t) ^ 2 = 8 * u_t ^ 2 := by
          have : (2 * Real.sqrt 2 * u_t) ^ 2 = 4 * Real.sqrt 2 ^ 2 * u_t ^ 2 := by ring
          rw [this, hsq2]; ring
        rw [hden]
        exact hx_ge
      exact Real.le_sqrt_of_sq_le hsq
    have hsub_ub : h / (2 * Real.sqrt 2 * u_b) ≤ h / (2 * Real.sqrt 2 * u_t) :=
      div_le_div_of_nonneg_left hh (by positivity) (by nlinarith)
    have hge1 : 1 ≤ Real.sqrt (1 + η) := by
      nth_rewrite 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hdiff_nn : 0 ≤ (Real.sqrt (1 + η) - 1) * (h / (2 * Real.sqrt 2 * u_t)) :=
      mul_nonneg (sub_nonneg.2 hge1) (by positivity)
    have hdiff : (Real.sqrt (1 + η) - 1) * (h / (2 * Real.sqrt 2 * u_t)) ≤
        Real.sqrt x - h / (2 * Real.sqrt 2 * u_b) := by linarith
    have hsq := pow_le_pow_left₀ hdiff_nn hdiff 2
    have hterm1 : u_t * ((Real.sqrt (1 + η) - 1) * (h / (2 * Real.sqrt 2 * u_t))) ^ 2 ≤
        u_b * (Real.sqrt x - h / (2 * Real.sqrt 2 * u_b)) ^ 2 :=
      mul_le_mul hcmp hsq (sq_nonneg _) hub.le
    have hval : u_t * ((Real.sqrt (1 + η) - 1) * (h / (2 * Real.sqrt 2 * u_t))) ^ 2 =
        h ^ 2 / (8 * u_t) * (Real.sqrt (1 + η) - 1) ^ 2 := by
      rw [mul_pow, div_pow]
      have hden : (2 * Real.sqrt 2 * u_t) ^ 2 = 8 * u_t ^ 2 := by
        have : (2 * Real.sqrt 2 * u_t) ^ 2 = 4 * Real.sqrt 2 ^ 2 * u_t ^ 2 := by ring
        rw [this, hsq2]; ring
      rw [hden]
      field_simp [hut.ne']
    linarith
  · -- Branch `u_b < u_t`: use the second term `3 h² / (8 u_b)` and `(√(1 + η) - 1)² ≤ 3`
    have hlt : u_b < u_t := not_le.1 hcmp
    have hsq3 := sqrt_one_add_sub_one_sq_le_three hη0 hη
    have h1 : 0 ≤ u_b * (Real.sqrt x - h / (2 * Real.sqrt 2 * u_b)) ^ 2 := by positivity
    have h3 : 0 ≤ h ^ 2 / (8 * u) := by positivity
    have h2a : h ^ 2 / (8 * u_t) * (Real.sqrt (1 + η) - 1) ^ 2 ≤ 3 * h ^ 2 / (8 * u_t) := by
      have hmul := mul_le_mul_of_nonneg_left hsq3 (show 0 ≤ h ^ 2 / (8 * u_t) by positivity)
      have heq : h ^ 2 / (8 * u_t) * 3 = 3 * h ^ 2 / (8 * u_t) := by ring
      linarith
    have h2b : 3 * h ^ 2 / (8 * u_t) ≤ 3 * h ^ 2 / (8 * u_b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith

/-- Unified block deficit `Δ_Q` covering `x = 0`, the low branch `u ≤ u_b`, and the high branch
`u > u_b` (Paper II, Appendix F Step c1–c2). -/
noncomputable def blockDeficit (h u u_b x : ℝ) : ℝ :=
  if x = 0 then h ^ 2 / (8 * u)
  else if u ≤ u_b then lowDeficit h u x
  else highDeficit h u u_b x

lemma blockDeficit_nonneg {h u u_b x : ℝ} (hu : 0 < u) (hub : 0 < u_b) :
    0 ≤ blockDeficit h u u_b x := by
  unfold blockDeficit
  split_ifs
  · positivity
  · exact lowDeficit_nonneg h u x
  · exact highDeficit_nonneg hu hub

/-- Unified block identity for both branches and `x = 0`:
`h²/(8u) + x min(u, u_b) + (if x ≠ 0 ∧ u_b < u then h²/(2u_b) else 0) = h √(x/2) + Δ_Q`. -/
theorem blockDeficit_identity {h u u_b x : ℝ} (hu : 0 < u) (hub : 0 < u_b) (hx : 0 ≤ x) :
    h ^ 2 / (8 * u) + x * min u u_b + (if x ≠ 0 ∧ u_b < u then h ^ 2 / (2 * u_b) else 0) =
      h * Real.sqrt (x / 2) + blockDeficit h u u_b x := by
  unfold blockDeficit
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hle : u ≤ u_b
    · have hnot : ¬ (x ≠ 0 ∧ u_b < u) := fun hc => not_lt_of_ge hle hc.2
      simp only [hx0, ↓reduceIte, hle, hnot, min_eq_left hle, add_zero]
      exact amgm_identity hu hx
    · have hgt : u_b < u := not_le.1 hle
      simp only [hx0, ↓reduceIte, hle, hgt, ne_eq, not_false_eq_true, and_self, min_eq_right hgt.le]
      linarith [highDeficit_identity (h := h) hu hub hx]

theorem blockDeficit_lower_a {h u u_b x u_t : ℝ} (hh : 0 ≤ h) (hu : 0 < u) (hub : 0 < u_b)
    (hu_le : u ≤ u_t) (hx0 : 0 ≤ x) (hx_le : x ≤ h ^ 2 / (8 * u_t ^ 2) / 4) :
    h ^ 2 / (32 * u_t) ≤ blockDeficit h u u_b x := by
  unfold blockDeficit
  split_ifs
  · exact div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) (by linarith)
  · exact lowDeficit_lower_a hh hu hu_le hx0 hx_le
  · exact highDeficit_lower_a hu hub hu_le

theorem blockDeficit_lower_b {h u u_b x u_t η : ℝ} (hh : 0 ≤ h) (hut : 0 < u_t) (hu_ge : u_t ≤ u)
    (hub : 0 < u_b) (hη0 : 0 ≤ η) (hη : η ≤ 3 + 2 * Real.sqrt 3)
    (hx_ge : (1 + η) * (h ^ 2 / (8 * u_t ^ 2)) ≤ x) :
    h ^ 2 / (8 * u_t) * (Real.sqrt (1 + η) - 1) ^ 2 ≤ blockDeficit h u u_b x := by
  have hu : 0 < u := lt_of_lt_of_le hut hu_ge
  unfold blockDeficit
  split_ifs with hx0 hle
  · -- If `x = 0`, then `(1 + η) h² / (8 u_t²) ≤ 0`, forcing `h = 0`
    rw [hx0] at hx_ge
    have hsq0 : h ^ 2 ≤ 0 := by
      have h1η : 0 < 1 + η := by linarith
      have hpos : 0 < (1 + η) / (8 * u_t ^ 2) := by positivity
      have hrew : (1 + η) * (h ^ 2 / (8 * u_t ^ 2)) = h ^ 2 * ((1 + η) / (8 * u_t ^ 2)) := by ring
      rw [hrew] at hx_ge
      exact nonpos_of_mul_nonpos_left hx_ge hpos
    have hh0 : h = 0 := sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg h))
    simp [hh0]
  · exact lowDeficit_lower_b hh hut hu_ge hη0 hx_ge
  · exact highDeficit_lower_b hh hu hub hut hη0 hη hx_ge

/-! ### Lemma 11.3 (`lem:avg`): algebraic extraction and dimensionless volume constants -/

/-- Algebraic core of **Paper II, Lemma 11.3** (`lem:avg`):
from `(1 - ε₁) F (E₁ / F₁) + avgDelta - E_loss ≤ (1 + t_*) F`, `F₁ ≤ E₁`, `0 ≤ avgDelta`,
`0 ≤ E_loss`, `ε₁ + E_loss / F ≤ t_* / 4`, and `0 ≤ t_* ≤ 1`, deduce
`E₁ ≤ (1 + 2 t_*) F₁` and `avgDelta ≤ 2 t_* F`. -/
theorem averaged_deficit_algebra {F F1 E1 avgDelta ε1 E_loss t_star : ℝ}
    (hF : 0 < F) (hF1 : 0 < F1) (hE1 : F1 ≤ E1) (hΔ : 0 ≤ avgDelta)
    (hEloss : 0 ≤ E_loss) (ht0 : 0 ≤ t_star) (ht1 : t_star ≤ 1)
    (herr : ε1 + E_loss / F ≤ t_star / 4)
    (hJ : (1 - ε1) * F * (E1 / F1) + avgDelta - E_loss ≤ (1 + t_star) * F) :
    E1 ≤ (1 + 2 * t_star) * F1 ∧ avgDelta ≤ 2 * t_star * F := by
  have hε_le : ε1 ≤ t_star / 4 := by
    have : 0 ≤ E_loss / F := div_nonneg hEloss hF.le
    linarith
  have h1mε : 0 < 1 - ε1 := by linarith
  have hdiv : (1 - ε1) * (E1 / F1) + avgDelta / F - E_loss / F ≤ 1 + t_star := by
    have hrew : ((1 - ε1) * F * (E1 / F1) + avgDelta - E_loss) / F =
        (1 - ε1) * (E1 / F1) + avgDelta / F - E_loss / F := by
      field_simp [hF.ne']
    rw [← hrew, div_le_iff₀ hF]
    exact hJ
  have hE1_ratio : 1 ≤ E1 / F1 := (one_le_div hF1).2 hE1
  constructor
  · have h1 : (1 - ε1) * (E1 / F1) ≤ 1 + t_star + E_loss / F := by
      have : 0 ≤ avgDelta / F := div_nonneg hΔ hF.le
      linarith
    have h2 : 1 + t_star + E_loss / F ≤ (1 - ε1) * (1 + 2 * t_star) := by
      have hmul : 2 * t_star * ε1 ≤ t_star / 2 := by nlinarith
      nlinarith
    have h3 : E1 / F1 ≤ 1 + 2 * t_star :=
      le_of_mul_le_mul_left (h1.trans h2) h1mε
    rwa [div_le_iff₀ hF1] at h3
  · have h1 : avgDelta / F ≤ 1 + t_star + E_loss / F - (1 - ε1) * (E1 / F1) := by linarith
    have h2 : 1 - ε1 ≤ (1 - ε1) * (E1 / F1) :=
      le_mul_of_one_le_right h1mε.le hE1_ratio
    have h3 : avgDelta / F ≤ 2 * t_star := by linarith
    rwa [div_le_iff₀ hF] at h3

/-- Dimensionless volume constant `C^(b)_Δ = 2 F |Q| / (e'_b R_*³)` (in units of `R_*³`)
for Paper II, Lemma 11.3 (`lem:avg`). -/
noncomputable def cDeltaB (F volQ h u'_s R_star : ℝ) : ℝ :=
  2 * F * volQ / ((h ^ 2 / (8 * u'_s) * (Real.sqrt 2 - 1) ^ 2) * R_star ^ 3)

/-- Dimensionless volume constant `C^(a)_Δ = 64 F u_s |Q| / (h² R_*³)` (in units of `R_*³`)
for Paper II, Lemma 11.3 (`lem:avg`). -/
noncomputable def cDeltaA (F volQ h u_s R_star : ℝ) : ℝ :=
  64 * F * u_s * volQ / (h ^ 2 * R_star ^ 3)

/-! ### Lemma F.2 (`lem:T1T2`): core indicator properties (T1) and (T2) -/

/-- Lower block threshold `u'_s = |Q| sat_τ⁻¹((1 - ϑ')(1 - ϑ) g_s)` (Paper II, Appendix F). -/
noncomputable def coreThresholdLow (volQ τ ϑ ϑ' g_s : ℝ) : ℝ :=
  volQ * satInv τ ((1 - ϑ') * (1 - ϑ) * g_s)

/-- Upper block threshold `u_s = |Q| sat_τ⁻¹(g_s / (1 - f_+))` (Paper II, Appendix F). -/
noncomputable def coreThresholdHigh (volQ τ f_plus g_s : ℝ) : ℝ :=
  volQ * satInv τ (g_s / (1 - f_plus))

/-- Core fraction constant `p_d = ϑ'(1 - ϑ) g_s / τ` (Paper II, Lemma F.2). -/
noncomputable def corePd (ϑ ϑ' g_s τ : ℝ) : ℝ :=
  ϑ' * (1 - ϑ) * g_s / τ

/-- Lower bound `u'_s / |Q| ≥ (1 - ϑ')(1 - ϑ) g_s` (used in condition `(L0)`). -/
lemma coreThresholdLow_div_volQ_ge {volQ τ ϑ ϑ' g_s : ℝ} (hvol : 0 < volQ) (hτ : 0 < τ)
    (hlt : (1 - ϑ') * (1 - ϑ) * g_s < τ) :
    (1 - ϑ') * (1 - ϑ) * g_s ≤ coreThresholdLow volQ τ ϑ ϑ' g_s / volQ := by
  unfold coreThresholdLow
  rw [mul_div_cancel_left₀ _ hvol.ne']
  exact le_satInv hτ hlt

/-- **Paper II, Lemma F.2, scale-invariance of `u_s / u'_s`**:
with `τ = ρ_* g_s`, the ratio `u_s / u'_s` depends only on `ϑ, ϑ', f_+, ρ_*` (independent of
`g_s`, `|Q|`, and `ℓ`). -/
theorem coreThreshold_ratio_eq {volQ ρ_star ϑ ϑ' f_plus g_s : ℝ}
    (hvol : 0 < volQ) (hρ : 0 < ρ_star) (hg_s : 0 < g_s) :
    coreThresholdHigh volQ (ρ_star * g_s) f_plus g_s /
        coreThresholdLow volQ (ρ_star * g_s) ϑ ϑ' g_s =
      satInv 1 (1 / ((1 - f_plus) * ρ_star)) /
        satInv 1 ((1 - ϑ') * (1 - ϑ) / ρ_star) := by
  unfold coreThresholdHigh coreThresholdLow
  rw [satInv_scale (τ := ρ_star * g_s) (y := g_s / (1 - f_plus)),
    satInv_scale (τ := ρ_star * g_s) (y := (1 - ϑ') * (1 - ϑ) * g_s)]
  have h1 : g_s / (1 - f_plus) / (ρ_star * g_s) = 1 / ((1 - f_plus) * ρ_star) := by
    field_simp [hg_s.ne', hρ.ne']
  have h2 : (1 - ϑ') * (1 - ϑ) * g_s / (ρ_star * g_s) = (1 - ϑ') * (1 - ϑ) / ρ_star := by
    field_simp [hg_s.ne', hρ.ne']
  rw [h1, h2]
  field_simp [hvol.ne', hρ.ne', hg_s.ne']

/-- **Paper II, Lemma F.2, property (T1)** (`lem:T1T2`):
if `g_bar := ∫ sat_τ(u' / |Q|) dμ > (1 - ϑ) g_s` for a probability measure `μ`, then
`μ {u' > u'_s} > p_d = ϑ'(1 - ϑ) g_s / τ`. -/
theorem core_T1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {volQ τ ϑ ϑ' g_s : ℝ} (hvol : 0 < volQ) (hτ : 0 < τ) (hg_s : 0 < g_s)
    (_hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (_hϑ'0 : 0 < ϑ') (hϑ'1 : ϑ' < 1)
    (hx'_lt : (1 - ϑ') * (1 - ϑ) * g_s < τ)
    {u' : Ω → ℝ} (hu' : AEMeasurable u' μ) (hu'0 : ∀ᵐ ω ∂μ, 0 ≤ u' ω)
    (hg_gt : (1 - ϑ) * g_s < ∫ ω, sat τ (u' ω / volQ) ∂μ) :
    corePd ϑ ϑ' g_s τ < (μ {ω | coreThresholdLow volQ τ ϑ ϑ' g_s < u' ω}).toReal := by
  set x' : ℝ := (1 - ϑ') * (1 - ϑ) * g_s
  set u'_s : ℝ := coreThresholdLow volQ τ ϑ ϑ' g_s
  set v : Ω → ℝ := fun ω => max (hu'.mk u' ω) 0
  have hv_meas : Measurable v := hu'.measurable_mk.max measurable_const
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => le_max_right _ _
  have hv_ae : u' =ᵐ[μ] v := by
    filter_upwards [hu'.ae_eq_mk, hu'0] with ω hmk h0
    simp only [v, ← hmk, max_eq_left h0]
  have hint_eq : ∫ ω, sat τ (u' ω / volQ) ∂μ = ∫ ω, sat τ (v ω / volQ) ∂μ :=
    integral_congr_ae (hv_ae.mono fun ω hω => by simp [hω])
  have hmeas_eq : μ {ω | u'_s < u' ω} = μ {ω | u'_s < v ω} :=
    measure_congr (hv_ae.mono fun ω hω => by simp [hω])
  rw [hmeas_eq]
  rw [hint_eq] at hg_gt
  set E : Set Ω := {ω | u'_s < v ω}
  have hE_meas : MeasurableSet E := hv_meas measurableSet_Ioi
  have hint_sat : Integrable (fun ω => sat τ (v ω / volQ)) μ :=
    integrable_sat hτ (hv_meas.div_const volQ).aemeasurable
      (Eventually.of_forall fun ω => div_nonneg (hv0 ω) hvol.le)
  have hsplit : ∫ ω, sat τ (v ω / volQ) ∂μ =
      (∫ ω in E, sat τ (v ω / volQ) ∂μ) + (∫ ω in Eᶜ, sat τ (v ω / volQ) ∂μ) :=
    (integral_add_compl hE_meas hint_sat).symm
  have hE_le : ∫ ω in E, sat τ (v ω / volQ) ∂μ ≤ τ * (μ E).toReal := by
    have hconst : ∫ _ in E, τ ∂μ = τ * (μ E).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on hint_sat.integrableOn (integrableOn_const (measure_ne_top μ E))
      hE_meas fun ω _ => sat_le_tau hτ
  have hEc_le : ∫ ω in Eᶜ, sat τ (v ω / volQ) ∂μ ≤ x' * (μ Eᶜ).toReal := by
    have hconst : ∫ _ in Eᶜ, x' ∂μ = x' * (μ Eᶜ).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on hint_sat.integrableOn (integrableOn_const (measure_ne_top μ Eᶜ))
      hE_meas.compl fun ω hω => ?_
    have hvle : v ω ≤ u'_s := not_lt.1 hω
    have hdiv_le : v ω / volQ ≤ satInv τ x' := by
      rw [div_le_iff₀ hvol, mul_comm]
      exact hvle
    exact (sat_le_iff_le_satInv hτ hx'_lt).2 hdiv_le
  have hEc_le_one : (μ Eᶜ).toReal ≤ 1 := by
    have hle : μ Eᶜ ≤ μ univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hx'_nn : 0 ≤ x' := by
    have : 0 < 1 - ϑ' := sub_pos.2 hϑ'1
    have : 0 < 1 - ϑ := sub_pos.2 hϑ1
    positivity
  have htotal : ∫ ω, sat τ (v ω / volQ) ∂μ ≤ x' + τ * (μ E).toReal := by
    have : x' * (μ Eᶜ).toReal ≤ x' * 1 := mul_le_mul_of_nonneg_left hEc_le_one hx'_nn
    linarith
  have hstrict : (1 - ϑ) * g_s - x' < τ * (μ E).toReal := by linarith
  have hdiff : (1 - ϑ) * g_s - x' = ϑ' * (1 - ϑ) * g_s := by
    simp only [x']; ring
  rw [hdiff] at hstrict
  unfold corePd
  rw [div_lt_iff₀ hτ]
  linarith

/-- **Paper II, Lemma F.2, property (T2)** (`lem:T1T2`):
if `g_bar := ∫ sat_τ(u' / |Q|) dμ < g_s` for a probability measure `μ`, then
`μ {u' ≤ u_s} > f_+`. -/
theorem core_T2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {volQ τ f_plus g_s : ℝ} (hvol : 0 < volQ) (hτ : 0 < τ) (hg_s : 0 < g_s)
    (_hf0 : 0 < f_plus) (hf1 : f_plus < 1)
    (hx_lt : g_s / (1 - f_plus) < τ)
    {u' : Ω → ℝ} (hu' : AEMeasurable u' μ) (hu'0 : ∀ᵐ ω ∂μ, 0 ≤ u' ω)
    (hg_lt : ∫ ω, sat τ (u' ω / volQ) ∂μ < g_s) :
    f_plus < (μ {ω | u' ω ≤ coreThresholdHigh volQ τ f_plus g_s}).toReal := by
  set x'' : ℝ := g_s / (1 - f_plus)
  set u_s : ℝ := coreThresholdHigh volQ τ f_plus g_s
  set v : Ω → ℝ := fun ω => max (hu'.mk u' ω) 0
  have hv_meas : Measurable v := hu'.measurable_mk.max measurable_const
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => le_max_right _ _
  have hv_ae : u' =ᵐ[μ] v := by
    filter_upwards [hu'.ae_eq_mk, hu'0] with ω hmk h0
    simp only [v, ← hmk, max_eq_left h0]
  have hint_eq : ∫ ω, sat τ (u' ω / volQ) ∂μ = ∫ ω, sat τ (v ω / volQ) ∂μ :=
    integral_congr_ae (hv_ae.mono fun ω hω => by simp [hω])
  have hmeas_eq : μ {ω | u' ω ≤ u_s} = μ {ω | v ω ≤ u_s} :=
    measure_congr (hv_ae.mono fun ω hω => by simp [hω])
  rw [hmeas_eq]
  rw [hint_eq] at hg_lt
  set Dplus : Set Ω := {ω | v ω ≤ u_s}
  set F : Set Ω := {ω | u_s < v ω}
  have hF_meas : MeasurableSet F := hv_meas measurableSet_Ioi
  have hD_compl : Dplus = Fᶜ := by ext ω; simp [Dplus, F]
  have hint_sat : Integrable (fun ω => sat τ (v ω / volQ)) μ :=
    integrable_sat hτ (hv_meas.div_const volQ).aemeasurable
      (Eventually.of_forall fun ω => div_nonneg (hv0 ω) hvol.le)
  have h1mf : 0 < 1 - f_plus := sub_pos.2 hf1
  have hx''_pos : 0 < x'' := div_pos hg_s h1mf
  have hF_ge : x'' * (μ F).toReal ≤ ∫ ω in F, sat τ (v ω / volQ) ∂μ := by
    have hconst : ∫ _ in F, x'' ∂μ = x'' * (μ F).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ F))
      hint_sat.integrableOn hF_meas fun ω hω => ?_
    have hvgt : u_s < v ω := hω
    have hdiv_gt : satInv τ x'' < v ω / volQ := by
      rw [lt_div_iff₀ hvol]
      simpa only [u_s, coreThresholdHigh, mul_comm] using hvgt
    exact ((lt_sat_iff_satInv_lt hτ hx_lt).2 hdiv_gt).le
  have hF_le_tot : ∫ ω in F, sat τ (v ω / volQ) ∂μ ≤ ∫ ω, sat τ (v ω / volQ) ∂μ :=
    setIntegral_le_integral hint_sat
      (Eventually.of_forall fun ω => sat_nonneg hτ (div_nonneg (hv0 ω) hvol.le))
  have hF_strict : x'' * (μ F).toReal < g_s := by linarith
  have hF_lt : (μ F).toReal < 1 - f_plus := by
    have hrew : g_s = x'' * (1 - f_plus) := by
      simp only [x'']
      field_simp [h1mf.ne']
    rw [hrew] at hF_strict
    exact lt_of_mul_lt_mul_left hF_strict hx''_pos.le
  have hsum : (μ F).toReal + (μ Dplus).toReal = 1 := by
    rw [hD_compl, ← ENNReal.toReal_add (measure_ne_top μ F) (measure_ne_top μ Fᶜ),
      measure_add_measure_compl hF_meas, measure_univ, ENNReal.toReal_one]
  linarith

/-! ### Lemma 11.4 (`lem:levelw`): level-`κ` depression indicator -/

/-- **Paper II, Lemma 11.4** (`lem:levelw`):
if `u'_s / |Q| ≤ θ_w g_w / 2` and `∫ sat_{c_τ g_w}(u' / |Q|) dμ > θ_w g_w`, then
`μ {u' > u'_s} > f_w := θ_w / (2 c_τ)`. -/
theorem levelW_fraction_strict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {volQ g_w c_τ θ_w u'_s : ℝ} (hvol : 0 < volQ) (hg_w : 0 < g_w) (hc_τ : 0 < c_τ)
    (hθ_w : 0 < θ_w) (hu'_s : u'_s / volQ ≤ θ_w * g_w / 2)
    {u' : Ω → ℝ} (hu' : AEMeasurable u' μ) (hu'0 : ∀ᵐ ω ∂μ, 0 ≤ u' ω)
    (hg_gt : θ_w * g_w < ∫ ω, sat (c_τ * g_w) (u' ω / volQ) ∂μ) :
    θ_w / (2 * c_τ) < (μ {ω | u'_s < u' ω}).toReal := by
  set τ_w : ℝ := c_τ * g_w
  have hτ_w : 0 < τ_w := mul_pos hc_τ hg_w
  set v : Ω → ℝ := fun ω => max (hu'.mk u' ω) 0
  have hv_meas : Measurable v := hu'.measurable_mk.max measurable_const
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => le_max_right _ _
  have hv_ae : u' =ᵐ[μ] v := by
    filter_upwards [hu'.ae_eq_mk, hu'0] with ω hmk h0
    simp only [v, ← hmk, max_eq_left h0]
  have hint_eq : ∫ ω, sat τ_w (u' ω / volQ) ∂μ = ∫ ω, sat τ_w (v ω / volQ) ∂μ :=
    integral_congr_ae (hv_ae.mono fun ω hω => by simp [hω])
  have hmeas_eq : μ {ω | u'_s < u' ω} = μ {ω | u'_s < v ω} :=
    measure_congr (hv_ae.mono fun ω hω => by simp [hω])
  rw [hmeas_eq]
  rw [hint_eq] at hg_gt
  set E : Set Ω := {ω | u'_s < v ω}
  have hE_meas : MeasurableSet E := hv_meas measurableSet_Ioi
  have hint_sat : Integrable (fun ω => sat τ_w (v ω / volQ)) μ :=
    integrable_sat hτ_w (hv_meas.div_const volQ).aemeasurable
      (Eventually.of_forall fun ω => div_nonneg (hv0 ω) hvol.le)
  have hsplit : ∫ ω, sat τ_w (v ω / volQ) ∂μ =
      (∫ ω in E, sat τ_w (v ω / volQ) ∂μ) + (∫ ω in Eᶜ, sat τ_w (v ω / volQ) ∂μ) :=
    (integral_add_compl hE_meas hint_sat).symm
  have hE_le : ∫ ω in E, sat τ_w (v ω / volQ) ∂μ ≤ τ_w * (μ E).toReal := by
    have hconst : ∫ _ in E, τ_w ∂μ = τ_w * (μ E).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on hint_sat.integrableOn (integrableOn_const (measure_ne_top μ E))
      hE_meas fun ω _ => sat_le_tau hτ_w
  have hEc_le : ∫ ω in Eᶜ, sat τ_w (v ω / volQ) ∂μ ≤ (θ_w * g_w / 2) * (μ Eᶜ).toReal := by
    have hconst : ∫ _ in Eᶜ, (θ_w * g_w / 2) ∂μ = (θ_w * g_w / 2) * (μ Eᶜ).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on hint_sat.integrableOn (integrableOn_const (measure_ne_top μ Eᶜ))
      hE_meas.compl fun ω hω => ?_
    have hvle : v ω ≤ u'_s := not_lt.1 hω
    calc
      sat τ_w (v ω / volQ) ≤ v ω / volQ := sat_le_self hτ_w
      _ ≤ u'_s / volQ := div_le_div_of_nonneg_right hvle hvol.le
      _ ≤ θ_w * g_w / 2 := hu'_s
  have hEc_le_one : (μ Eᶜ).toReal ≤ 1 := by
    have hle : μ Eᶜ ≤ μ univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have htotal : ∫ ω, sat τ_w (v ω / volQ) ∂μ ≤ θ_w * g_w / 2 + τ_w * (μ E).toReal := by
    have : (θ_w * g_w / 2) * (μ Eᶜ).toReal ≤ (θ_w * g_w / 2) * 1 :=
      mul_le_mul_of_nonneg_left hEc_le_one (by positivity)
    linarith
  have hstrict : θ_w * g_w / 2 < τ_w * (μ E).toReal := by linarith
  have hdiv : θ_w / (2 * c_τ) = (θ_w * g_w / 2) / τ_w := by
    simp only [τ_w]
    field_simp [hc_τ.ne', hg_w.ne']
  rw [hdiv, div_lt_iff₀ hτ_w]
  linarith

/-! ### Condition `(L0)` and Lemma 11.5 (`lem:design`): choice of auxiliary constants -/

/-- Condition `(L0)` (`ā F[1] < 1/3` with `ā = 2 √(2 σ'_s)`) is equivalent to
`σ'_s < 1 / (72 F[1]²)`. -/
theorem L0_iff_sigma_prime {F1 σ'_s : ℝ} (hF1 : 0 < F1) (_hσ : 0 ≤ σ'_s) :
    2 * Real.sqrt (2 * σ'_s) * F1 < 1 / 3 ↔ σ'_s < 1 / (72 * F1 ^ 2) := by
  have h1 : 2 * Real.sqrt (2 * σ'_s) * F1 < 1 / 3 ↔ Real.sqrt (2 * σ'_s) < 1 / (6 * F1) := by
    constructor <;> intro h
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [lt_div_iff₀ (by positivity)] at h; linarith
  rw [h1, Real.sqrt_lt' (by positivity)]
  rw [div_pow, one_pow]
  constructor <;> intro h
  · rw [lt_div_iff₀ (by positivity)]
    have : (6 * F1) ^ 2 = 36 * F1 ^ 2 := by ring
    rw [this, lt_div_iff₀ (by positivity)] at h
    linarith
  · have : (6 * F1) ^ 2 = 36 * F1 ^ 2 := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h
    linarith

/-- Feasibility of `(L0)` via the core-level constant `C_g`:
if `0 ≤ σ'_s ≤ C_MF / C_g²`, then taking `C_g` sufficiently large guarantees `(L0)`. -/
theorem L0_of_large_coreConst {F1 C_MF : ℝ} (hF1 : 0 < F1) (hC : 0 ≤ C_MF) :
    ∃ C_g0 : ℝ, 0 < C_g0 ∧ ∀ C_g σ'_s : ℝ, C_g0 ≤ C_g → 0 ≤ σ'_s →
      σ'_s ≤ C_MF / C_g ^ 2 → 2 * Real.sqrt (2 * σ'_s) * F1 < 1 / 3 := by
  set C_g0 : ℝ := Real.sqrt (72 * F1 ^ 2 * C_MF + 1)
  have hC0_pos : 0 < C_g0 := Real.sqrt_pos.2 (by positivity)
  refine ⟨C_g0, hC0_pos, fun C_g σ'_s hCg hσ0 hσle => ?_⟩
  rw [L0_iff_sigma_prime hF1 hσ0]
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hC0_pos hCg
  have hsq : 72 * F1 ^ 2 * C_MF + 1 ≤ C_g ^ 2 := by
    calc
      72 * F1 ^ 2 * C_MF + 1 = C_g0 ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ C_g ^ 2 := pow_le_pow_left₀ hC0_pos.le hCg 2
  have hlt : C_MF / C_g ^ 2 < 1 / (72 * F1 ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact lt_of_le_of_lt hσle hlt

/-- Limit mass fraction `μ₀(L) = 1 - (L/π)² (2 F[1]) - F[1] ā` (Paper II, Section 11.3). -/
noncomputable def designMu0 (F1 a_bar L : ℝ) : ℝ :=
  1 - (L / Real.pi) ^ 2 * (2 * F1) - F1 * a_bar

/-- Limit core depression volume `V_d^(0)(L)` (Paper II, Section 11.3). -/
noncomputable def designVd0 (F1 S3 s1 a_bar c_b p_d L : ℝ) : ℝ :=
  (1 - c_b) ^ 3 * (designMu0 F1 a_bar L * S3 / (2 * F1)) ^ (3 / 2 : ℝ) -
    (L / Real.pi) ^ 2 * (2 * F1) / (s1 * p_d)

/-- Limit level-`κ` depression volume `V_d^(w,(0))(L)` (Paper II, Section 11.3). -/
noncomputable def designVdw0 (F1 S3 s1 a_bar f_w L : ℝ) : ℝ :=
  (designMu0 F1 a_bar L * S3 / (2 * F1)) ^ (3 / 2 : ℝ) -
    (L / Real.pi) ^ 2 * (2 * F1) / (s1 * f_w)

/-- Perturbed gradient upper bound `T̄ = 2 (1 + 2 t_*) F[1]`. -/
noncomputable def designTmax (F1 t_star : ℝ) : ℝ :=
  2 * (1 + 2 * t_star) * F1

/-- Perturbed high-density mass fraction `μ_hi`. -/
noncomputable def designMuHi (F1 a_bar L t_star : ℝ) : ℝ :=
  1 - ((L / Real.pi) ^ 2 + a_bar / 2) * designTmax F1 t_star

/-- Perturbed high-density volume `V_hi`. -/
noncomputable def designVHi (F1 S3 a_bar L t_star : ℝ) : ℝ :=
  (designMuHi F1 a_bar L t_star * S3 / designTmax F1 t_star) ^ (3 / 2 : ℝ)

/-- Perturbed bad-block volume `N_H`. -/
noncomputable def designNH (F1 s1 C_b L t_star : ℝ) : ℝ :=
  (L / Real.pi) ^ 2 * designTmax F1 t_star / s1 + C_b * t_star

/-- Perturbed core depression volume `V_d`. -/
noncomputable def designVd (F1 S3 s1 a_bar C_b p_d L t_star rb : ℝ) : ℝ :=
  (1 - 2 * rb / L) ^ 3 * designVHi F1 S3 a_bar L t_star -
    designNH F1 s1 C_b L t_star / p_d

/-- Perturbed level-`κ` depression volume `V_d^w`. -/
noncomputable def designVdw (F1 S3 s1 a_bar C_b f_w L t_star rw_ : ℝ) : ℝ :=
  (1 - 2 * rw_ / L) ^ 3 * designVHi F1 S3 a_bar L t_star -
    designNH F1 s1 C_b L t_star / f_w

/-- Perturbed far-depression volume `V_far`. -/
noncomputable def designVfar (C_a q_d t_star : ℝ) : ℝ :=
  C_a * t_star / q_d

/-- **Paper II, Lemma 11.5 (Part 1)** (`lem:design`):
assuming `(L0)` (`ā F[1] < 1/3`) and `(1 - c_b)³ ≥ 1/2`, there exists `L₀ > 0` such that
for all `0 < L ≤ L₀`, `V_♭ = ½ V_d^(0)(L) > 0`, `V_♭^w = ½ V_d^(w,(0))(L) > 0`, and
`μ₀(L) ≥ 1/2`. -/
theorem lem_design_L0 {F1 S3 s1 a_bar c_b p_d f_w : ℝ}
    (hF1 : 0 < F1) (hS3 : 0 < S3) (hs1 : 0 < s1)
    (hcb : (1 / 2 : ℝ) ≤ (1 - c_b) ^ 3) (hpd : 0 < p_d) (hfw : 0 < f_w)
    (hL0 : a_bar * F1 < 1 / 3) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ →
      0 < designVd0 F1 S3 s1 a_bar c_b p_d L / 2 ∧
      0 < designVdw0 F1 S3 s1 a_bar f_w L / 2 ∧
      (1 / 2 : ℝ) ≤ designMu0 F1 a_bar L := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set B : ℝ := (S3 / (4 * F1)) ^ (3 / 2 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  set A₁ : ℝ := Real.pi * Real.sqrt (1 / (12 * F1))
  set A₂ : ℝ := Real.pi * Real.sqrt (B * s1 * p_d / (8 * F1))
  set A₃ : ℝ := Real.pi * Real.sqrt (B * s1 * f_w / (4 * F1))
  set L₀ : ℝ := min A₁ (min A₂ A₃)
  have hA₁ : 0 < A₁ := mul_pos hpi (Real.sqrt_pos.2 (by positivity))
  have hA₂ : 0 < A₂ := mul_pos hpi (Real.sqrt_pos.2 (by positivity))
  have hA₃ : 0 < A₃ := mul_pos hpi (Real.sqrt_pos.2 (by positivity))
  have hL₀_pos : 0 < L₀ := lt_min hA₁ (lt_min hA₂ hA₃)
  refine ⟨L₀, hL₀_pos, fun L hLpos hLle => ?_⟩
  have hL1 : L ≤ A₁ := hLle.trans (min_le_left _ _)
  have hL2 : L ≤ A₂ := hLle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL3 : L ≤ A₃ := hLle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq1 : (L / Real.pi) ^ 2 ≤ 1 / (12 * F1) := by
    have hdiv : L / Real.pi ≤ Real.sqrt (1 / (12 * F1)) := by
      rw [div_le_iff₀ hpi, mul_comm]; exact hL1
    calc
      (L / Real.pi) ^ 2 ≤ Real.sqrt (1 / (12 * F1)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hLpos.le hpi.le) hdiv 2
      _ = 1 / (12 * F1) := Real.sq_sqrt (by positivity)
  have hmu0 : (1 / 2 : ℝ) ≤ designMu0 F1 a_bar L := by
    unfold designMu0
    have hterm : (L / Real.pi) ^ 2 * (2 * F1) ≤ 1 / 6 := by
      calc
        (L / Real.pi) ^ 2 * (2 * F1) ≤ 1 / (12 * F1) * (2 * F1) :=
          mul_le_mul_of_nonneg_right hsq1 (by positivity)
        _ = 1 / 6 := by field_simp [hF1.ne']; ring
    linarith
  have hrpow_ge : B ≤ (designMu0 F1 a_bar L * S3 / (2 * F1)) ^ (3 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have hmul : (1 / 2 : ℝ) * S3 / (2 * F1) ≤ designMu0 F1 a_bar L * S3 / (2 * F1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmu0 hS3.le) (by positivity)
    have heq : (1 / 2 : ℝ) * S3 / (2 * F1) = S3 / (4 * F1) := by ring
    linarith
  have hsq2 : (L / Real.pi) ^ 2 ≤ B * s1 * p_d / (8 * F1) := by
    have hdiv : L / Real.pi ≤ Real.sqrt (B * s1 * p_d / (8 * F1)) := by
      rw [div_le_iff₀ hpi, mul_comm]; exact hL2
    calc
      (L / Real.pi) ^ 2 ≤ Real.sqrt (B * s1 * p_d / (8 * F1)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hLpos.le hpi.le) hdiv 2
      _ = B * s1 * p_d / (8 * F1) := Real.sq_sqrt (by positivity)
  have hsq3 : (L / Real.pi) ^ 2 ≤ B * s1 * f_w / (4 * F1) := by
    have hdiv : L / Real.pi ≤ Real.sqrt (B * s1 * f_w / (4 * F1)) := by
      rw [div_le_iff₀ hpi, mul_comm]; exact hL3
    calc
      (L / Real.pi) ^ 2 ≤ Real.sqrt (B * s1 * f_w / (4 * F1)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hLpos.le hpi.le) hdiv 2
      _ = B * s1 * f_w / (4 * F1) := Real.sq_sqrt (by positivity)
  have hVd_pos : 0 < designVd0 F1 S3 s1 a_bar c_b p_d L := by
    unfold designVd0
    have h1 : B / 2 ≤ (1 - c_b) ^ 3 * (designMu0 F1 a_bar L * S3 / (2 * F1)) ^ (3 / 2 : ℝ) := by
      have := mul_le_mul hcb hrpow_ge hB.le (by linarith)
      linarith
    have h2 : (L / Real.pi) ^ 2 * (2 * F1) / (s1 * p_d) ≤ B / 4 := by
      calc
        (L / Real.pi) ^ 2 * (2 * F1) / (s1 * p_d)
            ≤ (B * s1 * p_d / (8 * F1)) * (2 * F1) / (s1 * p_d) := by gcongr
        _ = B / 4 := by field_simp [hF1.ne', hs1.ne', hpd.ne']; ring
    linarith
  have hVdw_pos : 0 < designVdw0 F1 S3 s1 a_bar f_w L := by
    unfold designVdw0
    have h2 : (L / Real.pi) ^ 2 * (2 * F1) / (s1 * f_w) ≤ B / 2 := by
      calc
        (L / Real.pi) ^ 2 * (2 * F1) / (s1 * f_w)
            ≤ (B * s1 * f_w / (4 * F1)) * (2 * F1) / (s1 * f_w) := by gcongr
        _ = B / 2 := by field_simp [hF1.ne', hs1.ne', hfw.ne']; ring
    linarith
  exact ⟨by linarith, by linarith, hmu0⟩

/-- **Paper II, Lemma 11.5 (Part 2)** (`lem:design`):
for any fixed `L > 0` satisfying `V_♭ > 0`, `V_♭^w > 0`, and `μ₀(L) ≥ 1/2`, there exist
`t_bar > 0` and `δ > 0` such that whenever `0 < t_* ≤ t_bar`, `0 ≤ sr ≤ δ`, `0 ≤ rw ≤ δ`,
with `rb = c_b L / 2 + √3 sr`, all five bounds of Lemma 11.5 hold:
`μ_hi > 0`, `V_d ≥ V_♭`, `V_d^w ≥ V_♭^w`, `V_far ≤ V_♭ / 8`, and `rb ≤ c_b L`. -/
theorem lem_design_perturb {F1 S3 s1 a_bar c_b p_d f_w q_d C_a C_b L : ℝ}
    (hF1 : 0 < F1) (_hS3 : 0 < S3) (_hs1 : 0 < s1) (hcb : 0 < c_b)
    (_hpd : 0 < p_d) (_hfw : 0 < f_w) (hqd : 0 < q_d) (hCa : 0 ≤ C_a) (hL : 0 < L)
    (hVd0 : 0 < designVd0 F1 S3 s1 a_bar c_b p_d L / 2)
    (hVdw0 : 0 < designVdw0 F1 S3 s1 a_bar f_w L / 2)
    (hmu0 : (1 / 2 : ℝ) ≤ designMu0 F1 a_bar L) :
    let V_flat := designVd0 F1 S3 s1 a_bar c_b p_d L / 2
    let Vw_flat := designVdw0 F1 S3 s1 a_bar f_w L / 2
    ∃ t_bar : ℝ, 0 < t_bar ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t_star sr rw_ : ℝ, 0 < t_star → t_star ≤ t_bar → 0 ≤ sr → sr ≤ δ → 0 ≤ rw_ → rw_ ≤ δ →
        let rb := c_b * L / 2 + Real.sqrt 3 * sr
        0 < designMuHi F1 a_bar L t_star ∧
        V_flat ≤ designVd F1 S3 s1 a_bar C_b p_d L t_star rb ∧
        Vw_flat ≤ designVdw F1 S3 s1 a_bar C_b f_w L t_star rw_ ∧
        designVfar C_a q_d t_star ≤ V_flat / 8 ∧
        rb ≤ c_b * L := by
  intro V_flat Vw_flat
  -- Check exact values at `(t_*, sr, rw_) = (0, 0, 0)`
  have hmuHi_zero : designMuHi F1 a_bar L 0 = designMu0 F1 a_bar L := by
    unfold designMuHi designTmax designMu0; ring
  have hTmax_zero : designTmax F1 0 = 2 * F1 := by unfold designTmax; ring
  have hVHi_zero : designVHi F1 S3 a_bar L 0 = (designMu0 F1 a_bar L * S3 / (2 * F1)) ^ (3 / 2 : ℝ) := by
    unfold designVHi; rw [hmuHi_zero, hTmax_zero]
  have hNH_zero : designNH F1 s1 C_b L 0 = (L / Real.pi) ^ 2 * (2 * F1) / s1 := by
    unfold designNH; rw [hTmax_zero]; ring
  have hVd_zero : designVd F1 S3 s1 a_bar C_b p_d L 0 (c_b * L / 2 + Real.sqrt 3 * 0) =
      designVd0 F1 S3 s1 a_bar c_b p_d L := by
    unfold designVd designVd0
    rw [hVHi_zero, hNH_zero]
    have h1 : 2 * (c_b * L / 2 + Real.sqrt 3 * 0) / L = c_b := by field_simp [hL.ne']; ring
    rw [h1]
    ring
  have hVdw_zero : designVdw F1 S3 s1 a_bar C_b f_w L 0 0 =
      designVdw0 F1 S3 s1 a_bar f_w L := by
    unfold designVdw designVdw0
    rw [hVHi_zero, hNH_zero]
    simp only [mul_zero, zero_div, sub_zero, one_pow, one_mul]
    ring
  -- Continuity at `0` in `t_*`, `(t_*, sr)`, `(t_*, rw_)`
  have hc_muHi : ContinuousAt (fun t : ℝ => designMuHi F1 a_bar L t) 0 := by
    unfold designMuHi designTmax; fun_prop
  have hc_Tmax : ContinuousAt (fun t : ℝ => designTmax F1 t) 0 := by
    unfold designTmax; fun_prop
  have hc_VHi : ContinuousAt (fun t : ℝ => designVHi F1 S3 a_bar L t) 0 := by
    unfold designVHi
    have hdiv : ContinuousAt (fun t : ℝ => designMuHi F1 a_bar L t * S3 / designTmax F1 t) 0 := by
      refine ContinuousAt.div (hc_muHi.mul continuousAt_const) hc_Tmax ?_
      rw [hTmax_zero]; positivity
    exact hdiv.rpow_const (Or.inr (by norm_num))
  have hc_NH : ContinuousAt (fun t : ℝ => designNH F1 s1 C_b L t) 0 := by
    unfold designNH designTmax; fun_prop
  have hc_VHi_fst : ContinuousAt (fun p : ℝ × ℝ => designVHi F1 S3 a_bar L p.1) (0, 0) :=
    ContinuousAt.comp (g := fun t => designVHi F1 S3 a_bar L t) (f := Prod.fst)
      hc_VHi (continuousAt_fst (p := ((0 : ℝ), (0 : ℝ))))
  have hc_NH_fst : ContinuousAt (fun p : ℝ × ℝ => designNH F1 s1 C_b L p.1) (0, 0) :=
    ContinuousAt.comp (g := fun t => designNH F1 s1 C_b L t) (f := Prod.fst)
      hc_NH (continuousAt_fst (p := ((0 : ℝ), (0 : ℝ))))
  have hc_Vd : ContinuousAt
      (fun p : ℝ × ℝ => designVd F1 S3 s1 a_bar C_b p_d L p.1 (c_b * L / 2 + Real.sqrt 3 * p.2))
      (0, 0) := by
    unfold designVd
    have hfac : ContinuousAt (fun p : ℝ × ℝ => (1 - 2 * (c_b * L / 2 + Real.sqrt 3 * p.2) / L) ^ 3)
        (0, 0) := by fun_prop
    exact (hfac.mul hc_VHi_fst).sub (hc_NH_fst.div_const p_d)
  have hc_Vdw : ContinuousAt
      (fun p : ℝ × ℝ => designVdw F1 S3 s1 a_bar C_b f_w L p.1 p.2) (0, 0) := by
    unfold designVdw
    have hfac : ContinuousAt (fun p : ℝ × ℝ => (1 - 2 * p.2 / L) ^ 3) (0, 0) := by fun_prop
    exact (hfac.mul hc_VHi_fst).sub (hc_NH_fst.div_const f_w)
  -- Extract metric neighborhoods around `0`
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < designMuHi F1 a_bar L t :=
    hc_muHi.eventually (Ioi_mem_nhds (by dsimp only; rw [hmuHi_zero]; linarith))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      V_flat < designVd F1 S3 s1 a_bar C_b p_d L p.1 (c_b * L / 2 + Real.sqrt 3 * p.2) :=
    hc_Vd.eventually (Ioi_mem_nhds (by
      dsimp only; rw [hVd_zero]; dsimp only [V_flat]; linarith))
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      Vw_flat < designVdw F1 S3 s1 a_bar C_b f_w L p.1 p.2 :=
    hc_Vdw.eventually (Ioi_mem_nhds (by
      dsimp only; rw [hVdw_zero]; dsimp only [Vw_flat]; linarith))
  rw [Metric.eventually_nhds_iff] at h1 h2 h3
  obtain ⟨ε₁, hε₁, h1'⟩ := h1
  obtain ⟨ε₂, hε₂, h2'⟩ := h2
  obtain ⟨ε₃, hε₃, h3'⟩ := h3
  set t_far : ℝ := V_flat * q_d / (8 * (C_a + 1))
  have ht_far_pos : 0 < t_far := by positivity
  set t_bar : ℝ := min (min (ε₁ / 2) (min (ε₂ / 2) (ε₃ / 2))) t_far
  set δ : ℝ := min (min (ε₂ / 2) (ε₃ / 2)) (c_b * L / (2 * Real.sqrt 3))
  have ht_bar_pos : 0 < t_bar := by
    refine lt_min (lt_min (half_pos hε₁) (lt_min (half_pos hε₂) (half_pos hε₃))) ht_far_pos
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (half_pos hε₂) (half_pos hε₃)) (by positivity)
  refine ⟨t_bar, ht_bar_pos, δ, hδ_pos, fun t_star sr rw_ ht0 ht_le hsr0 hsr_le hrw0 hrw_le => ?_⟩
  have ht_lt1 : dist t_star 0 < ε₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    have : t_star ≤ ε₁ / 2 := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have ht_lt2 : dist t_star 0 < ε₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    have : t_star ≤ ε₂ / 2 :=
      ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have ht_lt3 : dist t_star 0 < ε₃ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    have : t_star ≤ ε₃ / 2 :=
      ht_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hsr_lt2 : dist sr 0 < ε₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsr0]
    have : sr ≤ ε₂ / 2 := hsr_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hrw_lt3 : dist rw_ 0 < ε₃ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hrw0]
    have : rw_ ≤ ε₃ / 2 := hrw_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hp2 : dist (t_star, sr) (0, 0) < ε₂ := by
    rw [Prod.dist_eq]; exact max_lt ht_lt2 hsr_lt2
  have hp3 : dist (t_star, rw_) (0, 0) < ε₃ := by
    rw [Prod.dist_eq]; exact max_lt ht_lt3 hrw_lt3
  refine ⟨h1' ht_lt1, (h2' hp2).le, (h3' hp3).le, ?_, ?_⟩
  · unfold designVfar
    have ht_le_far : t_star ≤ t_far := ht_le.trans (min_le_right _ _)
    have hmul : C_a * t_star ≤ (C_a + 1) * t_far :=
      mul_le_mul (by linarith) ht_le_far ht0.le (by linarith)
    have hval : (C_a + 1) * t_far / q_d = V_flat / 8 := by
      simp only [t_far]
      field_simp [hqd.ne', (show C_a + 1 ≠ 0 by linarith)]
    calc
      C_a * t_star / q_d ≤ (C_a + 1) * t_far / q_d := div_le_div_of_nonneg_right hmul hqd.le
      _ = V_flat / 8 := hval
  · have hsr_cb : sr ≤ c_b * L / (2 * Real.sqrt 3) := hsr_le.trans (min_le_right _ _)
    have hmul : Real.sqrt 3 * sr ≤ c_b * L / 2 := by
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have := mul_le_mul_of_nonneg_left hsr_cb hs3.le
      have heq : Real.sqrt 3 * (c_b * L / (2 * Real.sqrt 3)) = c_b * L / 2 := by
        field_simp [hs3.ne']
      linarith
    linarith

/-- **Paper II, Lemma 11.5 (asymptotic form)** (`lem:design`):
when `sr(ℓ) = s(ℓ) / R_*(ℓ) → 0` and `rw(ℓ) → 0` as `ℓ → ∞` (non-negative), for every
`0 < t_* ≤ t_bar` there exists `ℓ₀` such that all five bounds hold for all `ℓ ≥ ℓ₀`. -/
theorem lem_design_asymptotic {F1 S3 s1 a_bar c_b p_d f_w q_d C_a C_b L : ℝ}
    (hF1 : 0 < F1) (hS3 : 0 < S3) (hs1 : 0 < s1) (hcb : 0 < c_b)
    (hpd : 0 < p_d) (hfw : 0 < f_w) (hqd : 0 < q_d) (hCa : 0 ≤ C_a) (hL : 0 < L)
    (hVd0 : 0 < designVd0 F1 S3 s1 a_bar c_b p_d L / 2)
    (hVdw0 : 0 < designVdw0 F1 S3 s1 a_bar f_w L / 2)
    (hmu0 : (1 / 2 : ℝ) ≤ designMu0 F1 a_bar L)
    {sr rw_ : ℝ → ℝ}
    (hsr_nn : ∀ᶠ ℓ in atTop, 0 ≤ sr ℓ) (hrw_nn : ∀ᶠ ℓ in atTop, 0 ≤ rw_ ℓ)
    (hsr_tend : Tendsto sr atTop (𝓝 0)) (hrw_tend : Tendsto rw_ atTop (𝓝 0)) :
    let V_flat := designVd0 F1 S3 s1 a_bar c_b p_d L / 2
    let Vw_flat := designVdw0 F1 S3 s1 a_bar f_w L / 2
    ∃ t_bar : ℝ, 0 < t_bar ∧ ∀ t_star : ℝ, 0 < t_star → t_star ≤ t_bar →
      ∃ ℓ₀ : ℝ, ∀ ℓ : ℝ, ℓ₀ ≤ ℓ →
        let rb := c_b * L / 2 + Real.sqrt 3 * sr ℓ
        0 < designMuHi F1 a_bar L t_star ∧
        V_flat ≤ designVd F1 S3 s1 a_bar C_b p_d L t_star rb ∧
        Vw_flat ≤ designVdw F1 S3 s1 a_bar C_b f_w L t_star (rw_ ℓ) ∧
        designVfar C_a q_d t_star ≤ V_flat / 8 ∧
        rb ≤ c_b * L := by
  intro V_flat Vw_flat
  obtain ⟨t_bar, ht_bar, δ, hδ, hpert⟩ :=
    lem_design_perturb (C_b := C_b) hF1 hS3 hs1 hcb hpd hfw hqd hCa hL hVd0 hVdw0 hmu0
  refine ⟨t_bar, ht_bar, fun t_star ht0 ht_le => ?_⟩
  have hev_sr : ∀ᶠ ℓ in atTop, sr ℓ ≤ δ :=
    (hsr_tend.eventually (Iio_mem_nhds hδ)).mono fun _ h => h.le
  have hev_rw : ∀ᶠ ℓ in atTop, rw_ ℓ ≤ δ :=
    (hrw_tend.eventually (Iio_mem_nhds hδ)).mono fun _ h => h.le
  have hall : ∀ᶠ ℓ in atTop, (0 ≤ sr ℓ ∧ sr ℓ ≤ δ) ∧ (0 ≤ rw_ ℓ ∧ rw_ ℓ ≤ δ) :=
    (hsr_nn.and hev_sr).and (hrw_nn.and hev_rw)
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 hall
  refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
  obtain ⟨⟨hs1', hs2'⟩, ⟨hr1', hr2'⟩⟩ := hℓ₀ ℓ hℓ
  exact hpert t_star (sr ℓ) (rw_ ℓ) ht0 ht_le hs1' hs2' hr1' hr2'

end PauliFierzUV.PaperII
