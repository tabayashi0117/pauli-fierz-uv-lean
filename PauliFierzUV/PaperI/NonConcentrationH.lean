import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Polynomials.LegendreMarkov
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.PaperI.NonConcentrationAlg

/-!
# Paper I, Theorem 7.3 (`thm:sup`) Step (iv) `(H)`: Polynomial Inverse Inequality

Paper I is arXiv:2610.34122. Given a 3D real polynomial `P : MvPolynomial (Fin 3) ℝ` of degree
`≤ n` in each variable on an open cube `Q = openCube c s` (`s > 0`) and a Neumann direction
`i : Fin 3`, we construct an explicit `C¹` Dirichlet-face cutoff `χ` of boundary width
`δ = s / (8 d_n²)` (`d_n = (n + 1)³`) using the cubic Hermite ramp `3 t² - 2 t³` on `[0, 1]`.

We prove:
1. `dirichletCutoff_contDiff`: `χ` is `C¹` on `Vec3`, satisfies `0 ≤ χ ≤ 1`, and vanishes together
   with its gradient on (and outside) the four Dirichlet faces `x_j ∈ {c_j ± s/2}` (`j ≠ i`).
2. `nonConc_step_iv_H_mass`: `∫_Q χ P² ≥ (1/2) ∫_Q P²` (using `reproducing_Linf_cube3`).
3. `nonConc_step_iv_H_energy`: `∑_k ∫_Q (∂_k (χ P))² ≤ ((τ_n + 8 d_n²) / s)² ∫_Q P²`
   (using `markov_L2_cube3`, `reproducing_Linf_cube3`, and the exact ramp energy `∫₀¹ (r')² = 6/5`,
   giving `(192/5) d_n⁴ / s² ≤ (8 d_n² / s)²`).
4. `nonConc_step_iv_H_variational`: for any quadratic form value `qInv` satisfying the Cauchy–Schwarz
   duality `(∫_Q P · (χ P))² ≤ qInv · (∑_k ∫_Q (∂_k (χ P))²)`,
   `(s / γ_n)² ∫_Q P² ≤ qInv`, where `γ_n = 2 (τ_n + 8 d_n²) = nonConcGamman n`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Interval

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Polynomials

section CubicHermiteRamp

/-- Smooth (`C¹`) cubic Hermite ramp on `[0, 1]`: `0` on `(-∞, 0]`, `3t² - 2t³` on `[0, 1]`,
`1` on `[1, ∞)`. -/
noncomputable def hermiteRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

/-- Continuous derivative of `hermiteRamp`: `6t(1 - t)` on `[0, 1]`, `0` elsewhere. -/
noncomputable def hermiteRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 6 * t * (1 - t) else 0

lemma hermiteRamp_of_le_zero {t : ℝ} (ht : t ≤ 0) : hermiteRamp t = 0 := by
  simp [hermiteRamp, ht]

lemma hermiteRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteRamp t = 1 := by
  by_cases h1 : t = 1
  · subst h1; norm_num [hermiteRamp]
  · have hgt : ¬ t ≤ 1 := not_le.2 (lt_of_le_of_ne ht (Ne.symm h1))
    have hgt0 : ¬ t ≤ 0 := by linarith
    simp [hermiteRamp, hgt0, hgt]

lemma hermiteRamp_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteRamp t = 3 * t ^ 2 - 2 * t ^ 3 := by
  by_cases hz : t = 0
  · subst hz; norm_num [hermiteRamp]
  · have hlt : ¬ t ≤ 0 := not_le.2 (lt_of_le_of_ne h0 (Ne.symm hz))
    simp [hermiteRamp, hlt, h1]

lemma hermiteRampDeriv_of_le_zero {t : ℝ} (ht : t ≤ 0) : hermiteRampDeriv t = 0 := by
  simp [hermiteRampDeriv, ht]

lemma hermiteRampDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteRampDeriv t = 0 := by
  by_cases h1 : t = 1
  · subst h1; norm_num [hermiteRampDeriv]
  · have hgt : ¬ t ≤ 1 := not_le.2 (lt_of_le_of_ne ht (Ne.symm h1))
    have hgt0 : ¬ t ≤ 0 := by linarith
    simp [hermiteRampDeriv, hgt0, hgt]

lemma hermiteRampDeriv_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteRampDeriv t = 6 * t * (1 - t) := by
  by_cases hz : t = 0
  · subst hz; norm_num [hermiteRampDeriv]
  · have hlt : ¬ t ≤ 0 := not_le.2 (lt_of_le_of_ne h0 (Ne.symm hz))
    simp [hermiteRampDeriv, hlt, h1]

lemma hermiteRamp_nonneg (t : ℝ) : 0 ≤ hermiteRamp t := by
  unfold hermiteRamp
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    have : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
    rw [this]; nlinarith [sq_nonneg t]
  · norm_num

lemma hermiteRamp_le_one (t : ℝ) : hermiteRamp t ≤ 1 := by
  unfold hermiteRamp
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    have : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    nlinarith [sq_nonneg (1 - t)]
  · norm_num

lemma continuous_hermiteRampDeriv : Continuous hermiteRampDeriv := by
  have hinner : Continuous fun t : ℝ => if t ≤ 1 then 6 * t * (1 - t) else 0 := by
    refine Continuous.if_le ?_ continuous_const continuous_id continuous_const ?_
    · exact (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    · intro x hx; rw [hx]; ring
  refine Continuous.if_le continuous_const hinner continuous_id continuous_const ?_
  intro x hx; rw [hx]; norm_num

lemma hasDerivAt_hermiteRamp (t : ℝ) : HasDerivAt hermiteRamp (hermiteRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : hermiteRamp =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with x hx
      exact hermiteRamp_of_le_zero (le_of_lt hx)
    rw [hermiteRampDeriv_of_le_zero ht0.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hermiteRampDeriv_of_le_zero le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ),
        ‖h⁻¹ • (hermiteRamp (0 + h) - hermiteRamp 0)‖ ≤ 3 * |h| + 2 * h ^ 2 := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h ⟨hlo, hhi⟩ hne
      have hne' : h ≠ 0 := hne
      rw [zero_add, hermiteRamp_of_le_zero le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hle : h ≤ 0
      · rw [hermiteRamp_of_le_zero hle, mul_zero, abs_zero]
        positivity
      · push Not at hle
        rw [hermiteRamp_of_mem_Icc hle.le hhi.le]
        have hEq : h⁻¹ * (3 * h ^ 2 - 2 * h ^ 3) = 3 * h - 2 * h ^ 2 := by
          field_simp [hne']
        rw [hEq]
        calc |3 * h - 2 * h ^ 2|
            ≤ |3 * h| + |2 * h ^ 2| := abs_sub _ _
          _ = 3 * |h| + 2 * h ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg h)]
    have hlim : Tendsto (fun h : ℝ => 3 * |h| + 2 * h ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      have hc : Continuous fun h : ℝ => 3 * |h| + 2 * h ^ 2 :=
        (continuous_const.mul continuous_abs).add (continuous_const.mul (continuous_id.pow 2))
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using h0
    exact squeeze_zero_norm' hbound hlim
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : hermiteRamp =ᶠ[nhds t] fun x => 3 * x ^ 2 - 2 * x ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with x ⟨hx0, hx1⟩
        exact hermiteRamp_of_mem_Icc hx0.le hx1.le
      rw [hermiteRampDeriv_of_mem_Icc ht0.le ht1.le]
      have hd : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * t * (1 - t)) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
        convert h1 using 1; ring
      exact hd.congr_of_eventuallyEq hev
    · rw [hermiteRampDeriv_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ),
          ‖h⁻¹ • (hermiteRamp (1 + h) - hermiteRamp 1)‖ ≤ 3 * |h| + 2 * h ^ 2 := by
        have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h ⟨hlo, hhi⟩ hne
        have hne' : h ≠ 0 := hne
        rw [hermiteRamp_of_one_le le_rfl, smul_eq_mul, Real.norm_eq_abs]
        by_cases hge : 0 ≤ h
        · rw [hermiteRamp_of_one_le (by linarith), sub_self, mul_zero, abs_zero]
          positivity
        · push Not at hge
          rw [hermiteRamp_of_mem_Icc (by linarith) (by linarith)]
          have hEq : h⁻¹ * (3 * (1 + h) ^ 2 - 2 * (1 + h) ^ 3 - 1) = -3 * h - 2 * h ^ 2 := by
            field_simp [hne']; ring
          rw [hEq]
          calc |-3 * h - 2 * h ^ 2|
              ≤ |-3 * h| + |2 * h ^ 2| := abs_sub _ _
            _ = 3 * |h| + 2 * h ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-3 : ℝ) < 0),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg h)]
                ring
      have hlim : Tendsto (fun h : ℝ => 3 * |h| + 2 * h ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
        have hc : Continuous fun h : ℝ => 3 * |h| + 2 * h ^ 2 :=
          (continuous_const.mul continuous_abs).add (continuous_const.mul (continuous_id.pow 2))
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using h0
      exact squeeze_zero_norm' hbound hlim
    · have hev : hermiteRamp =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with x hx
        exact hermiteRamp_of_one_le (le_of_lt hx)
      rw [hermiteRampDeriv_of_one_le ht1.le]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

lemma contDiff_hermiteRamp : ContDiff ℝ 1 hermiteRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_hermiteRamp t).differentiableAt, ?_⟩
  have heq : deriv hermiteRamp = hermiteRampDeriv := funext fun t => (hasDerivAt_hermiteRamp t).deriv
  rw [heq]
  exact continuous_hermiteRampDeriv

lemma integral_one_sub_hermiteRamp : ∫ t in (0 : ℝ)..1, (1 - hermiteRamp t) = 1 / 2 := by
  have hcongr : ∫ t in (0 : ℝ)..1, (1 - hermiteRamp t)
      = ∫ t in (0 : ℝ)..1, (1 - (3 * t ^ 2 - 2 * t ^ 3)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [hermiteRamp_of_mem_Icc ht.1 ht.2]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - x ^ 3 + x ^ 4 / 2) (1 - (3 * t ^ 2 - 2 * t ^ 3)) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).fun_sub (hasDerivAt_pow 3 t)).fun_add ((hasDerivAt_pow 4 t).div_const 2)
    convert h1 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 - (3 * t ^ 2 - 2 * t ^ 3)) volume 0 1 :=
    (continuous_const.sub ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul (continuous_id.pow 3)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

lemma integral_hermiteRampDeriv_sq : ∫ t in (0 : ℝ)..1, (hermiteRampDeriv t) ^ 2 = 6 / 5 := by
  have hcongr : ∫ t in (0 : ℝ)..1, (hermiteRampDeriv t) ^ 2
      = ∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [hermiteRampDeriv_of_mem_Icc ht.1 ht.2]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 12 * x ^ 3 - 18 * x ^ 4 + (36 / 5 : ℝ) * x ^ 5)
        ((6 * t * (1 - t)) ^ 2) t := by
    intro t _
    have h1 := (((hasDerivAt_pow 3 t).const_mul 12).sub ((hasDerivAt_pow 4 t).const_mul 18)).add
      ((hasDerivAt_pow 5 t).const_mul (36 / 5))
    convert h1 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ => (6 * t * (1 - t)) ^ 2) volume 0 1 :=
    (((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

end CubicHermiteRamp

section Bump1D

/-- 1D `C¹` bump on `[a, b]` of boundary ramp width `δ`: equals `0` outside `(a, b)` and `1`
on `[a + δ, b - δ]` whenever `0 < δ` and `2 δ ≤ b - a`. -/
noncomputable def bump1D (a b δ : ℝ) (t : ℝ) : ℝ :=
  hermiteRamp ((t - a) / δ) * hermiteRamp ((b - t) / δ)

/-- Explicit derivative of `bump1D a b δ`. -/
noncomputable def bump1DDeriv (a b δ : ℝ) (t : ℝ) : ℝ :=
  (hermiteRampDeriv ((t - a) / δ) / δ) * hermiteRamp ((b - t) / δ)
    - hermiteRamp ((t - a) / δ) * (hermiteRampDeriv ((b - t) / δ) / δ)

lemma bump1D_nonneg (a b δ t : ℝ) : 0 ≤ bump1D a b δ t :=
  mul_nonneg (hermiteRamp_nonneg _) (hermiteRamp_nonneg _)

lemma bump1D_le_one (a b δ t : ℝ) : bump1D a b δ t ≤ 1 := by
  have h1 := hermiteRamp_nonneg ((t - a) / δ)
  have h2 := hermiteRamp_le_one ((t - a) / δ)
  have h3 := hermiteRamp_nonneg ((b - t) / δ)
  have h4 := hermiteRamp_le_one ((b - t) / δ)
  unfold bump1D; nlinarith

lemma bump1D_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) : bump1D a b δ t = 0 := by
  unfold bump1D
  rw [hermiteRamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]

lemma bump1D_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) : bump1D a b δ t = 0 := by
  unfold bump1D
  have hle : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [hermiteRamp_of_le_zero hle, mul_zero]

lemma bump1DDeriv_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    bump1DDeriv a b δ t = 0 := by
  unfold bump1DDeriv
  have hle : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [hermiteRamp_of_le_zero hle, hermiteRampDeriv_of_le_zero hle]
  ring

lemma bump1DDeriv_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) :
    bump1DDeriv a b δ t = 0 := by
  unfold bump1DDeriv
  have hle : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [hermiteRamp_of_le_zero hle, hermiteRampDeriv_of_le_zero hle]
  ring

lemma hasDerivAt_bump1D (a b δ t : ℝ) :
    HasDerivAt (bump1D a b δ) (bump1DDeriv a b δ t) t := by
  have h1 : HasDerivAt (fun x => (x - a) / δ) (1 / δ) t := by
    have := ((hasDerivAt_id' t).sub_const a).div_const δ
    simpa using this
  have h2 : HasDerivAt (fun x => (b - x) / δ) (-1 / δ) t := by
    have := ((hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)).div_const δ
    convert this using 1; ring
  have hr1 : HasDerivAt (fun x => hermiteRamp ((x - a) / δ))
      (hermiteRampDeriv ((t - a) / δ) * (1 / δ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_hermiteRamp ((t - a) / δ)).comp t h1
  have hr2 : HasDerivAt (fun x => hermiteRamp ((b - x) / δ))
      (hermiteRampDeriv ((b - t) / δ) * (-1 / δ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_hermiteRamp ((b - t) / δ)).comp t h2
  have hmul : HasDerivAt (bump1D a b δ) _ t := hr1.fun_mul hr2
  convert hmul using 1
  unfold bump1DDeriv; ring

lemma contDiff_bump1D (a b δ : ℝ) : ContDiff ℝ 1 (bump1D a b δ) := by
  have h1 : ContDiff ℝ 1 fun t : ℝ => (t - a) / δ :=
    (contDiff_id.sub contDiff_const).div_const δ
  have h2 : ContDiff ℝ 1 fun t : ℝ => (b - t) / δ :=
    (contDiff_const.sub contDiff_id).div_const δ
  exact (contDiff_hermiteRamp.comp h1).mul (contDiff_hermiteRamp.comp h2)

lemma continuous_bump1DDeriv (a b δ : ℝ) : Continuous (bump1DDeriv a b δ) := by
  have h1 : Continuous fun t : ℝ => (t - a) / δ := (continuous_id.sub continuous_const).div_const δ
  have h2 : Continuous fun t : ℝ => (b - t) / δ := (continuous_const.sub continuous_id).div_const δ
  exact (((continuous_hermiteRampDeriv.comp h1).div_const δ).mul
    (contDiff_hermiteRamp.continuous.comp h2)).sub
    ((contDiff_hermiteRamp.continuous.comp h1).mul
      ((continuous_hermiteRampDeriv.comp h2).div_const δ))

/-- Exact 1D mass deficit integral: `∫_a^b (1 - bump1D a b δ t) dt = δ`. -/
lemma integral_one_sub_bump1D {a b δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) :
    ∫ t in a..b, (1 - bump1D a b δ t) = δ := by
  have hc : Continuous fun t : ℝ => 1 - bump1D a b δ t :=
    continuous_const.sub (contDiff_bump1D a b δ).continuous
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (a + δ))
    (hc.intervalIntegrable (μ := volume) (a + δ) (b - δ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (b - δ))
    (hc.intervalIntegrable (μ := volume) (b - δ) b)
  rw [← hsplit2, ← hsplit1]
  -- Left ramp `[a, a + δ]`: `b - t ≥ b - a - δ ≥ δ`, so `hermiteRamp ((b - t) / δ) = 1`.
  have hL : ∫ t in a..(a + δ), (1 - bump1D a b δ t) = δ / 2 := by
    have hcongr : ∫ t in a..(a + δ), (1 - bump1D a b δ t)
        = ∫ t in a..(a + δ), (1 - hermiteRamp ((t - a) / δ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ a + δ)] at ht
      rcases ht with ⟨ht1, ht2⟩
      have hge1 : 1 ≤ (b - t) / δ := (one_le_div hδ).2 (by linarith)
      simp [bump1D, hermiteRamp_of_one_le hge1]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_right (fun u => 1 - hermiteRamp (u / δ)) a
      (a := a) (b := a + δ)
    simp only [sub_self, add_sub_cancel_left] at hsub
    rw [hsub]
    have hdiv := intervalIntegral.integral_comp_div (fun u => 1 - hermiteRamp u) hδ.ne'
      (a := (0 : ℝ)) (b := δ)
    simp only [zero_div, div_self hδ.ne'] at hdiv
    rw [hdiv, smul_eq_mul, integral_one_sub_hermiteRamp]; ring
  -- Middle plateau `[a + δ, b - δ]`: integrand is `0`.
  have hM : ∫ t in (a + δ)..(b - δ), (1 - bump1D a b δ t) = 0 := by
    have hcongr : ∫ t in (a + δ)..(b - δ), (1 - bump1D a b δ t)
        = ∫ _ in (a + δ)..(b - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : a + δ ≤ b - δ)] at ht
      rcases ht with ⟨ht1, ht2⟩
      have h1 : 1 ≤ (t - a) / δ := (one_le_div hδ).2 (by linarith)
      have h2 : 1 ≤ (b - t) / δ := (one_le_div hδ).2 (by linarith)
      simp [bump1D, hermiteRamp_of_one_le h1, hermiteRamp_of_one_le h2]
    rw [hcongr, intervalIntegral.integral_zero]
  -- Right ramp `[b - δ, b]`: `t - a ≥ b - a - δ ≥ δ`, so `hermiteRamp ((t - a) / δ) = 1`.
  have hR : ∫ t in (b - δ)..b, (1 - bump1D a b δ t) = δ / 2 := by
    have hcongr : ∫ t in (b - δ)..b, (1 - bump1D a b δ t)
        = ∫ t in (b - δ)..b, (1 - hermiteRamp ((b - t) / δ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : b - δ ≤ b)] at ht
      rcases ht with ⟨ht1, ht2⟩
      have hge1 : 1 ≤ (t - a) / δ := (one_le_div hδ).2 (by linarith)
      simp [bump1D, hermiteRamp_of_one_le hge1]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => 1 - hermiteRamp (u / δ)) b
      (a := b - δ) (b := b)
    simp only [sub_self, sub_sub_cancel] at hsub
    rw [hsub]
    have hdiv := intervalIntegral.integral_comp_div (fun u => 1 - hermiteRamp u) hδ.ne'
      (a := (0 : ℝ)) (b := δ)
    simp only [zero_div, div_self hδ.ne'] at hdiv
    rw [hdiv, smul_eq_mul, integral_one_sub_hermiteRamp]; ring
  rw [hL, hM, hR]; ring

/-- Exact 1D ramp energy integral: `∫_a^b (bump1DDeriv a b δ t)² dt = 12 / (5 δ)`. -/
lemma integral_bump1DDeriv_sq {a b δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) :
    ∫ t in a..b, (bump1DDeriv a b δ t) ^ 2 = 12 / (5 * δ) := by
  have hc : Continuous fun t : ℝ => (bump1DDeriv a b δ t) ^ 2 :=
    (continuous_bump1DDeriv a b δ).pow 2
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (a + δ))
    (hc.intervalIntegrable (μ := volume) (a + δ) (b - δ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (b - δ))
    (hc.intervalIntegrable (μ := volume) (b - δ) b)
  rw [← hsplit2, ← hsplit1]
  -- Left ramp `[a, a + δ]`.
  have hL : ∫ t in a..(a + δ), (bump1DDeriv a b δ t) ^ 2 = 6 / (5 * δ) := by
    have hcongr : ∫ t in a..(a + δ), (bump1DDeriv a b δ t) ^ 2
        = ∫ t in a..(a + δ), (1 / δ ^ 2) * (hermiteRampDeriv ((t - a) / δ)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ a + δ)] at ht
      rcases ht with ⟨ht1, ht2⟩
      have hge1 : 1 ≤ (b - t) / δ := (one_le_div hδ).2 (by linarith)
      simp only [bump1DDeriv, hermiteRamp_of_one_le hge1, hermiteRampDeriv_of_one_le hge1]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_right (fun u => (hermiteRampDeriv (u / δ)) ^ 2) a
      (a := a) (b := a + δ)
    simp only [sub_self, add_sub_cancel_left] at hsub
    rw [hsub]
    have hdiv := intervalIntegral.integral_comp_div (fun u => (hermiteRampDeriv u) ^ 2) hδ.ne'
      (a := (0 : ℝ)) (b := δ)
    simp only [zero_div, div_self hδ.ne'] at hdiv
    rw [hdiv, smul_eq_mul, integral_hermiteRampDeriv_sq]
    field_simp
  -- Middle plateau `[a + δ, b - δ]`.
  have hM : ∫ t in (a + δ)..(b - δ), (bump1DDeriv a b δ t) ^ 2 = 0 := by
    have hcongr : ∫ t in (a + δ)..(b - δ), (bump1DDeriv a b δ t) ^ 2
        = ∫ _ in (a + δ)..(b - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : a + δ ≤ b - δ)] at ht
      rcases ht with ⟨ht1, ht2⟩
      have h1 : 1 ≤ (t - a) / δ := (one_le_div hδ).2 (by linarith)
      have h2 : 1 ≤ (b - t) / δ := (one_le_div hδ).2 (by linarith)
      simp [bump1DDeriv, hermiteRampDeriv_of_one_le h1, hermiteRampDeriv_of_one_le h2]
    rw [hcongr, intervalIntegral.integral_zero]
  -- Right ramp `[b - δ, b]`.
  have hR : ∫ t in (b - δ)..b, (bump1DDeriv a b δ t) ^ 2 = 6 / (5 * δ) := by
    have hcongr : ∫ t in (b - δ)..b, (bump1DDeriv a b δ t) ^ 2
        = ∫ t in (b - δ)..b, (1 / δ ^ 2) * (hermiteRampDeriv ((b - t) / δ)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : b - δ ≤ b)] at ht
      rcases ht with ⟨ht1, ht2⟩
      have hge1 : 1 ≤ (t - a) / δ := (one_le_div hδ).2 (by linarith)
      simp only [bump1DDeriv, hermiteRamp_of_one_le hge1, hermiteRampDeriv_of_one_le hge1]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => (hermiteRampDeriv (u / δ)) ^ 2) b
      (a := b - δ) (b := b)
    simp only [sub_self, sub_sub_cancel] at hsub
    rw [hsub]
    have hdiv := intervalIntegral.integral_comp_div (fun u => (hermiteRampDeriv u) ^ 2) hδ.ne'
      (a := (0 : ℝ)) (b := δ)
    simp only [zero_div, div_self hδ.ne'] at hdiv
    rw [hdiv, smul_eq_mul, integral_hermiteRampDeriv_sq]
    field_simp
  rw [hL, hM, hR]; ring

end Bump1D

section CubeIntegrationAndPolyDeriv

/-- Evaluation of a 3-variable real polynomial on `Vec3`. -/
noncomputable def evalPoly3 (P : MvPolynomial (Fin 3) ℝ) (x : Vec3) : ℝ :=
  MvPolynomial.eval (WithLp.ofLp x) P

lemma contDiff_evalPoly3 (P : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ 1 (evalPoly3 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : evalPoly3 (MvPolynomial.C a) = fun _ => a := by funext x; simp [evalPoly3]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : evalPoly3 (p + q) = fun x => evalPoly3 p x + evalPoly3 q x := by
      funext x; simp [evalPoly3]
    rw [this]; exact hp.add hq
  | mul_X p j hp =>
    have : evalPoly3 (p * MvPolynomial.X j) = fun x => evalPoly3 p x * (EuclideanSpace.proj (𝕜 := ℝ) j x) := by
      funext x; simp [evalPoly3]
    rw [this]; exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

lemma fderiv_evalPoly3_stdBasis (P : MvPolynomial (Fin 3) ℝ) (x : Vec3) (k : Fin 3) :
    fderiv ℝ (evalPoly3 P) x (stdBasis k) = evalPoly3 (MvPolynomial.pderiv k P) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : evalPoly3 (MvPolynomial.C a) = fun _ => a := by funext y; simp [evalPoly3]
    rw [h1, fderiv_const_apply, MvPolynomial.pderiv_C]
    simp [evalPoly3]
  | add p q hp hq =>
    have h1 : evalPoly3 (p + q) = fun y => evalPoly3 p y + evalPoly3 q y := by
      funext y; simp [evalPoly3]
    rw [h1]
    have hdp := ((contDiff_evalPoly3 p).differentiable (by norm_num) x).hasFDerivAt
    have hdq := ((contDiff_evalPoly3 q).differentiable (by norm_num) x).hasFDerivAt
    rw [(hdp.fun_add hdq).fderiv, add_apply, hp, hq]
    simp [evalPoly3]
  | mul_X p j hp =>
    have h1 : evalPoly3 (p * MvPolynomial.X j) = fun y => evalPoly3 p y * (EuclideanSpace.proj (𝕜 := ℝ) j y) := by
      funext y; simp [evalPoly3]
    rw [h1]
    have hdp := ((contDiff_evalPoly3 p).differentiable (by norm_num) x).hasFDerivAt
    have hdj : HasFDerivAt (fun y : Vec3 => EuclideanSpace.proj (𝕜 := ℝ) j y)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    rw [(hdp.fun_mul hdj).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp, PiLp.proj_apply, stdBasis_apply]
    simp only [evalPoly3, MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.pderiv_X,
      MvPolynomial.eval_X, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, map_one, mul_one]; ring
    · simp [hjk, mul_comm]

/-- Fubini integration of a 1-coordinate function over `openCube c s`:
`∫ x in openCube c s, g (x j) = s² ∫_{c j - s/2}^{c j + s/2} g(t) dt`. -/
lemma setIntegral_openCube_coord (c : Vec3) {s : ℝ} (hs : 0 < s) (j : Fin 3) (g : ℝ → ℝ) :
    ∫ x in openCube c s, g (x j) = s ^ 2 * ∫ t in (c j - s / 2)..(c j + s / 2), g t := by
  let a : Fin 3 → ℝ := fun k => c k - s / 2
  let b : Fin 3 → ℝ := fun k => c k + s / 2
  have hab : ∀ k : Fin 3, a k < b k := fun k => by simp only [a, b]; linarith
  have hba : ∀ k : Fin 3, b k - a k = s := fun k => by simp only [a, b]; ring
  let B : Set (Fin 3 → ℝ) := Set.univ.pi fun k => Set.Ioo (a k) (b k)
  have htrans : ∫ x in openCube c s, g (x j) = ∫ y in B, g (y j) := by
    rw [openCube, openCubeD, openBox_eq_preimage_pi]
    exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).measurableEmbedding (fun y => g (y j)) B
  rw [htrans]
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have he_mp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  let Ij : Set ℝ := Set.Ioo (a j) (b j)
  let B2 : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun k => Set.Ioo (a (j.succAbove k)) (b (j.succAbove k))
  have hpre : e ⁻¹' (Ij ×ˢ B2) = B := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Ij, B2, B, Set.mem_univ_pi, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = j
      · subst hk; exact h1
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
        exact h2 r
    · intro h
      exact ⟨h j, fun r => h (j.succAbove r)⟩
  have hcomp : ∫ y in B, g (y j) = ∫ p in Ij ×ˢ B2, g p.1 * (1 : ℝ) := by
    rw [← hpre]
    have hfn : (fun y : Fin 3 → ℝ => g (y j)) = fun y => g (e y).1 * (1 : ℝ) := by
      ext y; simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    rw [hfn]
    exact he_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin 2 → ℝ) => g p.1 * (1 : ℝ)) (Ij ×ˢ B2)
  rw [hcomp, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := g) (g := fun _ : Fin 2 → ℝ => (1 : ℝ))]
  have hB2_vol : ∫ _ in B2, (1 : ℝ) = s ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hvol : volume B2 = ENNReal.ofReal (s ^ 2) := by
      change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) B2 = _
      rw [Measure.pi_pi]
      simp only [Fin.prod_univ_two, Real.volume_Ioo, hba]
      rw [← ENNReal.ofReal_mul hs.le, sq]
    rw [hvol, ENNReal.toReal_ofReal (sq_nonneg s)]
  rw [hB2_vol, mul_comm, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab j).le]

/-- Elementary Minkowski inequality for 3-component integrals:
`∑ k, ∫_Q (u_k + v_k)² ≤ (√(∑ k, ∫_Q u_k²) + √(∑ k, ∫_Q v_k²))²`. -/
private lemma sum_integral_add_sq_le {Q : Set Vec3} {u v : Fin 3 → Vec3 → ℝ}
    (hu : ∀ k, Continuous (u k)) (hv : ∀ k, Continuous (v k))
    (hQ_sub : ∃ K : Set Vec3, IsCompact K ∧ Q ⊆ K) :
    ∑ k : Fin 3, ∫ x in Q, (u k x + v k x) ^ 2
      ≤ (Real.sqrt (∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2)
          + Real.sqrt (∑ k : Fin 3, ∫ x in Q, (v k x) ^ 2)) ^ 2 := by
  obtain ⟨K, hK, hQK⟩ := hQ_sub
  have hint_u : ∀ k, IntegrableOn (fun x => (u k x) ^ 2) Q volume := fun k =>
    (((hu k).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
  have hint_v : ∀ k, IntegrableOn (fun x => (v k x) ^ 2) Q volume := fun k =>
    (((hv k).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
  have hint_uv : ∀ k, IntegrableOn (fun x => (u k x + v k x) ^ 2) Q volume := fun k =>
    ((((hu k).add (hv k)).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
  set S : ℝ := ∑ k : Fin 3, ∫ x in Q, (u k x + v k x) ^ 2
  set A2 : ℝ := ∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2
  set B2 : ℝ := ∑ k : Fin 3, ∫ x in Q, (v k x) ^ 2
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  have halpha : ∀ α : ℝ, 0 < α → S ≤ (1 + α) * A2 + (1 + α⁻¹) * B2 := by
    intro α hα
    have hcomp : ∀ k : Fin 3,
        ∫ x in Q, (u k x + v k x) ^ 2
          ≤ (1 + α) * (∫ x in Q, (u k x) ^ 2) + (1 + α⁻¹) * (∫ x in Q, (v k x) ^ 2) := by
      intro k
      calc ∫ x in Q, (u k x + v k x) ^ 2
          ≤ ∫ x in Q, ((1 + α) * (u k x) ^ 2 + (1 + α⁻¹) * (v k x) ^ 2) := by
            refine setIntegral_mono (hint_uv k)
              (((hint_u k).const_mul (1 + α)).add ((hint_v k).const_mul (1 + α⁻¹))) fun x => ?_
            have hsq : 0 ≤ (Real.sqrt α * u k x - (Real.sqrt α)⁻¹ * v k x) ^ 2 := sq_nonneg _
            have hmul : (Real.sqrt α * u k x - (Real.sqrt α)⁻¹ * v k x) ^ 2
                = α * (u k x) ^ 2 - 2 * u k x * v k x + α⁻¹ * (v k x) ^ 2 := by
              rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hα.le]
              have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
              have hcr : 2 * (Real.sqrt α * u k x) * ((Real.sqrt α)⁻¹ * v k x)
                  = 2 * u k x * v k x := by field_simp
              linarith
            nlinarith
        _ = (1 + α) * (∫ x in Q, (u k x) ^ 2) + (1 + α⁻¹) * (∫ x in Q, (v k x) ^ 2) := by
            rw [integral_add ((hint_u k).const_mul _) ((hint_v k).const_mul _),
              integral_const_mul, integral_const_mul]
    calc S = ∑ k : Fin 3, ∫ x in Q, (u k x + v k x) ^ 2 := rfl
      _ ≤ ∑ k : Fin 3, ((1 + α) * (∫ x in Q, (u k x) ^ 2)
            + (1 + α⁻¹) * (∫ x in Q, (v k x) ^ 2)) := Finset.sum_le_sum fun k _ => hcomp k
      _ = (1 + α) * A2 + (1 + α⁻¹) * B2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set A : ℝ := Real.sqrt A2
  set B : ℝ := Real.sqrt B2
  have hAsq : A ^ 2 = A2 := Real.sq_sqrt hA2_nn
  have hBsq : B ^ 2 = B2 := Real.sq_sqrt hB2_nn
  by_cases hA0 : A = 0
  · have hA20 : A2 = 0 := by rw [← hAsq, hA0]; norm_num
    have hstep : ∀ m : ℕ, S ≤ (1 + 1 / ((m : ℝ) + 1)) * B2 := fun m => by
      have h := halpha ((m : ℝ) + 1) (by positivity)
      rw [hA20, mul_zero, zero_add] at h
      simpa [one_div] using h
    have htend : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) * B2) atTop (nhds B2) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add h0).mul_const B2
      rwa [add_zero, one_mul] at h1
    have hle : S ≤ B2 := ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
    rw [hA0, zero_add, hBsq]; exact hle
  · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
    by_cases hB0 : B = 0
    · have hB20 : B2 = 0 := by rw [← hBsq, hB0]; norm_num
      have hstep : ∀ m : ℕ, S ≤ (1 + 1 / ((m : ℝ) + 1)) * A2 := fun m => by
        have h := halpha (1 / ((m : ℝ) + 1)) (by positivity)
        rw [hB20, mul_zero, add_zero] at h
        exact h
      have htend : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) * A2) atTop (nhds A2) := by
        have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add h0).mul_const A2
        rwa [add_zero, one_mul] at h1
      have hle : S ≤ A2 := ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
      rw [hB0, add_zero, hAsq]; exact hle
    · have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
      have h := halpha (B / A) (div_pos hBpos hApos)
      have heq : (1 + B / A) * A2 + (1 + (B / A)⁻¹) * B2 = (A + B) ^ 2 := by
        rw [← hAsq, ← hBsq]; field_simp [hApos.ne', hBpos.ne']; ring
      linarith

end CubeIntegrationAndPolyDeriv

section DirichletCutoffAndStepIV

/-- 3D `C¹` Dirichlet-face cutoff for Neumann direction `i : Fin 3` on `openCube c s` with
boundary ramp width `δ`: product of `bump1D` in the two transverse coordinates `i + 1, i + 2`. -/
noncomputable def dirichletCutoff (c : Vec3) (s : ℝ) (i : Fin 3) (δ : ℝ) (x : Vec3) : ℝ :=
  bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
    * bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))

lemma dirichletCutoff_nonneg (c : Vec3) (s : ℝ) (i : Fin 3) (δ : ℝ) (x : Vec3) :
    0 ≤ dirichletCutoff c s i δ x :=
  mul_nonneg (bump1D_nonneg _ _ _ _) (bump1D_nonneg _ _ _ _)

lemma dirichletCutoff_le_one (c : Vec3) (s : ℝ) (i : Fin 3) (δ : ℝ) (x : Vec3) :
    dirichletCutoff c s i δ x ≤ 1 := by
  have h1 := bump1D_nonneg (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
  have h2 := bump1D_le_one (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
  have h3 := bump1D_nonneg (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
  have h4 := bump1D_le_one (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
  unfold dirichletCutoff; nlinarith

lemma dirichletCutoff_contDiff (c : Vec3) (s : ℝ) (i : Fin 3) (δ : ℝ) :
    ContDiff ℝ 1 (dirichletCutoff c s i δ) :=
  ((contDiff_bump1D _ _ δ).comp (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff).mul
    ((contDiff_bump1D _ _ δ).comp (EuclideanSpace.proj (𝕜 := ℝ) (i + 2)).contDiff)

lemma fderiv_dirichletCutoff_stdBasis (c : Vec3) (s : ℝ) (i : Fin 3) (δ : ℝ) (x : Vec3) (k : Fin 3) :
    fderiv ℝ (dirichletCutoff c s i δ) x (stdBasis k)
      = (if k = i + 1 then
            bump1DDeriv (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
              * bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
          else 0)
        + (if k = i + 2 then
            bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
              * bump1DDeriv (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
          else 0) := by
  have hd1 : HasFDerivAt
      (fun y : Vec3 => bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (y (i + 1)))
      ((bump1DDeriv (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))) •
        EuclideanSpace.proj (𝕜 := ℝ) (i + 1)) x := by
    have h := (hasDerivAt_bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))).comp_hasFDerivAt
      x (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).hasFDerivAt
    simpa [Function.comp_def] using h
  have hd2 : HasFDerivAt
      (fun y : Vec3 => bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (y (i + 2)))
      ((bump1DDeriv (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))) •
        EuclideanSpace.proj (𝕜 := ℝ) (i + 2)) x := by
    have h := (hasDerivAt_bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))).comp_hasFDerivAt
      x (EuclideanSpace.proj (𝕜 := ℝ) (i + 2)).hasFDerivAt
    simpa [Function.comp_def] using h
  have hmul : HasFDerivAt (dirichletCutoff c s i δ) _ x := hd1.fun_mul hd2
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, stdBasis_apply]
  have heq1 : (i + 1 = k) ↔ (k = i + 1) := eq_comm
  have heq2 : (i + 2 = k) ↔ (k = i + 2) := eq_comm
  by_cases h1 : k = i + 1 <;> by_cases h2 : k = i + 2 <;> simp [h1, h2, Ne.symm, mul_comm]

/-- `dirichletCutoff` and its full Fréchet derivative vanish on (and outside) the 4 Dirichlet
faces `x_j ≤ c_j - s/2` or `x_j ≥ c_j + s/2` (`j ≠ i`). -/
lemma dirichletCutoff_vanishes_on_dirichlet_faces (c : Vec3) {s δ : ℝ} (hδ : 0 < δ)
    (i j : Fin 3) (hji : j ≠ i) {x : Vec3}
    (hface : x j ≤ c j - s / 2 ∨ c j + s / 2 ≤ x j) :
    dirichletCutoff c s i δ x = 0 ∧ fderiv ℝ (dirichletCutoff c s i δ) x = 0 := by
  have hj_cases : j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hval : dirichletCutoff c s i δ x = 0 := by
    rcases hj_cases with rfl | rfl
    · rcases hface with hle | hge
      · simp [dirichletCutoff, bump1D_eq_zero_of_le hδ hle]
      · simp [dirichletCutoff, bump1D_eq_zero_of_ge hδ hge]
    · rcases hface with hle | hge
      · simp [dirichletCutoff, bump1D_eq_zero_of_le hδ hle]
      · simp [dirichletCutoff, bump1D_eq_zero_of_ge hδ hge]
  refine ⟨hval, ?_⟩
  ext v
  rw [vec_eq_sum_stdBasis v, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, fderiv_dirichletCutoff_stdBasis]
  rcases hj_cases with rfl | rfl
  · rcases hface with hle | hge
    · simp [bump1D_eq_zero_of_le hδ hle, bump1DDeriv_eq_zero_of_le hδ hle]
    · simp [bump1D_eq_zero_of_ge hδ hge, bump1DDeriv_eq_zero_of_ge hδ hge]
  · rcases hface with hle | hge
    · simp [bump1D_eq_zero_of_le hδ hle, bump1DDeriv_eq_zero_of_le hδ hle]
    · simp [bump1D_eq_zero_of_ge hδ hge, bump1DDeriv_eq_zero_of_ge hδ hge]

/-- `χ · P` belongs to `H¹(openCube c s)` with weak gradient equal to its classical gradient. -/
lemma hasWeakGradOn_dirichletCutoff_mul_poly (c : Vec3) (s : ℝ) (i : Fin 3) (δ : ℝ)
    (P : MvPolynomial (Fin 3) ℝ) :
    HasWeakGradOn (openCube c s)
      (fun x => ((dirichletCutoff c s i δ x * evalPoly3 P x : ℝ) : ℂ))
      (fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
        fderiv ℝ (fun y => ((dirichletCutoff c s i δ y * evalPoly3 P y : ℝ) : ℂ)) x (stdBasis k)) := by
  let wR : Vec3 → ℝ := fun x => dirichletCutoff c s i δ x * evalPoly3 P x
  have hwR : ContDiff ℝ 1 wR := (dirichletCutoff_contDiff c s i δ).mul (contDiff_evalPoly3 P)
  have hwC : ContDiff ℝ 1 fun x => (wR x : ℂ) := Complex.ofRealCLM.contDiff.comp hwR
  let K : Set Vec3 := closedBox (fun j => c j - s / 2) (fun j => c j + s / 2)
  have hK : IsCompact K := isCompact_closedBox _ _
  have hsub : openCube c s ⊆ K := openBox_subset_closedBox _ _
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hmem1 : MemLp (fun x => (wR x : ℂ)) 2 (volume.restrict (openCube c s)) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hwC.continuous.continuousOn
    exact (MemLp.of_bound hwC.continuous.aestronglyMeasurable C
      ((ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall hC))).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hgrad_cont : Continuous fun x : Vec3 =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
        fderiv ℝ (fun y => (wR y : ℂ)) x (stdBasis k) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun k => ?_)
    exact (hwC.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hmem2 : MemLp (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
      fderiv ℝ (fun y => (wR y : ℂ)) x (stdBasis k)) 2 (volume.restrict (openCube c s)) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
    exact (MemLp.of_bound hgrad_cont.aestronglyMeasurable C
      ((ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall hC))).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  exact HasWeakGradOn.of_contDiff hwC hmem1 hmem2

/-- **Paper I, Theorem 7.3 (`thm:sup`) Step (iv) `(H)` — Mass retention bound**:
With boundary cutoff width `δ = s / (8 d_n²)`, `∫_Q χ P² ≥ (1/2) ∫_Q P²`
(in fact `≥ (3/4) ∫_Q P²` for the cubic Hermite ramp). -/
theorem nonConc_step_iv_H_mass {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (hdeg : ∀ j : Fin 3, P.degreeOf j ≤ n)
    (c : Vec3) {s : ℝ} (hs : 0 < s) (i : Fin 3) :
    (1 / 2 : ℝ) * ∫ x in openCube c s, (evalPoly3 P x) ^ 2
      ≤ ∫ x in openCube c s,
          dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) x * (evalPoly3 P x) ^ 2 := by
  set dn : ℝ := nonConcDn n
  have hdn1 : 1 ≤ dn := by
    simp only [dn, nonConcDn]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow := pow_le_pow_left₀ zero_le_one this 3
    simpa using hpow
  set δ : ℝ := s / (8 * dn ^ 2)
  have hδ_pos : 0 < δ := by simp only [δ]; positivity
  have h2δ : 2 * δ ≤ s := by
    simp only [δ]
    have h8 : 2 ≤ 8 * dn ^ 2 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set Q : Set Vec3 := openCube c s
  set K : Set Vec3 := closedBox (fun j => c j - s / 2) (fun j => c j + s / 2)
  have hK : IsCompact K := isCompact_closedBox _ _
  have hQK : Q ⊆ K := openBox_subset_closedBox _ _
  set χ : Vec3 → ℝ := dirichletCutoff c s i δ
  have hχ_cont : Continuous χ := (dirichletCutoff_contDiff c s i δ).continuous
  have hP_cont : Continuous (evalPoly3 P) := (contDiff_evalPoly3 P).continuous
  set I2 : ℝ := ∫ x in Q, (evalPoly3 P x) ^ 2
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg (measurableSet_openCube c s) fun _ _ => sq_nonneg _
  -- Pointwise `(N_∞)` bound on `Q`: `(evalPoly3 P x)² ≤ (dn² / s³) I2`.
  have hP_le : ∀ x ∈ Q, (evalPoly3 P x) ^ 2 ≤ (dn ^ 2 / s ^ 3) * I2 := by
    intro x hx
    have h := reproducing_Linf_cube3 P hdeg c hs (hQK hx)
    have hdn2 : dn ^ 2 = ((n : ℝ) + 1) ^ 6 := by simp only [dn, nonConcDn]; ring
    rw [hdn2]; exact h
  -- Integral of `1 - χ` over `Q`: `1 - u v ≤ (1 - u) + (1 - v)` for `u, v ∈ [0, 1]`.
  have h1mχ_int : ∫ x in Q, (1 - χ x) ≤ 2 * s ^ 2 * δ := by
    let g1 : Vec3 → ℝ := fun x =>
      1 - bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
    let g2 : Vec3 → ℝ := fun x =>
      1 - bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
    have hg1_cont : Continuous g1 :=
      continuous_const.sub ((contDiff_bump1D _ _ δ).continuous.comp (EuclideanSpace.proj (i + 1)).continuous)
    have hg2_cont : Continuous g2 :=
      continuous_const.sub ((contDiff_bump1D _ _ δ).continuous.comp (EuclideanSpace.proj (i + 2)).continuous)
    have hint1 : IntegrableOn (fun x => 1 - χ x) Q volume :=
      ((continuous_const.sub hχ_cont).continuousOn.integrableOn_compact hK).mono_set hQK
    have hint2 : IntegrableOn (fun x => g1 x + g2 x) Q volume :=
      ((hg1_cont.add hg2_cont).continuousOn.integrableOn_compact hK).mono_set hQK
    have hint_g1 : IntegrableOn g1 Q volume :=
      (hg1_cont.continuousOn.integrableOn_compact hK).mono_set hQK
    have hint_g2 : IntegrableOn g2 Q volume :=
      (hg2_cont.continuousOn.integrableOn_compact hK).mono_set hQK
    have hmono : ∫ x in Q, (1 - χ x) ≤ ∫ x in Q, (g1 x + g2 x) := by
      refine setIntegral_mono hint1 hint2 fun x => ?_
      simp only [χ, dirichletCutoff, g1, g2]
      have hu0 := bump1D_nonneg (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
      have hu1 := bump1D_le_one (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
      have hv0 := bump1D_nonneg (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
      have hv1 := bump1D_le_one (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
      nlinarith
    have hI1 : ∫ x in Q, g1 x = s ^ 2 * δ := by
      rw [setIntegral_openCube_coord c hs (i + 1)
        (fun t => 1 - bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ t)]
      have hba : (c (i + 1) + s / 2) - (c (i + 1) - s / 2) = s := by ring
      rw [integral_one_sub_bump1D hδ_pos (by linarith)]
    have hI2' : ∫ x in Q, g2 x = s ^ 2 * δ := by
      rw [setIntegral_openCube_coord c hs (i + 2)
        (fun t => 1 - bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ t)]
      have hba : (c (i + 2) + s / 2) - (c (i + 2) - s / 2) = s := by ring
      rw [integral_one_sub_bump1D hδ_pos (by linarith)]
    rw [integral_add hint_g1 hint_g2, hI1, hI2'] at hmono
    linarith
  -- Bound `∫_Q (1 - χ) P² ≤ ((dn² / s³) I2) * (2 s² δ) = (1/4) I2 ≤ (1/2) I2`.
  have hdef : ∫ x in Q, (1 - χ x) * (evalPoly3 P x) ^ 2 ≤ (1 / 2 : ℝ) * I2 := by
    have hintL : IntegrableOn (fun x => (1 - χ x) * (evalPoly3 P x) ^ 2) Q volume :=
      (((continuous_const.sub hχ_cont).mul (hP_cont.pow 2)).continuousOn.integrableOn_compact hK).mono_set hQK
    have hintR : IntegrableOn (fun x => (1 - χ x) * ((dn ^ 2 / s ^ 3) * I2)) Q volume :=
      (((continuous_const.sub hχ_cont).mul continuous_const).continuousOn.integrableOn_compact hK).mono_set hQK
    calc ∫ x in Q, (1 - χ x) * (evalPoly3 P x) ^ 2
        ≤ ∫ x in Q, (1 - χ x) * ((dn ^ 2 / s ^ 3) * I2) := by
          refine setIntegral_mono_on hintL hintR (measurableSet_openCube c s) fun x hx => ?_
          exact mul_le_mul_of_nonneg_left (hP_le x hx) (by linarith [dirichletCutoff_le_one c s i δ x])
      _ = (∫ x in Q, (1 - χ x)) * ((dn ^ 2 / s ^ 3) * I2) := integral_mul_const _ _
      _ ≤ (2 * s ^ 2 * δ) * ((dn ^ 2 / s ^ 3) * I2) :=
          mul_le_mul_of_nonneg_right h1mχ_int (by positivity)
      _ = (1 / 4 : ℝ) * I2 := by
          simp only [δ]; field_simp [hs.ne', (by positivity : dn ≠ 0)]; ring
      _ ≤ (1 / 2 : ℝ) * I2 := by linarith
  have hint_P2 : IntegrableOn (fun x => (evalPoly3 P x) ^ 2) Q volume :=
    ((hP_cont.pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
  have hint_χP2 : IntegrableOn (fun x => χ x * (evalPoly3 P x) ^ 2) Q volume :=
    ((hχ_cont.mul (hP_cont.pow 2)).continuousOn.integrableOn_compact hK).mono_set hQK
  have hsub_eq : ∫ x in Q, (1 - χ x) * (evalPoly3 P x) ^ 2
      = I2 - ∫ x in Q, χ x * (evalPoly3 P x) ^ 2 := by
    rw [← integral_sub hint_P2 hint_χP2]
    refine setIntegral_congr_fun (measurableSet_openCube c s) fun x _ => by ring
  linarith

/-- **Paper I, Theorem 7.3 (`thm:sup`) Step (iv) `(H)` — Gradient energy bound**:
With `δ = s / (8 d_n²)`, `∑ k : Fin 3, ∫_Q (∂_k (χ P))² ≤ ((τ_n + 8 d_n²) / s)² ∫_Q P²`. -/
theorem nonConc_step_iv_H_energy {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (hdeg : ∀ j : Fin 3, P.degreeOf j ≤ n)
    (c : Vec3) {s : ℝ} (hs : 0 < s) (i : Fin 3) :
    ∑ k : Fin 3, ∫ x in openCube c s,
        (fderiv ℝ (fun y => dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) y * evalPoly3 P y)
          x (stdBasis k)) ^ 2
      ≤ ((nonConcTaun n + 8 * nonConcDn n ^ 2) / s) ^ 2
        * ∫ x in openCube c s, (evalPoly3 P x) ^ 2 := by
  set dn : ℝ := nonConcDn n
  set τn : ℝ := nonConcTaun n
  have hdn1 : 1 ≤ dn := by
    simp only [dn, nonConcDn]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using pow_le_pow_left₀ zero_le_one this 3
  have hτn_nn : 0 ≤ τn := by simp only [τn, nonConcTaun]; positivity
  set δ : ℝ := s / (8 * dn ^ 2)
  have hδ_pos : 0 < δ := by simp only [δ]; positivity
  have h2δ : 2 * δ ≤ s := by
    simp only [δ]
    have h8 : 2 ≤ 8 * dn ^ 2 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set Q : Set Vec3 := openCube c s
  set K : Set Vec3 := closedBox (fun j => c j - s / 2) (fun j => c j + s / 2)
  have hK : IsCompact K := isCompact_closedBox _ _
  have hQK : Q ⊆ K := openBox_subset_closedBox _ _
  set χ : Vec3 → ℝ := dirichletCutoff c s i δ
  have hχ_cd : ContDiff ℝ 1 χ := dirichletCutoff_contDiff c s i δ
  have hP_cd : ContDiff ℝ 1 (evalPoly3 P) := contDiff_evalPoly3 P
  set I2 : ℝ := ∫ x in Q, (evalPoly3 P x) ^ 2
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg (measurableSet_openCube c s) fun _ _ => sq_nonneg _
  -- Decompose `∂_k (χ P) = u_k + v_k` where `u_k = χ ∂_k P` and `v_k = (∂_k χ) P`.
  let u : Fin 3 → Vec3 → ℝ := fun k x => χ x * fderiv ℝ (evalPoly3 P) x (stdBasis k)
  let v : Fin 3 → Vec3 → ℝ := fun k x => fderiv ℝ χ x (stdBasis k) * evalPoly3 P x
  have hu_cont : ∀ k, Continuous (u k) := fun k =>
    hχ_cd.continuous.mul ((hP_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hv_cont : ∀ k, Continuous (v k) := fun k =>
    ((hχ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hP_cd.continuous
  have hprod_deriv : ∀ (k : Fin 3) (x : Vec3),
      fderiv ℝ (fun y => χ y * evalPoly3 P y) x (stdBasis k) = u k x + v k x := by
    intro k x
    have h1 := (hχ_cd.differentiable (by norm_num) x).hasFDerivAt
    have h2 := (hP_cd.differentiable (by norm_num) x).hasFDerivAt
    rw [(h1.fun_mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, u, v]
    ring
  -- Bound Term 1: `∑ k ∫ u_k² ≤ (τ_n / s)² I2` via `markov_L2_cube3`.
  have hTerm1 : ∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2 ≤ (τn / s) ^ 2 * I2 := by
    have hle_k : ∀ k : Fin 3,
        ∫ x in Q, (u k x) ^ 2
          ≤ ∫ x in Q, (evalPoly3 (MvPolynomial.pderiv k P) x) ^ 2 := by
      intro k
      have hint1 : IntegrableOn (fun x => (u k x) ^ 2) Q volume :=
        (((hu_cont k).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
      have hint2 : IntegrableOn (fun x => (evalPoly3 (MvPolynomial.pderiv k P) x) ^ 2) Q volume :=
        ((((contDiff_evalPoly3 _).continuous).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
      refine setIntegral_mono hint1 hint2 fun x => ?_
      simp only [u, fderiv_evalPoly3_stdBasis, mul_pow]
      have hχ2 : (χ x) ^ 2 ≤ 1 := by
        have h0 := dirichletCutoff_nonneg c s i δ x
        have h1 := dirichletCutoff_le_one c s i δ x
        nlinarith
      nlinarith [sq_nonneg (evalPoly3 (MvPolynomial.pderiv k P) x)]
    calc ∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2
        ≤ ∑ k : Fin 3, ∫ x in Q, (evalPoly3 (MvPolynomial.pderiv k P) x) ^ 2 :=
          Finset.sum_le_sum fun k _ => hle_k k
      _ ≤ (τn / s) ^ 2 * I2 := by
          simpa only [τn, nonConcTaun, evalPoly3, Q, I2] using markov_L2_cube3 P hdeg c hs
  -- Bound Term 2: `∑ k ∫ v_k² ≤ (8 d_n² / s)² I2` via `reproducing_Linf_cube3` + `integral_bump1DDeriv_sq`.
  have hTerm2 : ∑ k : Fin 3, ∫ x in Q, (v k x) ^ 2 ≤ (8 * dn ^ 2 / s) ^ 2 * I2 := by
    have hP_le : ∀ x ∈ Q, (evalPoly3 P x) ^ 2 ≤ (dn ^ 2 / s ^ 3) * I2 := by
      intro x hx
      have h := reproducing_Linf_cube3 P hdeg c hs (hQK hx)
      have hdn2 : dn ^ 2 = ((n : ℝ) + 1) ^ 6 := by simp only [dn, nonConcDn]; ring
      rw [hdn2]; exact h
    have hi_ne_1 : i ≠ i + 1 := by fin_cases i <;> decide
    have hi_ne_2 : i ≠ i + 2 := by fin_cases i <;> decide
    have h1_ne_2 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hsum3 : ∀ f : Fin 3 → ℝ, ∑ k : Fin 3, f k = f i + f (i + 1) + f (i + 2) := by
      intro f; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    rw [hsum3]
    -- `k = i`: `∂_i χ = 0`.
    have hv_i : ∫ x in Q, (v i x) ^ 2 = 0 := by
      have h0 : ∀ x, (v i x) ^ 2 = 0 := fun x => by
        simp [v, χ, fderiv_dirichletCutoff_stdBasis, hi_ne_1, hi_ne_2]
      simp [h0]
    -- `k = i + 1`: `|∂_{i+1} χ|² ≤ (bump1DDeriv_{i+1})²`.
    have hv_1 : ∫ x in Q, (v (i + 1) x) ^ 2 ≤ (96 / 5 : ℝ) * (dn ^ 4 / s ^ 2) * I2 := by
      let b1 : ℝ → ℝ := fun t => (bump1DDeriv (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ t) ^ 2
      have hb1_cont : Continuous b1 := (continuous_bump1DDeriv _ _ δ).pow 2
      have hintL : IntegrableOn (fun x => (v (i + 1) x) ^ 2) Q volume :=
        (((hv_cont (i + 1)).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
      have hintR : IntegrableOn (fun x => b1 (x (i + 1)) * ((dn ^ 2 / s ^ 3) * I2)) Q volume :=
        (((hb1_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).continuous).mul
          continuous_const).continuousOn.integrableOn_compact hK).mono_set hQK
      calc ∫ x in Q, (v (i + 1) x) ^ 2
          ≤ ∫ x in Q, b1 (x (i + 1)) * ((dn ^ 2 / s ^ 3) * I2) := by
            refine setIntegral_mono_on hintL hintR (measurableSet_openCube c s) fun x hx => ?_
            simp only [v, χ, fderiv_dirichletCutoff_stdBasis, h1_ne_2, ↓reduceIte, add_zero, mul_pow, b1]
            have hbump_le : (bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))) ^ 2 ≤ 1 := by
              have h0 := bump1D_nonneg (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
              have h1 := bump1D_le_one (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))
              nlinarith
            have h1 : (bump1DDeriv (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))) ^ 2
                * (bump1D (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))) ^ 2
                ≤ (bump1DDeriv (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))) ^ 2 := by
              nlinarith [sq_nonneg (bump1DDeriv (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1)))]
            exact mul_le_mul h1 (hP_le x hx) (sq_nonneg _) (sq_nonneg _)
        _ = (∫ x in Q, b1 (x (i + 1))) * ((dn ^ 2 / s ^ 3) * I2) := integral_mul_const _ _
        _ = (s ^ 2 * (12 / (5 * δ))) * ((dn ^ 2 / s ^ 3) * I2) := by
            rw [setIntegral_openCube_coord c hs (i + 1) b1,
              integral_bump1DDeriv_sq hδ_pos (by ring_nf; linarith)]
        _ = (96 / 5 : ℝ) * (dn ^ 4 / s ^ 2) * I2 := by
            simp only [δ]; field_simp [hs.ne', (by positivity : dn ≠ 0)]; ring
    -- `k = i + 2`: symmetric bound.
    have hv_2 : ∫ x in Q, (v (i + 2) x) ^ 2 ≤ (96 / 5 : ℝ) * (dn ^ 4 / s ^ 2) * I2 := by
      let b2 : ℝ → ℝ := fun t => (bump1DDeriv (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ t) ^ 2
      have hb2_cont : Continuous b2 := (continuous_bump1DDeriv _ _ δ).pow 2
      have hintL : IntegrableOn (fun x => (v (i + 2) x) ^ 2) Q volume :=
        (((hv_cont (i + 2)).pow 2).continuousOn.integrableOn_compact hK).mono_set hQK
      have hintR : IntegrableOn (fun x => b2 (x (i + 2)) * ((dn ^ 2 / s ^ 3) * I2)) Q volume :=
        (((hb2_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (i + 2)).continuous).mul
          continuous_const).continuousOn.integrableOn_compact hK).mono_set hQK
      calc ∫ x in Q, (v (i + 2) x) ^ 2
          ≤ ∫ x in Q, b2 (x (i + 2)) * ((dn ^ 2 / s ^ 3) * I2) := by
            refine setIntegral_mono_on hintL hintR (measurableSet_openCube c s) fun x hx => ?_
            simp only [v, χ, fderiv_dirichletCutoff_stdBasis, h1_ne_2.symm, ↓reduceIte, zero_add,
              mul_pow, b2]
            have hbump_le : (bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))) ^ 2 ≤ 1 := by
              have h0 := bump1D_nonneg (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
              have h1 := bump1D_le_one (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))
              nlinarith
            have h1 : (bump1D (c (i + 1) - s / 2) (c (i + 1) + s / 2) δ (x (i + 1))) ^ 2
                * (bump1DDeriv (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))) ^ 2
                ≤ (bump1DDeriv (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2))) ^ 2 := by
              nlinarith [sq_nonneg (bump1DDeriv (c (i + 2) - s / 2) (c (i + 2) + s / 2) δ (x (i + 2)))]
            exact mul_le_mul h1 (hP_le x hx) (sq_nonneg _) (sq_nonneg _)
        _ = (∫ x in Q, b2 (x (i + 2))) * ((dn ^ 2 / s ^ 3) * I2) := integral_mul_const _ _
        _ = (s ^ 2 * (12 / (5 * δ))) * ((dn ^ 2 / s ^ 3) * I2) := by
            rw [setIntegral_openCube_coord c hs (i + 2) b2,
              integral_bump1DDeriv_sq hδ_pos (by ring_nf; linarith)]
        _ = (96 / 5 : ℝ) * (dn ^ 4 / s ^ 2) * I2 := by
            simp only [δ]; field_simp [hs.ne', (by positivity : dn ≠ 0)]; ring
    have hcoeff : (192 / 5 : ℝ) * (dn ^ 4 / s ^ 2) * I2 ≤ (8 * dn ^ 2 / s) ^ 2 * I2 := by
      have hsq : (8 * dn ^ 2 / s) ^ 2 = 64 * (dn ^ 4 / s ^ 2) := by ring
      rw [hsq]
      nlinarith [div_nonneg (pow_nonneg (by positivity : 0 ≤ dn) 4) (sq_nonneg s)]
    linarith
  -- Combine Term 1 and Term 2 via Minkowski.
  have hsum_eq : ∑ k : Fin 3, ∫ x in Q,
        (fderiv ℝ (fun y => χ y * evalPoly3 P y) x (stdBasis k)) ^ 2
      = ∑ k : Fin 3, ∫ x in Q, (u k x + v k x) ^ 2 :=
    Finset.sum_congr rfl fun k _ => setIntegral_congr_fun (measurableSet_openCube c s) fun x _ => by
      rw [hprod_deriv k x]
  rw [hsum_eq]
  have hmink := sum_integral_add_sq_le hu_cont hv_cont ⟨K, hK, hQK⟩
  have hsq1 : Real.sqrt (∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2) ≤ (τn / s) * Real.sqrt I2 := by
    calc Real.sqrt (∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2)
        ≤ Real.sqrt ((τn / s) ^ 2 * I2) := Real.sqrt_le_sqrt hTerm1
      _ = Real.sqrt ((τn / s) ^ 2) * Real.sqrt I2 := Real.sqrt_mul (sq_nonneg _) _
      _ = (τn / s) * Real.sqrt I2 := by rw [Real.sqrt_sq (by positivity)]
  have hsq2 : Real.sqrt (∑ k : Fin 3, ∫ x in Q, (v k x) ^ 2) ≤ (8 * dn ^ 2 / s) * Real.sqrt I2 := by
    calc Real.sqrt (∑ k : Fin 3, ∫ x in Q, (v k x) ^ 2)
        ≤ Real.sqrt ((8 * dn ^ 2 / s) ^ 2 * I2) := Real.sqrt_le_sqrt hTerm2
      _ = Real.sqrt ((8 * dn ^ 2 / s) ^ 2) * Real.sqrt I2 := Real.sqrt_mul (sq_nonneg _) _
      _ = (8 * dn ^ 2 / s) * Real.sqrt I2 := by rw [Real.sqrt_sq (by positivity)]
  have hsum_sq : Real.sqrt (∑ k : Fin 3, ∫ x in Q, (u k x) ^ 2)
      + Real.sqrt (∑ k : Fin 3, ∫ x in Q, (v k x) ^ 2)
      ≤ ((τn + 8 * dn ^ 2) / s) * Real.sqrt I2 := by
    have : (τn / s) * Real.sqrt I2 + (8 * dn ^ 2 / s) * Real.sqrt I2
        = ((τn + 8 * dn ^ 2) / s) * Real.sqrt I2 := by ring
    linarith
  have hpow := pow_le_pow_left₀
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum_sq 2
  rw [mul_pow, Real.sq_sqrt hI2_nn] at hpow
  exact le_trans hmink hpow

/-- **Paper I, Theorem 7.3 (`thm:sup`) Step (iv) `(H)` — Full Variational Inverse Bound**:
For any `qInv ≥ 0` satisfying the Cauchy–Schwarz duality
`(∫_Q P · w)² ≤ qInv · (∑_k ∫_Q (∂_k w)²)` at `w = χ_i · P` (e.g. `qInv = ⟨P, L_i⁻¹ P⟩`),
we obtain `(s / γ_n)² ∫_Q P² ≤ qInv`, with `γ_n = 2(τ_n + 8 d_n²) = nonConcGamman n`. -/
theorem nonConc_step_iv_H_variational {n : ℕ} (P : MvPolynomial (Fin 3) ℝ)
    (hdeg : ∀ j : Fin 3, P.degreeOf j ≤ n)
    (c : Vec3) {s : ℝ} (hs : 0 < s) (i : Fin 3)
    {qInv : ℝ} (hqInv_nn : 0 ≤ qInv)
    (hCS : (∫ x in openCube c s,
        evalPoly3 P x * (dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) x * evalPoly3 P x)) ^ 2
      ≤ qInv * ∑ k : Fin 3, ∫ x in openCube c s,
          (fderiv ℝ (fun y => dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) y * evalPoly3 P y)
            x (stdBasis k)) ^ 2) :
    (s / nonConcGamman n) ^ 2 * ∫ x in openCube c s, (evalPoly3 P x) ^ 2 ≤ qInv := by
  set I2 : ℝ := ∫ x in openCube c s, (evalPoly3 P x) ^ 2
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg (measurableSet_openCube c s) fun _ _ => sq_nonneg _
  by_cases hI2_0 : I2 = 0
  · rw [hI2_0, mul_zero]; exact hqInv_nn
  · have hI2_pos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI2_0)
    have hmass := nonConc_step_iv_H_mass P hdeg c hs i
    have henergy := nonConc_step_iv_H_energy P hdeg c hs i
    have hlhs_eq : ∫ x in openCube c s,
          evalPoly3 P x * (dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) x * evalPoly3 P x)
        = ∫ x in openCube c s,
          dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) x * (evalPoly3 P x) ^ 2 :=
      setIntegral_congr_fun (measurableSet_openCube c s) fun x _ => by ring
    rw [hlhs_eq] at hCS
    have hmass_sq : ((1 / 2 : ℝ) * I2) ^ 2
        ≤ (∫ x in openCube c s,
            dirichletCutoff c s i (s / (8 * nonConcDn n ^ 2)) x * (evalPoly3 P x) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmass 2
    have hchain : ((1 / 2 : ℝ) * I2) ^ 2
        ≤ qInv * (((nonConcTaun n + 8 * nonConcDn n ^ 2) / s) ^ 2 * I2) :=
      le_trans (le_trans hmass_sq hCS) (mul_le_mul_of_nonneg_left henergy hqInv_nn)
    have hγ_eq : nonConcGamman n = 2 * (nonConcTaun n + 8 * nonConcDn n ^ 2) := rfl
    have hγ_pos : 0 < nonConcGamman n := nonConcGamman_pos n
    have hC_pos : 0 < (nonConcTaun n + 8 * nonConcDn n ^ 2) / s := by
      have : 0 < nonConcTaun n + 8 * nonConcDn n ^ 2 := by linarith
      exact div_pos this hs
    -- Divide `hchain` by `((τ_n + 8 d_n²) / s)² * I2 > 0`.
    have hdiv : ((1 / 2 : ℝ) * I2) ^ 2 / (((nonConcTaun n + 8 * nonConcDn n ^ 2) / s) ^ 2 * I2)
        ≤ qInv :=
      (div_le_iff₀ (mul_pos (sq_pos_of_pos hC_pos) hI2_pos)).2 (by linarith)
    have hsimp : ((1 / 2 : ℝ) * I2) ^ 2 / (((nonConcTaun n + 8 * nonConcDn n ^ 2) / s) ^ 2 * I2)
        = (s / nonConcGamman n) ^ 2 * I2 := by
      rw [hγ_eq]
      have hne1 : nonConcTaun n + 8 * nonConcDn n ^ 2 ≠ 0 := by linarith
      field_simp [hs.ne', hI2_pos.ne', hne1]
    rwa [hsimp] at hdiv

end DirichletCutoffAndStepIV

end PauliFierzUV.PaperI
