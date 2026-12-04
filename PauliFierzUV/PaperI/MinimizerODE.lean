import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.PaperI.ConstantsEnclosure

/-!
# Paper I, Proposition B.1 (`prop:F1`): Radial Minimizer, Euler–Lagrange ODE, and Exact Constants

Paper I is arXiv:2610.34122. This module constructs the explicit radial minimizer
`u(x) = (1 - sin |x| / (|x| cos x₁)) 1_{|x| ≤ x₁}` on `Vec3 = ℝ³` (where `x₁ ∈ (π, 3π/2)` is the
first positive root of `tan x = x`) and proves:
1. **3D radial integration formula**: `∫ x : Vec3, f ‖x‖ = 4π ∫₀^R r² f(r) dr` for radial functions
   vanishing for `r > R`.
2. **Regularity & support (Prop. B.1(a))**: `uRad ≥ 0`, `HasCompactSupport uRad` (supported in
   `closedBall 0 x₁`), `ContDiff ℝ 1 uRad` with explicit continuous gradient `gradURad`, and the
   radial Euler–Lagrange ODE `-(u'' + (2/r) u') + 1 = u` on `(0, x₁)`.
3. **Exact 1D and 3D integrals (Prop. B.1(b) proof)**:
   - `∫₀^{x₁} r² u(r) dr = x₁³ / 3`, `∫ uRad = (4π / 3) x₁³`;
   - `∫₀^{x₁} r² u(r)² dr = (5/6) x₁³`, `∫ uRad² = (10π / 3) x₁³`;
   - `∫₀^{x₁} r² u'(r)² dr = x₁³ / 2`, `∫ ‖∇ uRad‖² = 2π x₁³`.
4. **Exact Nash and `F[1]` formulas (Prop. B.1(b))**:
   - Equivalence of the two closed-form expressions for `F[1]` via the sharp 3D Nash constant `C_N`;
   - Exact equality in the 3D Nash inequality for `uRad`;
   - Normalized rescaled minimizer `uStar ∈ C¹_c(ℝ³) ∩ H¹(ℝ³)` with `∫ uStar² = 1`,
     `(1/2) ∫ |∇ uStar|² = (3/7) F1Closed x₁`, `∫ |uStar| = (4/7) F1Closed x₁`, and
     `(1/2) ∫ |∇ uStar|² + ∫ |uStar| = F1Closed x₁`.
-/

open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace Interval

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis

section RadialIntegration

private lemma volume_unit_ball_vec3 :
    (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * π / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, one_pow, ENNReal.ofReal_one, one_mul, Nat.cast_ofNat]
  have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √π := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi := pi_pos
  have hsqrt : √π ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) = 4 * π / 3 := by
    rw [hGamma]
    have hsq : √π ^ 2 = π := Real.sq_sqrt hpi.le
    have hsp : √π ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have h3 : √π ^ 3 = π * √π := by rw [pow_succ, hsq, mul_comm]
    rw [h3]; field_simp
  rw [hsqrt, ENNReal.toReal_ofReal (by positivity)]

/-- 3D radial integration formula on `Vec3 = ℝ³`: for any `f : ℝ → ℝ` vanishing for `r > R`
(`R ≥ 0`), `∫ x : Vec3, f ‖x‖ = 4π ∫ r in 0..R, r² * f r`. -/
theorem integral_fun_norm_vec3 {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ r > R, f r = 0) :
    ∫ x : Vec3, f ‖x‖ = 4 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3)) f]
  have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [hdim, volume_unit_ball_vec3]
  simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  have hset : ∫ r in Ioi (0 : ℝ), r ^ 2 * f r = ∫ r in Ioc (0 : ℝ) R, r ^ 2 * f r := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext r
    simp only [Set.indicator]
    split_ifs with h1 h2 h2
    · rfl
    · have hr_gt : R < r := by
        simp only [mem_Ioi] at h1
        simp only [mem_Ioc, not_and, not_le] at h2
        exact h2 h1
      rw [hsupp r hr_gt, mul_zero]
    · exfalso; exact h1 h2.1
    · rfl
  rw [hset, ← intervalIntegral.integral_of_le hR]
  ring

end RadialIntegration

section RadialMinimizerProfile

/-- 1D even radial profile of the minimizer: `1 - sinc(r) / cos(x₁)` for `|r| ≤ x₁`, `0` outside. -/
noncomputable def uRad1D (r : ℝ) : ℝ :=
  if |r| ≤ x1Root then 1 - Real.sinc r / Real.cos x1Root else 0

/-- 1D radial derivative `u'(r)` on `ℝ`: `(sin r - r cos r) / (r² cos x₁)` for `0 < |r| ≤ x₁`, `0`
at `r = 0` and for `|r| > x₁`. -/
noncomputable def uRad1DDeriv (r : ℝ) : ℝ :=
  if |r| ≤ x1Root then
    if r = 0 then 0 else (Real.sin r - r * Real.cos r) / (r ^ 2 * Real.cos x1Root)
  else 0

/-- Radial slope `u'(r) / r` for `∇u(x) = uRadSlope ‖x‖ • x`. -/
noncomputable def uRadSlope (r : ℝ) : ℝ :=
  if |r| ≤ x1Root then
    if r = 0 then 1 / (3 * Real.cos x1Root)
    else (Real.sin r - r * Real.cos r) / (r ^ 3 * Real.cos x1Root)
  else 0

/-- 3D radial minimizer `u(x) = uRad1D ‖x‖` on `Vec3 = ℝ³`. -/
noncomputable def uRad (x : Vec3) : ℝ :=
  uRad1D ‖x‖

/-- Explicit continuous gradient `∇ uRad(x) = uRadSlope ‖x‖ • x` on `Vec3 = ℝ³`. -/
noncomputable def gradURad (x : Vec3) : Vec3 :=
  uRadSlope ‖x‖ • x

lemma x1Root_pos : 0 < x1Root := lt_trans pi_pos x1Root_mem_Ioo.1

lemma uRad1D_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ uRad1D r := by
  unfold uRad1D
  split_ifs with h
  · rw [abs_of_nonneg hr] at h
    exact uProfile_nonneg_on_Icc hr h
  · exact le_rfl

lemma uRad_nonneg (x : Vec3) : 0 ≤ uRad x :=
  uRad1D_nonneg (norm_nonneg x)

lemma uRad1D_eq_zero_of_gt {r : ℝ} (hr : x1Root < r) : uRad1D r = 0 := by
  unfold uRad1D
  have hnot : ¬ |r| ≤ x1Root := by
    rw [abs_of_pos (lt_trans x1Root_pos hr)]; linarith
  simp [hnot]

lemma uRad1D_at_x1Root : uRad1D x1Root = 0 := by
  unfold uRad1D
  simp only [abs_of_pos x1Root_pos, le_rfl, ↓reduceIte, Real.sinc_of_ne_zero x1Root_pos.ne',
    x1Root_sin_eq, mul_div_cancel_left₀ _ x1Root_pos.ne', div_self x1Root_cos_neg.ne, sub_self]

lemma uRad1DDeriv_at_x1Root : uRad1DDeriv x1Root = 0 := by
  unfold uRad1DDeriv
  simp only [abs_of_pos x1Root_pos, le_rfl, ↓reduceIte, x1Root_pos.ne', x1Root_sin_eq, sub_self,
    zero_div]

lemma uRadSlope_at_x1Root : uRadSlope x1Root = 0 := by
  unfold uRadSlope
  simp only [abs_of_pos x1Root_pos, le_rfl, ↓reduceIte, x1Root_pos.ne', x1Root_sin_eq, sub_self,
    zero_div]

lemma uRad_eq_zero_of_norm_gt {x : Vec3} (hx : x1Root < ‖x‖) : uRad x = 0 :=
  uRad1D_eq_zero_of_gt hx

lemma hasCompactSupport_uRad : HasCompactSupport uRad := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) x1Root) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (uRad_eq_zero_of_norm_gt hgt)

/-- Elementary cubic bound `|sin r - r cos r| ≤ r³ / 2` for `r ≥ 0`. -/
private lemma abs_sin_sub_mul_cos_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.sin r - r * Real.cos r| ≤ r ^ 3 / 2 := by
  have hcos_lo : 1 - r ^ 2 / 2 ≤ Real.cos r := by
    have h := cosPoly_even_le_cos 0 hr
    rw [show (2 * 0 + 2 : ℕ) = 2 by rfl] at h
    simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  have hsin_lo : r - r ^ 3 / 6 ≤ Real.sin r := by
    have h := sinPoly_even_le_sin 0 hr
    rw [show (2 * 0 + 2 : ℕ) = 2 by rfl] at h
    simp only [sinPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  have hsin_hi : Real.sin r ≤ r := Real.sin_le hr
  have hcos_hi : Real.cos r ≤ 1 := Real.cos_le_one r
  rw [abs_le]
  constructor <;> nlinarith [pow_nonneg hr 3]

/-- Elementary cubic bound `|r - sin r| ≤ r³ / 6` for `r ≥ 0`. -/
private lemma abs_sub_sin_le {r : ℝ} (hr : 0 ≤ r) :
    |r - Real.sin r| ≤ r ^ 3 / 6 := by
  have hsin_lo : r - r ^ 3 / 6 ≤ Real.sin r := by
    have h := sinPoly_even_le_sin 0 hr
    rw [show (2 * 0 + 2 : ℕ) = 2 by rfl] at h
    simp only [sinPoly, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  have hsin_hi : Real.sin r ≤ r := Real.sin_le hr
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Derivative of `1 - sin r / (r cos x₁)` at any `r ≠ 0`. -/
private lemma hasDerivAt_uProfile_formula {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 - Real.sin t / (t * Real.cos x1Root))
      ((Real.sin r - r * Real.cos r) / (r ^ 2 * Real.cos x1Root)) r := by
  have hden : r * Real.cos x1Root ≠ 0 := mul_ne_zero hr x1Root_cos_neg.ne
  have h1 : HasDerivAt (fun t : ℝ => t * Real.cos x1Root) (Real.cos x1Root) r := by
    simpa using (hasDerivAt_id' r).mul_const (Real.cos x1Root)
  have h2 := (hasDerivAt_sin r).div h1 hden
  have h3 := (hasDerivAt_const r (1 : ℝ)).fun_sub h2
  convert h3 using 1
  field_simp [hr, x1Root_cos_neg.ne]; ring

/-- 1D derivative of `uRad1D` for all `r > 0` (including the boundary `r = x₁`). -/
lemma hasDerivAt_uRad1D {r : ℝ} (hr : 0 < r) : HasDerivAt uRad1D (uRad1DDeriv r) r := by
  rcases lt_trichotomy r x1Root with hlt | rfl | hgt
  · have hev : uRad1D =ᶠ[nhds r] fun t => 1 - Real.sin t / (t * Real.cos x1Root) := by
      filter_upwards [Ioo_mem_nhds hr hlt] with t ⟨ht0, ht1⟩
      unfold uRad1D
      simp only [abs_of_pos ht0, ht1.le, ↓reduceIte, Real.sinc_of_ne_zero ht0.ne', div_div]
    have hval : uRad1DDeriv r = (Real.sin r - r * Real.cos r) / (r ^ 2 * Real.cos x1Root) := by
      unfold uRad1DDeriv
      simp only [abs_of_pos hr, hlt.le, ↓reduceIte, hr.ne']
    rw [hval]
    exact (hasDerivAt_uProfile_formula hr.ne').congr_of_eventuallyEq hev
  · rw [uRad1DDeriv_at_x1Root, hasDerivAt_iff_tendsto_slope_zero]
    have hbase := hasDerivAt_uProfile_formula x1Root_pos.ne'
    rw [x1Root_sin_eq, sub_self, zero_div, hasDerivAt_iff_tendsto_slope_zero] at hbase
    have hbase_norm : Tendsto (fun h : ℝ =>
        ‖h⁻¹ • ((1 - Real.sin (x1Root + h) / ((x1Root + h) * Real.cos x1Root))
          - (1 - Real.sin x1Root / (x1Root * Real.cos x1Root)))‖)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 hbase
    have hbound : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ),
        ‖h⁻¹ • (uRad1D (x1Root + h) - uRad1D x1Root)‖
          ≤ ‖h⁻¹ • ((1 - Real.sin (x1Root + h) / ((x1Root + h) * Real.cos x1Root))
              - (1 - Real.sin x1Root / (x1Root * Real.cos x1Root)))‖ := by
      have hmem : Set.Ioi (-x1Root) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (by linarith [x1Root_pos])
      filter_upwards [nhdsWithin_le_nhds hmem] with h hh
      have hpos : 0 < x1Root + h := by simp only [mem_Ioi] at hh; linarith
      rw [uRad1D_at_x1Root, sub_zero]
      by_cases hle : h ≤ 0
      · have h1 : uRad1D (x1Root + h) = 1 - Real.sin (x1Root + h) / ((x1Root + h) * Real.cos x1Root) := by
          unfold uRad1D
          have hle' : x1Root + h ≤ x1Root := by linarith
          simp only [abs_of_pos hpos, hle', ↓reduceIte, Real.sinc_of_ne_zero hpos.ne', div_div]
        have h2 : 1 - Real.sin x1Root / (x1Root * Real.cos x1Root) = 0 := by
          rw [x1Root_sin_eq, mul_div_mul_right _ _ x1Root_cos_neg.ne, div_self x1Root_pos.ne', sub_self]
        rw [h1, h2, sub_zero]
      · push Not at hle
        rw [uRad1D_eq_zero_of_gt (by linarith), smul_zero, norm_zero]
        exact norm_nonneg _
    exact squeeze_zero_norm' hbound hbase_norm
  · have hev : uRad1D =ᶠ[nhds r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact uRad1D_eq_zero_of_gt ht
    have hval : uRad1DDeriv r = 0 := by
      unfold uRad1DDeriv
      simp only [abs_of_pos hr, not_le.2 hgt, ↓reduceIte]
    rw [hval]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

/-- **Proposition B.1(a), radial Euler–Lagrange ODE** inside `(0, x₁)`:
`u''(r) + (2/r) u'(r) = 1 - u(r)`, equivalently `-Δ u + 1 = u` in `B(0, x₁)`. -/
theorem uRad1D_radial_ode {r : ℝ} (hr0 : 0 < r) (hr1 : r < x1Root) :
    HasDerivAt uRad1DDeriv (1 - uRad1D r - (2 / r) * uRad1DDeriv r) r := by
  have hev : uRad1DDeriv =ᶠ[nhds r] fun t =>
      (Real.sin t - t * Real.cos t) / (t ^ 2 * Real.cos x1Root) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with t ⟨ht0, ht1⟩
    unfold uRad1DDeriv
    simp only [abs_of_pos ht0, ht1.le, ↓reduceIte, ht0.ne']
  have hnum : HasDerivAt (fun t : ℝ => Real.sin t - t * Real.cos t) (r * Real.sin r) r := by
    have h := (hasDerivAt_sin r).fun_sub ((hasDerivAt_id' r).fun_mul (hasDerivAt_cos r))
    convert h using 1; ring
  have hden : HasDerivAt (fun t : ℝ => t ^ 2 * Real.cos x1Root) (2 * r * Real.cos x1Root) r := by
    have h := (hasDerivAt_pow 2 r).mul_const (Real.cos x1Root)
    convert h using 1; ring
  have hd := hnum.div hden (mul_ne_zero (pow_ne_zero 2 hr0.ne') x1Root_cos_neg.ne)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hu : uRad1D r = 1 - Real.sin r / (r * Real.cos x1Root) := by
    unfold uRad1D
    simp only [abs_of_pos hr0, hr1.le, ↓reduceIte, Real.sinc_of_ne_zero hr0.ne', div_div]
  have hdu : uRad1DDeriv r = (Real.sin r - r * Real.cos r) / (r ^ 2 * Real.cos x1Root) := by
    unfold uRad1DDeriv
    simp only [abs_of_pos hr0, hr1.le, ↓reduceIte, hr0.ne']
  rw [hu, hdu]
  field_simp [hr0.ne', x1Root_cos_neg.ne]; ring

/-- Full 3D Fréchet derivative of `uRad` at every point `x ∈ ℝ³` (including `0` and `‖x‖ = x₁`). -/
theorem hasFDerivAt_uRad (x : Vec3) :
    HasFDerivAt uRad (innerSL ℝ (gradURad x)) x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hgrad0 : gradURad (0 : Vec3) = 0 := by simp [gradURad]
    rw [hgrad0, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have habs_pos : 0 < |Real.cos x1Root| := abs_pos.2 x1Root_cos_neg.ne
    set δ : ℝ := min x1Root (c * (6 * |Real.cos x1Root|))
    have hδ_pos : 0 < δ := lt_min x1Root_pos (mul_pos hc (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ_pos] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv_le : ‖v‖ ≤ x1Root := le_trans hv.le (min_le_left _ _)
    have hv_c : ‖v‖ ≤ c * (6 * |Real.cos x1Root|) := le_trans hv.le (min_le_right _ _)
    simp only [zero_add, zero_apply, sub_zero]
    have hu0 : uRad (0 : Vec3) = 1 - 1 / Real.cos x1Root := by
      simp [uRad, uRad1D, x1Root_pos.le]
    have huv : uRad v = 1 - Real.sinc ‖v‖ / Real.cos x1Root := by
      simp [uRad, uRad1D, abs_of_nonneg (norm_nonneg v), hv_le]
    rw [huv, hu0]
    have hdiff : (1 - Real.sinc ‖v‖ / Real.cos x1Root) - (1 - 1 / Real.cos x1Root)
        = (1 - Real.sinc ‖v‖) / Real.cos x1Root := by ring
    rw [hdiff, Real.norm_eq_abs, abs_div]
    by_cases hvn : ‖v‖ = 0
    · simp [hvn]
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hvn)
      rw [Real.sinc_of_ne_zero hvpos.ne']
      have h1 : |1 - Real.sin ‖v‖ / ‖v‖| = |‖v‖ - Real.sin ‖v‖| / ‖v‖ := by
        have : 1 - Real.sin ‖v‖ / ‖v‖ = (‖v‖ - Real.sin ‖v‖) / ‖v‖ := by field_simp [hvpos.ne']
        rw [this, abs_div, abs_of_pos hvpos]
      rw [h1]
      have hbound : |‖v‖ - Real.sin ‖v‖| / ‖v‖ ≤ ‖v‖ ^ 2 / 6 := by
        rw [div_le_iff₀ hvpos]
        have h := abs_sub_sin_le hvpos.le
        calc |‖v‖ - Real.sin ‖v‖| ≤ ‖v‖ ^ 3 / 6 := h
          _ = ‖v‖ ^ 2 / 6 * ‖v‖ := by ring
      calc |‖v‖ - Real.sin ‖v‖| / ‖v‖ / |Real.cos x1Root|
          ≤ (‖v‖ ^ 2 / 6) / |Real.cos x1Root| := div_le_div_of_nonneg_right hbound habs_pos.le
        _ = ‖v‖ / (6 * |Real.cos x1Root|) * ‖v‖ := by ring
        _ ≤ c * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ hvpos.le
            exact (div_le_iff₀ (by positivity)).2 hv_c
  · have hnpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hnorm : HasFDerivAt (fun y : Vec3 => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
      have hsq : HasFDerivAt (fun y : Vec3 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
        simpa using (hasFDerivAt_id x).norm_sq
      have hrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnpos.ne')).comp_hasFDerivAt x hsq
      have hrew : (fun y : Vec3 => Real.sqrt (‖y‖ ^ 2)) = fun y : Vec3 => ‖y‖ :=
        funext fun y => Real.sqrt_sq (norm_nonneg y)
      change HasFDerivAt (fun y : Vec3 => Real.sqrt (‖y‖ ^ 2)) _ x at hrt
      rw [hrew] at hrt
      convert hrt using 1
      ext v
      simp only [innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg x)]
      field_simp [hnpos.ne']
    have h1d := hasDerivAt_uRad1D hnpos
    have hcomp : HasFDerivAt uRad (uRad1DDeriv ‖x‖ • (innerSL ℝ (‖x‖⁻¹ • x))) x :=
      h1d.comp_hasFDerivAt x hnorm
    convert hcomp using 1
    ext v
    simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, gradURad, real_inner_smul_left]
    have hslope : uRadSlope ‖x‖ = uRad1DDeriv ‖x‖ * ‖x‖⁻¹ := by
      unfold uRadSlope uRad1DDeriv
      split_ifs with hle h0
      · exact absurd h0 hnpos.ne'
      · field_simp [hnpos.ne', x1Root_cos_neg.ne]
      · ring
    rw [hslope]; ring

/-- Continuity of `gradURad` everywhere on `ℝ³`. -/
lemma continuous_gradURad : Continuous gradURad := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    have habs_pos : 0 < |Real.cos x1Root| := abs_pos.2 x1Root_cos_neg.ne
    refine ⟨ε * (2 * |Real.cos x1Root|), by positivity, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    have hgrad0 : gradURad (0 : Vec3) = 0 := by simp [gradURad]
    rw [hgrad0, dist_zero_right, gradURad, norm_smul, Real.norm_eq_abs]
    have hslope_le : |uRadSlope ‖y‖| ≤ 1 / (2 * |Real.cos x1Root|) := by
      unfold uRadSlope
      split_ifs with hle h0
      · rw [abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h0)
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hypos 3)]
        have h := abs_sin_sub_mul_cos_le hypos.le
        calc |Real.sin ‖y‖ - ‖y‖ * Real.cos ‖y‖| / (‖y‖ ^ 3 * |Real.cos x1Root|)
            ≤ (‖y‖ ^ 3 / 2) / (‖y‖ ^ 3 * |Real.cos x1Root|) :=
              div_le_div_of_nonneg_right h (by positivity)
          _ = 1 / (2 * |Real.cos x1Root|) := by
              field_simp [(pow_pos hypos 3).ne', habs_pos.ne']
      · rw [abs_zero]; positivity
    calc |uRadSlope ‖y‖| * ‖y‖
        ≤ (1 / (2 * |Real.cos x1Root|)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right hslope_le (norm_nonneg y)
      _ < (1 / (2 * |Real.cos x1Root|)) * (ε * (2 * |Real.cos x1Root|)) :=
          mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := by field_simp [habs_pos.ne']
  · have hnpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let g : Vec3 → ℝ := fun y =>
      if ‖y‖ ≤ x1Root then (Real.sin ‖y‖ - ‖y‖ * Real.cos ‖y‖) / (‖y‖ ^ 3 * Real.cos x1Root) else 0
    have hev : gradURad =ᶠ[nhds x] fun y => g y • y := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      simp only [gradURad, uRadSlope, g, abs_of_nonneg (norm_nonneg y), hyn, ↓reduceIte]
    have hg_cont : ContinuousAt g x := by
      let f : Vec3 → ℝ := fun y =>
        (Real.sin ‖y‖ - ‖y‖ * Real.cos ‖y‖) / (‖y‖ ^ 3 * Real.cos x1Root)
      have hnum : ContinuousAt f x := by
        refine ContinuousAt.div ?_ ?_ (mul_ne_zero (pow_ne_zero 3 hnpos.ne') x1Root_cos_neg.ne)
        · exact (Real.continuous_sin.comp continuous_norm).continuousAt.sub
            (continuous_norm.continuousAt.mul (Real.continuous_cos.comp continuous_norm).continuousAt)
        · exact ((continuous_norm.pow 3).mul continuous_const).continuousAt
      rcases lt_trichotomy ‖x‖ x1Root with hlt | hEq | hgt
      · have hev_g : g =ᶠ[nhds x] f := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
          simp only [g, f, hy.le, ↓reduceIte]
        exact hnum.congr hev_g.symm
      · have hfx : f x = 0 := by simp only [f, hEq, x1Root_sin_eq, sub_self, zero_div]
        have hgx : g x = 0 := by simp only [g, hEq, le_rfl, ↓reduceIte, x1Root_sin_eq, sub_self, zero_div]
        rw [Metric.continuousAt_iff] at hnum ⊢
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hnum ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        rw [hgx]
        by_cases hle : ‖y‖ ≤ x1Root
        · have hgy : g y = f y := by simp only [g, f, hle, ↓reduceIte]
          rw [hgy, ← hfx]
          exact hball hy
        · have hgy : g y = 0 := by simp only [g, hle, ↓reduceIte]
          simpa [hgy] using hε
      · have hev_g : g =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
          simp only [g, not_le.2 hy, ↓reduceIte]
        exact continuousAt_const.congr hev_g.symm
    exact (hg_cont.smul continuousAt_id).congr hev.symm

/-- **Proposition B.1(a)**: `uRad` is continuously differentiable (`ContDiff ℝ 1`) on all of `ℝ³`. -/
theorem contDiff_uRad : ContDiff ℝ 1 uRad := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_uRad x).differentiableAt, ?_⟩
  have heq : fderiv ℝ uRad = fun x => innerSL ℝ (gradURad x) :=
    funext fun x => (hasFDerivAt_uRad x).fderiv
  rw [heq]
  exact (innerSL ℝ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ).continuous.comp continuous_gradURad

end RadialMinimizerProfile

section ExactIntegrals

/-- 1D radial `L¹` integral: `∫₀^{x₁} r² u(r) dr = x₁³ / 3` (Prop. B.1(b) proof). -/
theorem integral_uRad1D_r2 :
    ∫ r in (0 : ℝ)..x1Root, r ^ 2 * uRad1D r = x1Root ^ 3 / 3 := by
  have hcongr : ∫ r in (0 : ℝ)..x1Root, r ^ 2 * uRad1D r
      = ∫ r in (0 : ℝ)..x1Root, (r ^ 2 - r * Real.sin r / Real.cos x1Root) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le x1Root_pos.le] at hr
    rcases hr with ⟨hr0, hr1⟩
    unfold uRad1D
    simp only [abs_of_nonneg hr0, hr1, ↓reduceIte]
    by_cases h0 : r = 0
    · subst h0; simp
    · rw [Real.sinc_of_ne_zero h0]; field_simp [h0, x1Root_cos_neg.ne]
  rw [hcongr]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) x1Root,
      HasDerivAt (fun t : ℝ => t ^ 3 / 3 - (Real.sin t - t * Real.cos t) / Real.cos x1Root)
        (r ^ 2 - r * Real.sin r / Real.cos x1Root) r := by
    intro r _
    have h1 := (hasDerivAt_pow 3 r).div_const 3
    have h2 := ((hasDerivAt_sin r).fun_sub ((hasDerivAt_id' r).fun_mul (hasDerivAt_cos r))).div_const
      (Real.cos x1Root)
    have h3 := h1.fun_sub h2
    convert h3 using 1; ring
  have hint : IntervalIntegrable (fun r : ℝ => r ^ 2 - r * Real.sin r / Real.cos x1Root)
      volume 0 x1Root :=
    ((continuous_id.pow 2).sub
      ((continuous_id.mul Real.continuous_sin).div_const _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, x1Root_sin_eq]
  simp

/-- 1D radial `L²` integral: `∫₀^{x₁} r² u(r)² dr = (5 / 6) x₁³` (Prop. B.1(b) proof). -/
theorem integral_uRad1D_sq_r2 :
    ∫ r in (0 : ℝ)..x1Root, r ^ 2 * (uRad1D r) ^ 2 = 5 / 6 * x1Root ^ 3 := by
  have hcongr : ∫ r in (0 : ℝ)..x1Root, r ^ 2 * (uRad1D r) ^ 2
      = ∫ r in (0 : ℝ)..x1Root,
          (r ^ 2 - 2 * r * Real.sin r / Real.cos x1Root + Real.sin r ^ 2 / Real.cos x1Root ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le x1Root_pos.le] at hr
    rcases hr with ⟨hr0, hr1⟩
    unfold uRad1D
    simp only [abs_of_nonneg hr0, hr1, ↓reduceIte]
    by_cases h0 : r = 0
    · subst h0; simp
    · rw [Real.sinc_of_ne_zero h0]; field_simp [h0, x1Root_cos_neg.ne]; ring
  rw [hcongr]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) x1Root,
      HasDerivAt (fun t : ℝ => t ^ 3 / 3 - 2 * (Real.sin t - t * Real.cos t) / Real.cos x1Root
          + (t / 2 - Real.sin (2 * t) / 4) / Real.cos x1Root ^ 2)
        (r ^ 2 - 2 * r * Real.sin r / Real.cos x1Root + Real.sin r ^ 2 / Real.cos x1Root ^ 2) r := by
    intro r _
    have h1 := (hasDerivAt_pow 3 r).div_const 3
    have h2 := (((hasDerivAt_sin r).fun_sub ((hasDerivAt_id' r).fun_mul (hasDerivAt_cos r))).const_mul 2).div_const
      (Real.cos x1Root)
    have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 r := by
      simpa using (hasDerivAt_id' r).const_mul 2
    have hsin2d : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * r) * 2) r := by
      simpa [Function.comp_def] using (hasDerivAt_sin (2 * r)).comp r h2t
    have h3 := (((hasDerivAt_id' r).div_const 2).fun_sub
      (hsin2d.div_const 4)).div_const (Real.cos x1Root ^ 2)
    have hall := (h1.fun_sub h2).fun_add h3
    convert hall using 1
    have hcos2 : Real.cos (2 * r) = 1 - 2 * Real.sin r ^ 2 := by
      linarith [Real.cos_two_mul' r, Real.sin_sq_add_cos_sq r]
    rw [hcos2]; field_simp [x1Root_cos_neg.ne]; ring
  have hint : IntervalIntegrable (fun r : ℝ =>
      r ^ 2 - 2 * r * Real.sin r / Real.cos x1Root + Real.sin r ^ 2 / Real.cos x1Root ^ 2)
      volume 0 x1Root :=
    (((continuous_id.pow 2).sub
      (((continuous_const.mul continuous_id).mul Real.continuous_sin).div_const _)).add
      ((Real.continuous_sin.pow 2).div_const _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin2 : Real.sin (2 * x1Root) = 2 * x1Root * Real.cos x1Root ^ 2 := by
    rw [Real.sin_two_mul, x1Root_sin_eq]; ring
  have hpyth : 1 - Real.cos x1Root ^ 2 = x1Root ^ 2 * Real.cos x1Root ^ 2 := by
    have h := Real.sin_sq_add_cos_sq x1Root
    rw [x1Root_sin_eq] at h
    nlinarith
  rw [x1Root_sin_eq, hsin2]
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, zero_mul, sub_self,
    mul_zero, add_zero, sub_zero]
  have hnum : (x1Root / 2 - 2 * x1Root * Real.cos x1Root ^ 2 / 4) / Real.cos x1Root ^ 2
      = x1Root ^ 3 / 2 := by
    have h1 : x1Root / 2 - 2 * x1Root * Real.cos x1Root ^ 2 / 4
        = x1Root / 2 * (1 - Real.cos x1Root ^ 2) := by ring
    rw [h1, hpyth]
    field_simp [x1Root_cos_neg.ne]
  rw [hnum]; ring

/-- 1D radial kinetic integral: `∫₀^{x₁} r² u'(r)² dr = x₁³ / 2` (Prop. B.1(b) proof). -/
theorem integral_uRad1D_deriv_sq_r2 :
    ∫ r in (0 : ℝ)..x1Root, r ^ 2 * (uRad1DDeriv r) ^ 2 = x1Root ^ 3 / 2 := by
  let F : ℝ → ℝ := fun r =>
    (-Real.sinc r * Real.sin r + r / 2 + Real.sin (2 * r) / 4) / Real.cos x1Root ^ 2
  -- Continuous antiderivative `F` on `[0, x₁]` with `F' = r² (uRad1DDeriv r)²` on `(0, x₁]`, and at `0`!
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) x1Root,
      HasDerivAt F (r ^ 2 * (uRad1DDeriv r) ^ 2) r := by
    intro r hr
    rw [Set.uIcc_of_le x1Root_pos.le] at hr
    rcases hr with ⟨hr0, hr1⟩
    by_cases h0 : r = 0
    · subst h0
      have hrhs : (0 : ℝ) ^ 2 * (uRad1DDeriv 0) ^ 2 = 0 := by simp
      rw [hrhs]
      -- At `r = 0`: `F(h) = (-sinc(h) sin(h) + h/2 + sin(2h)/4) / cos² x₁` satisfies `|F(h)| = O(h³)`.
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hF0 : F 0 = 0 := by simp [F]
      have hbound : ∀ᶠ h : ℝ in nhdsWithin 0 ({0}ᶜ),
          ‖h⁻¹ • (F (0 + h) - F 0)‖ ≤ 3 * |h| / Real.cos x1Root ^ 2 := by
        have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h ⟨hlo, hhi⟩ hne
        have hne' : h ≠ 0 := hne
        rw [zero_add, hF0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
        have hFh : F h = (-Real.sin h ^ 2 / h + h / 2 + Real.sin (2 * h) / 4) / Real.cos x1Root ^ 2 := by
          simp only [F, Real.sinc_of_ne_zero hne']; ring
        rw [hFh]
        have hrew : h⁻¹ * ((-Real.sin h ^ 2 / h + h / 2 + Real.sin (2 * h) / 4) / Real.cos x1Root ^ 2)
            = ((h ^ 2 - Real.sin h ^ 2) / h ^ 2 + (Real.sin (2 * h) - 2 * h) / (4 * h))
              / Real.cos x1Root ^ 2 := by
          field_simp [hne', x1Root_cos_neg.ne]; ring
        rw [hrew, abs_div, abs_of_pos (sq_pos_of_ne_zero x1Root_cos_neg.ne)]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        -- `|h² - sin² h| / h² ≤ |h|² / 3 ≤ |h|` and `|sin(2h) - 2h| / (4|h|) ≤ 2|h|² / 6 ≤ |h|`.
        have habs_h : 0 < |h| := abs_pos.2 hne'
        have habs_le1 : |h| ≤ 1 := abs_le.2 ⟨hlo.le, hhi.le⟩
        have hsin_h : |(|h| - Real.sin |h|)| ≤ |h| ^ 3 / 6 := abs_sub_sin_le habs_h.le
        have h1 : |(h ^ 2 - Real.sin h ^ 2) / h ^ 2| ≤ |h| := by
          rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hne')]
          have hsq : |h ^ 2 - Real.sin h ^ 2| = |(|h| - Real.sin |h|)| * (|h| + Real.sin |h|) := by
            have heq : h ^ 2 - Real.sin h ^ 2 = (|h| - Real.sin |h|) * (|h| + Real.sin |h|) := by
              rcases le_or_gt 0 h with hh0 | hh0
              · rw [abs_of_nonneg hh0]; ring
              · rw [abs_of_neg hh0, Real.sin_neg]; ring
            rw [heq, abs_mul, abs_of_nonneg (add_nonneg habs_h.le
              (Real.sin_nonneg_of_nonneg_of_le_pi habs_h.le (by linarith [Real.two_le_pi])))]
          rw [hsq, div_le_iff₀ (sq_pos_of_ne_zero hne')]
          have hadd : |h| + Real.sin |h| ≤ 2 * |h| := by linarith [Real.sin_le habs_h.le]
          have hprod : |(|h| - Real.sin |h|)| * (|h| + Real.sin |h|) ≤ (|h| ^ 3 / 6) * (2 * |h|) :=
            mul_le_mul hsin_h hadd (add_nonneg habs_h.le
              (Real.sin_nonneg_of_nonneg_of_le_pi habs_h.le (by linarith [Real.two_le_pi])))
              (by positivity)
          have hpow : |h| ^ 4 ≤ |h| ^ 3 := by
            have : |h| ^ 3 * |h| ≤ |h| ^ 3 * 1 := mul_le_mul_of_nonneg_left habs_le1 (by positivity)
            linarith [show |h| ^ 4 = |h| ^ 3 * |h| by ring]
          have hsq' : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
          rw [hsq']; nlinarith [pow_nonneg habs_h.le 3]
        have h2 : |(Real.sin (2 * h) - 2 * h) / (4 * h)| ≤ 2 * |h| := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have hsin2 : |Real.sin (2 * h) - 2 * h| ≤ (2 * |h|) ^ 3 / 6 := by
            rcases le_or_gt 0 h with hh0 | hh0
            · rw [abs_sub_comm, abs_of_nonneg hh0]
              exact abs_sub_sin_le (by linarith)
            · have hneg : |Real.sin (2 * h) - 2 * h| = |(-2 * h) - Real.sin (-2 * h)| := by
                rw [show (-2 : ℝ) * h = -(2 * h) by ring, Real.sin_neg]; congr 1; ring
              rw [hneg, abs_of_neg hh0]
              simpa [show 2 * -h = -2 * h by ring] using abs_sub_sin_le (r := -2 * h) (by linarith)
          rw [div_le_iff₀ (by positivity)]
          have hpow : |h| ^ 3 ≤ |h| ^ 2 := by
            have : |h| ^ 2 * |h| ≤ |h| ^ 2 * 1 := mul_le_mul_of_nonneg_left habs_le1 (by positivity)
            linarith [show |h| ^ 3 = |h| ^ 2 * |h| by ring]
          nlinarith [sq_nonneg |h|]
        calc |(h ^ 2 - Real.sin h ^ 2) / h ^ 2 + (Real.sin (2 * h) - 2 * h) / (4 * h)|
            ≤ |(h ^ 2 - Real.sin h ^ 2) / h ^ 2| + |(Real.sin (2 * h) - 2 * h) / (4 * h)| :=
              abs_add_le _ _
          _ ≤ 3 * |h| := by linarith
      have hlim : Tendsto (fun h : ℝ => 3 * |h| / Real.cos x1Root ^ 2)
          (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
        have hc : Continuous fun h : ℝ => 3 * |h| / Real.cos x1Root ^ 2 :=
          (continuous_const.mul continuous_abs).div_const _
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using h0
      exact squeeze_zero_norm' hbound hlim
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      have hev : F =ᶠ[nhds r] fun t =>
          (-Real.sin t ^ 2 / t + (t / 2 + Real.sin (2 * t) / 4)) / Real.cos x1Root ^ 2 := by
        filter_upwards [isOpen_ne.mem_nhds hrpos.ne'] with t ht
        simp only [F, Real.sinc_of_ne_zero ht]; ring
      have hd1 : HasDerivAt (fun t : ℝ => -Real.sin t ^ 2 / t)
          ((-(2 * Real.sin r * Real.cos r) * r - (-Real.sin r ^ 2) * 1) / r ^ 2) r := by
        have hnum : HasDerivAt (fun t : ℝ => -Real.sin t ^ 2) (-(2 * Real.sin r * Real.cos r)) r := by
          have := ((hasDerivAt_sin r).pow 2).neg
          convert this using 1; ring
        exact hnum.div (hasDerivAt_id' r) hrpos.ne'
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 r := by
        simpa using (hasDerivAt_id' r).const_mul 2
      have hsin2d : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * r) * 2) r := by
        simpa [Function.comp_def] using (hasDerivAt_sin (2 * r)).comp r h2t
      have hd2 : HasDerivAt (fun t : ℝ => t / 2 + Real.sin (2 * t) / 4)
          (1 / 2 + Real.cos (2 * r) * 2 / 4) r :=
        ((hasDerivAt_id' r).div_const 2).fun_add (hsin2d.div_const 4)
      have hd := (hd1.fun_add hd2).div_const (Real.cos x1Root ^ 2)
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have hdu : uRad1DDeriv r = (Real.sin r - r * Real.cos r) / (r ^ 2 * Real.cos x1Root) := by
        unfold uRad1DDeriv
        simp only [abs_of_pos hrpos, hr1, ↓reduceIte, hrpos.ne']
      rw [hdu, Real.cos_two_mul r]
      field_simp [hrpos.ne', x1Root_cos_neg.ne]; ring
  have hint : IntervalIntegrable (fun r : ℝ => r ^ 2 * (uRad1DDeriv r) ^ 2) volume 0 x1Root := by
    have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * (uRad1DDeriv r) ^ 2) (Set.Icc 0 x1Root) := by
      have heq : Set.EqOn (fun r : ℝ => r ^ 2 * (uRad1DDeriv r) ^ 2)
          (fun r : ℝ => (Real.sinc r - Real.cos r) ^ 2 / Real.cos x1Root ^ 2) (Set.Icc 0 x1Root) := by
        intro r ⟨hr0, hr1⟩
        unfold uRad1DDeriv
        simp only [abs_of_nonneg hr0, hr1, ↓reduceIte]
        by_cases h0 : r = 0
        · subst h0; simp
        · simp only [h0, ↓reduceIte, Real.sinc_of_ne_zero h0]; field_simp [h0, x1Root_cos_neg.ne]
      exact (((Real.continuous_sinc.sub Real.continuous_cos).pow 2).div_const _).continuousOn.congr heq
    exact hcont.intervalIntegrable_of_Icc x1Root_pos.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by simp [F]
  have hsin2 : Real.sin (2 * x1Root) = 2 * x1Root * Real.cos x1Root ^ 2 := by
    rw [Real.sin_two_mul, x1Root_sin_eq]; ring
  have hpyth : 1 - Real.cos x1Root ^ 2 = x1Root ^ 2 * Real.cos x1Root ^ 2 := by
    have h := Real.sin_sq_add_cos_sq x1Root
    rw [x1Root_sin_eq] at h
    nlinarith
  rw [hF0, sub_zero]
  simp only [F, Real.sinc_of_ne_zero x1Root_pos.ne', x1Root_sin_eq, hsin2]
  have hnum : -(x1Root * Real.cos x1Root / x1Root) * (x1Root * Real.cos x1Root)
      + x1Root / 2 + 2 * x1Root * Real.cos x1Root ^ 2 / 4
      = x1Root / 2 * (1 - Real.cos x1Root ^ 2) := by
    field_simp [x1Root_pos.ne']; ring
  rw [hnum, hpyth]
  field_simp [x1Root_cos_neg.ne]

/-- Exact 3D `L¹` integral of `uRad`: `∫ x : Vec3, uRad x = (4π / 3) x₁³`. -/
theorem integral_uRad_L1 : ∫ x : Vec3, uRad x = 4 * π / 3 * x1Root ^ 3 := by
  change ∫ x : Vec3, uRad1D ‖x‖ = _
  rw [integral_fun_norm_vec3 x1Root_pos.le (fun r hr => uRad1D_eq_zero_of_gt hr),
    integral_uRad1D_r2]
  ring

/-- Exact 3D `L²` norm squared of `uRad`: `∫ x : Vec3, (uRad x)² = (10π / 3) x₁³`. -/
theorem integral_uRad_L2_sq : ∫ x : Vec3, (uRad x) ^ 2 = 10 * π / 3 * x1Root ^ 3 := by
  exact (integral_fun_norm_vec3 (f := fun r => (uRad1D r) ^ 2) x1Root_pos.le
    (fun r hr => by simp [uRad1D_eq_zero_of_gt hr])).trans (by rw [integral_uRad1D_sq_r2]; ring)

/-- Exact 3D kinetic integral of `uRad`: `∫ x : Vec3, ‖gradURad x‖² = 2π x₁³`. -/
theorem integral_gradURad_L2_sq : ∫ x : Vec3, ‖gradURad x‖ ^ 2 = 2 * π * x1Root ^ 3 := by
  have hpt : (fun x : Vec3 => ‖gradURad x‖ ^ 2) = fun x : Vec3 => (uRad1DDeriv ‖x‖) ^ 2 := by
    funext x
    simp only [gradURad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hx0 : x = 0
    · subst hx0; simp [uRad1DDeriv]
    · have hnpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      unfold uRadSlope uRad1DDeriv
      split_ifs with hle h0
      · exact absurd h0 hnpos.ne'
      · field_simp [hnpos.ne', x1Root_cos_neg.ne]
      · ring
  rw [hpt]
  exact (integral_fun_norm_vec3 (f := fun r => (uRad1DDeriv r) ^ 2) x1Root_pos.le (fun r hr => by
      have h : uRad1DDeriv r = 0 := by
        unfold uRad1DDeriv; simp only [abs_of_pos (lt_trans x1Root_pos hr), not_le.2 hr, ↓reduceIte]
      simp [h])).trans (by rw [integral_uRad1D_deriv_sq_r2]; ring)

end ExactIntegrals

section NashAndF1Identities

/-- Exact 7th power of `F1Closed x` (reproved locally for `x > 0`). -/
private lemma F1Closed_pow_seven' {x : ℝ} (hx : 0 < x) :
    F1Closed x ^ 7 = (7 / 3 : ℝ) ^ 7 * (3 / 10) ^ 3 * (3 * π / 10) ^ 2 * x ^ 6 := by
  have hpi := pi_pos
  unfold F1Closed
  have h1 : ((3 / 10 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = (3 / 10 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : ((3 * π / 10) ^ (2 / 7 : ℝ)) ^ 7 = (3 * π / 10) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h3 : (x ^ (6 / 7 : ℝ)) ^ 7 = x ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  calc (7 / 3 * (3 / 10 : ℝ) ^ (3 / 7 : ℝ) * (3 * π / 10) ^ (2 / 7 : ℝ) * x ^ (6 / 7 : ℝ)) ^ 7
      = (7 / 3 : ℝ) ^ 7 * ((3 / 10 : ℝ) ^ (3 / 7 : ℝ)) ^ 7
          * ((3 * π / 10) ^ (2 / 7 : ℝ)) ^ 7 * (x ^ (6 / 7 : ℝ)) ^ 7 := by ring
    _ = _ := by rw [h1, h2, h3]

/-- Sharp 3D Nash constant `C_N = 5^(5/3) / (2^(2/3) * 3 * x₁² * (4π/3)^(2/3))`
(Proposition B.1(b), `prop:F1`). -/
noncomputable def nashConst3D : ℝ :=
  (5 : ℝ) ^ (5 / 3 : ℝ) /
    ((2 : ℝ) ^ (2 / 3 : ℝ) * 3 * x1Root ^ 2 * (4 * π / 3) ^ (2 / 3 : ℝ))

lemma nashConst3D_pos : 0 < nashConst3D := by
  unfold nashConst3D
  have hx := x1Root_pos
  have hpi := pi_pos
  positivity

/-- **Proposition B.1(b)**: Exact equality between the two expressions for `F[1]`:
`F1Closed x₁ = (7/4) (2/3)^(3/7) C_N^(-3/7)`. -/
theorem F1Closed_eq_nash_formula :
    F1Closed x1Root = (7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) * nashConst3D ^ (-3 / 7 : ℝ) := by
  have hx := x1Root_pos
  have hpi := pi_pos
  have hCN := nashConst3D_pos
  have hL_nn : 0 ≤ F1Closed x1Root := by unfold F1Closed; positivity
  have hR_nn : 0 ≤ (7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) * nashConst3D ^ (-3 / 7 : ℝ) := by
    positivity
  -- Compare 7th powers (exact rational/polynomial identity)!
  suffices h7 : (F1Closed x1Root) ^ 7
      = ((7 / 4 : ℝ) * (2 / 3 : ℝ) ^ (3 / 7 : ℝ) * nashConst3D ^ (-3 / 7 : ℝ)) ^ 7 by
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hR_nn h7.le)
      (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hL_nn h7.ge)
  rw [F1Closed_pow_seven' hx]
  have hCN3 : nashConst3D ^ (3 : ℕ)
      = 5 ^ 5 / (2 ^ 2 * 3 ^ 3 * x1Root ^ 6 * (4 * π / 3) ^ 2) := by
    unfold nashConst3D
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (5 ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
      ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((4 * π / 3) ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * π / 3)]
    norm_num
    ring
  have hpow23 : ((2 / 3 : ℝ) ^ (3 / 7 : ℝ)) ^ (7 : ℕ) = (2 / 3 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  have hpowCN : (nashConst3D ^ (-3 / 7 : ℝ)) ^ (7 : ℕ) = (nashConst3D ^ (3 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCN.le]
    norm_num [Real.rpow_neg hCN.le]
  rw [mul_pow, mul_pow, hpow23, hpowCN, hCN3]
  field_simp [hx.ne', hpi.ne']
  ring

/-- **Proposition B.1(b), Nash equality for `uRad`**:
`‖uRad‖₂^{10/3} = C_N ‖∇ uRad‖₂² ‖uRad‖₁^{4/3}`. -/
theorem uRad_nash_equality :
    (∫ x : Vec3, (uRad x) ^ 2) ^ (5 / 3 : ℝ)
      = nashConst3D * (∫ x : Vec3, ‖gradURad x‖ ^ 2) * (∫ x : Vec3, uRad x) ^ (4 / 3 : ℝ) := by
  have hx := x1Root_pos
  have hpi := pi_pos
  have hCN := nashConst3D_pos
  rw [integral_uRad_L2_sq, integral_gradURad_L2_sq, integral_uRad_L1]
  have hL_nn : 0 ≤ (10 * π / 3 * x1Root ^ 3) ^ (5 / 3 : ℝ) := by positivity
  have hR_nn : 0 ≤ nashConst3D * (2 * π * x1Root ^ 3) * (4 * π / 3 * x1Root ^ 3) ^ (4 / 3 : ℝ) := by
    positivity
  -- Compare 3rd powers!
  suffices h3 : ((10 * π / 3 * x1Root ^ 3) ^ (5 / 3 : ℝ)) ^ (3 : ℕ)
      = (nashConst3D * (2 * π * x1Root ^ 3) * (4 * π / 3 * x1Root ^ 3) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) by
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hR_nn h3.le)
      (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hL_nn h3.ge)
  have hL3 : ((10 * π / 3 * x1Root ^ 3) ^ (5 / 3 : ℝ)) ^ (3 : ℕ)
      = (10 * π / 3 * x1Root ^ 3) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hR1 : ((4 * π / 3 * x1Root ^ 3) ^ (4 / 3 : ℝ)) ^ (3 : ℕ)
      = (4 * π / 3 * x1Root ^ 3) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hCN3 : nashConst3D ^ (3 : ℕ)
      = 5 ^ 5 / (2 ^ 2 * 3 ^ 3 * x1Root ^ 6 * (4 * π / 3) ^ 2) := by
    unfold nashConst3D
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (5 ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
      ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((4 * π / 3) ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * π / 3)]
    norm_num; ring
  rw [hL3]
  conv_rhs => rw [mul_pow, mul_pow, hCN3, hR1]
  field_simp [hx.ne', hpi.ne']
  ring

/-- Optimal scaling factor `t_*` satisfying `t_*^{7/2} = ‖uRad‖₂ = √((10π/3) x₁³)`. -/
noncomputable def uStarScale : ℝ :=
  ((10 * π / 3) * x1Root ^ 3) ^ (1 / 7 : ℝ)

lemma uStarScale_pos : 0 < uStarScale := by
  unfold uStarScale
  have hx := x1Root_pos
  have hpi := pi_pos
  positivity

/-- Normalized optimal trial function `u_* = t_*^{3/2} u(t_* ·) / ‖u‖₂` on `Vec3 = ℝ³`
(Proposition B.1(a),(b)). -/
noncomputable def uStar (x : Vec3) : ℝ :=
  uStarScale ^ (3 / 2 : ℝ) * uRad (uStarScale • x) / Real.sqrt (10 * π / 3 * x1Root ^ 3)

lemma uStar_nonneg (x : Vec3) : 0 ≤ uStar x := by
  unfold uStar
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg uStarScale_pos.le _) (uRad_nonneg _))
    (Real.sqrt_nonneg _)

lemma contDiff_uStar : ContDiff ℝ 1 uStar := by
  have hrew : uStar = fun x =>
      (uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)) * uRad (uStarScale • x) := by
    funext x; unfold uStar; ring
  have hsmul : ContDiff ℝ 1 (fun x : Vec3 => uStarScale • x) :=
    (uStarScale • ContinuousLinearMap.id ℝ Vec3).contDiff
  rw [hrew]
  exact contDiff_const.mul (contDiff_uRad.comp hsmul)

lemma hasCompactSupport_uStar : HasCompactSupport uStar := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Vec3) (x1Root / uStarScale)) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq, uStar] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hnorm : x1Root < ‖uStarScale • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos uStarScale_pos]
    exact (div_lt_iff₀ uStarScale_pos).1 hgt |> fun h => by linarith
  exact hx (by simp only [uRad_eq_zero_of_norm_gt hnorm, mul_zero, zero_div])

/-- Scaling change of variables on `Vec3 = ℝ³`: `∫ x, f (t • x) = (t³)⁻¹ ∫ x, f x` for `t > 0`. -/
private lemma integral_comp_smul_vec3 {t : ℝ} (ht : 0 < t) (f : Vec3 → ℝ) :
    ∫ x : Vec3, f (t • x) = (t ^ 3)⁻¹ * ∫ x : Vec3, f x := by
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3)) f t (hR := ht.le)]
  have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [hdim, smul_eq_mul]

/-- Exact `L²` normalization of `uStar`: `∫ x : Vec3, (uStar x)² = 1`. -/
theorem integral_uStar_L2_sq : ∫ x : Vec3, (uStar x) ^ 2 = 1 := by
  have ht := uStarScale_pos
  have hx := x1Root_pos
  have hpi := pi_pos
  have hN : 0 < 10 * π / 3 * x1Root ^ 3 := by positivity
  have hrew : (fun x : Vec3 => (uStar x) ^ 2)
      = fun x => (uStarScale ^ 3 / (10 * π / 3 * x1Root ^ 3)) * (uRad (uStarScale • x)) ^ 2 := by
    funext x
    unfold uStar
    rw [div_pow, mul_pow, Real.sq_sqrt hN.le, ← Real.rpow_natCast (uStarScale ^ _),
      ← Real.rpow_mul ht.le]
    norm_num; ring
  rw [hrew, integral_const_mul, integral_comp_smul_vec3 ht (fun y => (uRad y) ^ 2),
    integral_uRad_L2_sq]
  field_simp [ht.ne', hN.ne']

/-- Exact `L¹` integral of `uStar`: `∫ x : Vec3, uStar x = (4 / 7) F1Closed x₁`. -/
theorem integral_uStar_L1 : ∫ x : Vec3, uStar x = 4 / 7 * F1Closed x1Root := by
  have ht := uStarScale_pos
  have hx := x1Root_pos
  have hpi := pi_pos
  have hN : 0 < 10 * π / 3 * x1Root ^ 3 := by positivity
  have hrew : uStar = fun x =>
      (uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)) * uRad (uStarScale • x) := by
    funext x; unfold uStar; ring
  rw [hrew, integral_const_mul, integral_comp_smul_vec3 ht uRad, integral_uRad_L1]
  have hL_nn : 0 ≤ uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)
      * ((uStarScale ^ 3)⁻¹ * (4 * π / 3 * x1Root ^ 3)) := by
    positivity
  have hR_nn : 0 ≤ 4 / 7 * F1Closed x1Root := by unfold F1Closed; positivity
  suffices h7 : (uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)
      * ((uStarScale ^ 3)⁻¹ * (4 * π / 3 * x1Root ^ 3))) ^ 7
      = (4 / 7 * F1Closed x1Root) ^ 7 by
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hR_nn h7.le)
      (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hL_nn h7.ge)
  conv_rhs => rw [mul_pow, F1Closed_pow_seven' hx]
  have hcomb : uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)
      * ((uStarScale ^ 3)⁻¹ * (4 * π / 3 * x1Root ^ 3))
      = uStarScale ^ (-3 / 2 : ℝ) * (4 * π / 3 * x1Root ^ 3) / Real.sqrt (10 * π / 3 * x1Root ^ 3) := by
    have h1 : uStarScale ^ (3 / 2 : ℝ) * (uStarScale ^ 3)⁻¹ = uStarScale ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast uStarScale 3, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; norm_num
    calc uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)
          * ((uStarScale ^ 3)⁻¹ * (4 * π / 3 * x1Root ^ 3))
        = (uStarScale ^ (3 / 2 : ℝ) * (uStarScale ^ 3)⁻¹)
          * (4 * π / 3 * x1Root ^ 3) / Real.sqrt (10 * π / 3 * x1Root ^ 3) := by ring
      _ = _ := by rw [h1]
  rw [hcomb, div_pow, mul_pow]
  have ht7_div : (uStarScale ^ (-3 / 2 : ℝ)) ^ (7 : ℕ) / (Real.sqrt (10 * π / 3 * x1Root ^ 3)) ^ 7
      = ((10 * π / 3 * x1Root ^ 3) ^ 5)⁻¹ := by
    have h1 : (uStarScale ^ (-3 / 2 : ℝ)) ^ (7 : ℕ) = (10 * π / 3 * x1Root ^ 3) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      unfold uStarScale
      rw [← Real.rpow_mul hN.le]
      norm_num
    have h2 : (Real.sqrt (10 * π / 3 * x1Root ^ 3)) ^ (7 : ℕ)
        = (10 * π / 3 * x1Root ^ 3) ^ (7 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      norm_num
    rw [h1, h2, ← Real.rpow_sub hN]
    have hneg : (-3 / 2 : ℝ) - 7 / 2 = -(5 : ℝ) := by norm_num
    rw [hneg, Real.rpow_neg hN.le]
    norm_cast
  rw [mul_div_right_comm, ht7_div]
  field_simp [hx.ne', hpi.ne']

/-- Exact kinetic energy of `uStar`: `(1/2) ∫ ∑_k (∂_k uStar)² = (3/7) F1Closed x₁`. -/
theorem integral_grad_uStar_sq :
    (1 / 2 : ℝ) * ∫ x : Vec3, ∑ k : Fin 3, (fderiv ℝ uStar x (stdBasis k)) ^ 2
      = 3 / 7 * F1Closed x1Root := by
  have ht := uStarScale_pos
  have hx := x1Root_pos
  have hpi := pi_pos
  have hN : 0 < 10 * π / 3 * x1Root ^ 3 := by positivity
  -- Compute `∑ k, (fderiv ℝ uStar x (stdBasis k))² = (t_*^5 / N) * ‖gradURad (t_* • x)‖²`.
  have hpt : ∀ x : Vec3,
      ∑ k : Fin 3, (fderiv ℝ uStar x (stdBasis k)) ^ 2
        = (uStarScale ^ 5 / (10 * π / 3 * x1Root ^ 3)) * ‖gradURad (uStarScale • x)‖ ^ 2 := by
    intro x
    have hsmul : HasFDerivAt (fun y : Vec3 => uStarScale • y)
        (uStarScale • ContinuousLinearMap.id ℝ Vec3) x :=
      (ContinuousLinearMap.id ℝ Vec3).hasFDerivAt.const_smul uStarScale
    have hcomp : HasFDerivAt (fun y : Vec3 => uRad (uStarScale • y))
        ((innerSL ℝ (gradURad (uStarScale • x))).comp (uStarScale • ContinuousLinearMap.id ℝ Vec3)) x :=
      (hasFDerivAt_uRad (uStarScale • x)).comp x hsmul
    have hstar : HasFDerivAt uStar
        ((uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)) •
          ((innerSL ℝ (gradURad (uStarScale • x))).comp (uStarScale • ContinuousLinearMap.id ℝ Vec3))) x := by
      have h := hcomp.const_mul (uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3))
      have hrew : (fun y : Vec3 => (uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3))
          * uRad (uStarScale • y)) = uStar := by
        funext y; unfold uStar; ring
      rwa [hrew] at h
    rw [hstar.fderiv]
    have hcoord : ∀ k : Fin 3,
        (((uStarScale ^ (3 / 2 : ℝ) / Real.sqrt (10 * π / 3 * x1Root ^ 3)) •
          ((innerSL ℝ (gradURad (uStarScale • x))).comp (uStarScale • ContinuousLinearMap.id ℝ Vec3)))
          (stdBasis k)) ^ 2
          = (uStarScale ^ 5 / (10 * π / 3 * x1Root ^ 3)) * (gradURad (uStarScale • x) k) ^ 2 := by
      intro k
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_right,
        inner_stdBasis_right, smul_eq_mul]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hN.le, ← Real.rpow_natCast (uStarScale ^ _),
        ← Real.rpow_mul ht.le]
      norm_num; ring
    simp only [hcoord, ← Finset.mul_sum, ← norm_sq_vec]
  simp only [hpt]
  rw [integral_const_mul, integral_comp_smul_vec3 ht (fun y => ‖gradURad y‖ ^ 2),
    integral_gradURad_L2_sq]
  have hval : (1 / 2 : ℝ) * (uStarScale ^ 5 / (10 * π / 3 * x1Root ^ 3)
      * ((uStarScale ^ 3)⁻¹ * (2 * π * x1Root ^ 3)))
      = 3 / 10 * uStarScale ^ 2 := by
    field_simp [ht.ne', hx.ne', hpi.ne']
  rw [hval]
  have hL_nn : 0 ≤ 3 / 10 * uStarScale ^ 2 := by positivity
  have hR_nn : 0 ≤ 3 / 7 * F1Closed x1Root := by unfold F1Closed; positivity
  suffices h7 : (3 / 10 * uStarScale ^ 2) ^ 7 = (3 / 7 * F1Closed x1Root) ^ 7 by
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hR_nn h7.le)
      (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hL_nn h7.ge)
  rw [mul_pow, mul_pow, F1Closed_pow_seven' hx]
  have ht14 : (uStarScale ^ 2) ^ (7 : ℕ) = (10 * π / 3 * x1Root ^ 3) ^ 2 := by
    unfold uStarScale
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  rw [ht14]
  field_simp [hx.ne', hpi.ne']

/-- **Proposition B.1(b), exact energy evaluation of `u_*`**:
`(1/2) ∫ ‖∇ u_*‖² + ∫ |u_*| = F1Closed x₁`, providing an explicit `C¹_c(ℝ³)` minimizer witness
for `F[1] ≤ F1Closed x₁`. -/
theorem uStar_energy_eq_F1Closed :
    (1 / 2 : ℝ) * (∫ x : Vec3, ∑ k : Fin 3, (fderiv ℝ uStar x (stdBasis k)) ^ 2)
      + ∫ x : Vec3, |uStar x| = F1Closed x1Root := by
  have habs : (fun x : Vec3 => |uStar x|) = uStar :=
    funext fun x => abs_of_nonneg (uStar_nonneg x)
  rw [habs, integral_grad_uStar_sq, integral_uStar_L1]
  ring

/-- `uStar` belongs to `InH1` (with complex cast) and its weak gradient is its classical gradient. -/
theorem hasWeakGradOn_uStar :
    HasWeakGradOn Set.univ (fun x : Vec3 => (uStar x : ℂ))
      (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
        fderiv ℝ (fun y : Vec3 => (uStar y : ℂ)) x (stdBasis k)) := by
  have huC : ContDiff ℝ 1 (fun x : Vec3 => (uStar x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_uStar
  have hcsC : HasCompactSupport (fun x : Vec3 => (uStar x : ℂ)) :=
    hasCompactSupport_uStar.comp_left Complex.ofReal_zero
  have hmem1 : MemLp (fun x : Vec3 => (uStar x : ℂ)) 2 (volume.restrict Set.univ) :=
    (huC.continuous.memLp_of_hasCompactSupport hcsC).restrict Set.univ
  have hgrad_cont : Continuous fun x : Vec3 =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
        fderiv ℝ (fun y : Vec3 => (uStar y : ℂ)) x (stdBasis k) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun k => ?_)
    exact (huC.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgrad_cs : HasCompactSupport fun x : Vec3 =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
        fderiv ℝ (fun y : Vec3 => (uStar y : ℂ)) x (stdBasis k) := by
    refine HasCompactSupport.comp_left (g := fun L : Vec3 →L[ℝ] ℂ =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k => L (stdBasis k)) (hcsC.fderiv (𝕜 := ℝ)) ?_
    ext k; simp
  have hmem2 : MemLp (fun x : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun k =>
      fderiv ℝ (fun y : Vec3 => (uStar y : ℂ)) x (stdBasis k)) 2 (volume.restrict Set.univ) :=
    (hgrad_cont.memLp_of_hasCompactSupport hgrad_cs).restrict Set.univ
  exact HasWeakGradOn.of_contDiff huC hmem1 hmem2

end NashAndF1Identities

end PauliFierzUV.PaperI
