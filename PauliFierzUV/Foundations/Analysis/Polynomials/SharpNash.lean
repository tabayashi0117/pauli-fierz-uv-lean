import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.IMS.Localization
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.ChainRule
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.Foundations.Analysis.Sobolev.PolyaSzego
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sharp 3D Nash Inequality via Pólya–Szegő Rearrangement and Carlen–Loss Ball Splitting

This module proves the sharp 3D Nash inequality (Carlen–Loss 1993) for every `u ∈ H¹(ℝ³; ℂ) ∩ L¹(ℝ³; ℂ)`:
` (∫ ‖u‖²)^(5/3) ≤ nashConst3DAt x₁ * (∫ ‖∇u‖²) * (∫ ‖u‖)^(4/3) `,
where `x₁ ∈ (π, 3π/2)` is the first positive root of `sin x₁ = x₁ cos x₁` (`tan x₁ = x₁`), and
` nashConst3DAt x₁ = (5/3)^(5/3) * (3/2)^(2/3) / (x₁² * (4π/3)^(2/3)) `.

## Proof Structure (Zero Spectral Theory / Zero Geometric Measure Theory)
1. **1D Radial 3D Neumann Poincaré** (`radial_neumann_poincare_1d`): proved elementarily via the
   exact ground-state factorization with `G₁(r) = sin r - r cos r` (`G₁'(r) = r sin r > 0` on `(0, π)`,
   `G₁ > 0` on `(0, x₁)`, `G₁(x₁) = 0`), 1D FTC, and Cauchy–Schwarz.
2. **3D Polar Integration & Radial Smooth Mollification** (`radial_neumann_poincare_ball_H1`):
   using `MeasureTheory.integral_fun_norm_addHaar`, `EuclideanSpace.volume_ball_fin_three`, and an
   explicit `O(3)`-invariant smooth mollifier built from `Real.expNegInvGlue`.
3. **Carlen–Loss Optimal Ball Splitting** (`sharpNash_radial_decreasing`): for radially decreasing
   nonnegative `g ∈ H¹(ℝ³)`, splitting `ℝ³ = B_R ⊔ B_Rᶜ` and optimizing `R > 0`.
4. **Full `H¹ ∩ L¹` Sharp 3D Nash Inequality** (`sharpNash_3D`): combining diamagnetic reduction
   `u ↦ |u|`, nonnegative `C_c^∞` density (`exists_contDiff_hasCompactSupport_real_nonneg_approx_H1_L1`),
   and 3D Pólya–Szegő rearrangement (`exists_radial_decreasing_polya_szego`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal NNReal ContDiff Convolution

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Analysis.IMS

/-! ### Section 1: Explicit 3D Sharp Nash Constant -/

/-- Explicit sharp 3D Nash constant parameterized by the first positive root `x₁` of `tan x = x`. -/
def nashConst3DAt (x₁ : ℝ) : ℝ :=
  (5 / 3 : ℝ) ^ (5 / 3 : ℝ) * (3 / 2 : ℝ) ^ (2 / 3 : ℝ) /
    (x₁ ^ 2 * (4 * Real.pi / 3) ^ (2 / 3 : ℝ))

lemma nashConst3DAt_pos {x₁ : ℝ} (hx₁ : 0 < x₁) : 0 < nashConst3DAt x₁ := by
  unfold nashConst3DAt
  have hpi : 0 < 4 * Real.pi / 3 := by positivity
  positivity

/-- Exact cube identity matching the closed-form Carlen–Loss constant. -/
theorem nashConst3DAt_pow_three {x₁ : ℝ} (hx₁ : 0 < x₁) :
    nashConst3DAt x₁ ^ 3 =
      5 ^ 5 / (2 ^ 2 * 3 ^ 3 * x₁ ^ 6 * (4 * Real.pi / 3) ^ 2) := by
  unfold nashConst3DAt
  have hV : 0 < 4 * Real.pi / 3 := by positivity
  rw [div_pow, mul_pow, mul_pow]
  have h1 : ((5 / 3 : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) = (5 / 3 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((5 / 3 : ℝ) ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((3 / 2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (3 / 2 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : ((4 * Real.pi / 3) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (4 * Real.pi / 3) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((4 * Real.pi / 3) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hV.le]
    norm_num
  rw [h1, h2, h3]
  field_simp [hx₁.ne', hV.ne']

/-! ### Section 2: Elementary 1D Radial 3D Neumann Poincaré Inequality -/

/-- Radial Neumann ground-state cumulative weight `G₁(r) = sin r - r cos r`, satisfying
`G₁'(r) = r sin r`, `G₁(0) = 0`, and `G₁(x₁) = 0` when `sin x₁ = x₁ cos x₁`. -/
private def G1 (r : ℝ) : ℝ := Real.sin r - r * Real.cos r

private lemma hasDerivAt_G1 (r : ℝ) : HasDerivAt G1 (r * Real.sin r) r := by
  have h1 : HasDerivAt Real.sin (Real.cos r) r := Real.hasDerivAt_sin r
  have h2 : HasDerivAt (fun t : ℝ => t * Real.cos t) (1 * Real.cos r + r * (-Real.sin r)) r :=
    (hasDerivAt_id r).mul (Real.hasDerivAt_cos r)
  have h3 : HasDerivAt G1 (Real.cos r - (1 * Real.cos r + r * (-Real.sin r))) r := h1.sub h2
  convert h3 using 1
  ring

private lemma G1_zero : G1 0 = 0 := by simp [G1]

private lemma sin_ge_half_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r / 2 ≤ Real.sin r := by
  have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun s => Real.sin s - s / 2) (Real.cos t - 1 / 2) t :=
    fun t _ => (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const 2)
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos t - 1 / 2) volume 0 r :=
    (Real.continuous_cos.sub continuous_const).intervalIntegrable 0 r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..r, (Real.cos t - 1 / 2) := by
    refine intervalIntegral.integral_nonneg hr0 fun t ht => ?_
    have ht_lt : t < Real.pi / 3 := by linarith [Real.pi_gt_three, ht.2, hr1]
    have hcos : Real.cos (Real.pi / 3) < Real.cos t :=
      Real.strictAntiOn_cos ⟨ht.1, by linarith [Real.pi_gt_three, ht.2, hr1]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ ht_lt
    rw [Real.cos_pi_div_three] at hcos
    linarith
  simp only [Real.sin_zero, zero_div, sub_zero] at hftc
  linarith

private lemma G1_ge_cube_div_six {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r ^ 3 / 6 ≤ G1 r := by
  have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun s => G1 s - s ^ 3 / 6) (t * (Real.sin t - t / 2)) t := fun t _ => by
    have hpow : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 6)
    convert (hasDerivAt_G1 t).sub hpow using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t * (Real.sin t - t / 2)) volume 0 r :=
    (continuous_id.mul (Real.continuous_sin.sub (continuous_id.div_const 2))).intervalIntegrable 0 r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..r, t * (Real.sin t - t / 2) := by
    refine intervalIntegral.integral_nonneg hr0 fun t ht => ?_
    exact mul_nonneg ht.1 (by linarith [sin_ge_half_mul ht.1 (ht.2.trans hr1)])
  simp only [G1_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hftc
  linarith

private lemma G1_ge_near_x1 {x₁ : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    {r : ℝ} (hr_lo : Real.pi < r) (hr_hi : r ≤ x₁) :
    r * Real.sin (r - Real.pi) * (x₁ - r) ≤ G1 r := by
  have hG1_x1 : G1 x₁ = 0 := by unfold G1; linarith
  have hdiff : ∀ t ∈ Set.uIcc r x₁, HasDerivAt (fun s => -G1 s) (-t * Real.sin t) t := fun t _ => by
    have hneg : HasDerivAt (fun s => -G1 s) (-(t * Real.sin t)) t := (hasDerivAt_G1 t).neg
    convert hneg using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ => -t * Real.sin t) volume r x₁ :=
    (continuous_id.neg.mul Real.continuous_sin).intervalIntegrable r x₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
  rw [hG1_x1, neg_zero, zero_sub, neg_neg] at hftc
  have hle : ∫ _t in r..x₁, r * Real.sin (r - Real.pi) ≤ ∫ t in r..x₁, -t * Real.sin t := by
    refine intervalIntegral.integral_mono_on hr_hi intervalIntegrable_const hint fun t ht => ?_
    have hsin_eq : -Real.sin t = Real.sin (t - Real.pi) := by
      rw [Real.sin_sub_pi]
    have hsin_mono : Real.sin (r - Real.pi) ≤ Real.sin (t - Real.pi) := by
      refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ (by linarith [ht.1])
      · constructor <;> linarith [Real.pi_pos, hr_lo]
      · constructor <;> linarith [Real.pi_pos, ht.1, ht.2, hr_lo]
    have hsin_pos : 0 < Real.sin (r - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    calc r * Real.sin (r - Real.pi)
        ≤ t * Real.sin (r - Real.pi) := mul_le_mul_of_nonneg_right ht.1 hsin_pos.le
      _ ≤ t * Real.sin (t - Real.pi) := mul_le_mul_of_nonneg_left hsin_mono (by linarith [Real.pi_pos, ht.1])
      _ = -t * Real.sin t := by rw [← hsin_eq]; ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

private lemma G1_pos_of_mem_Ioo {x₁ : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < x₁) : 0 < G1 r := by
  by_cases hpi : r ≤ Real.pi
  · let a : ℝ := min r 1
    have ha_pos : 0 < a := lt_min hr0 zero_lt_one
    have ha_le1 : a ≤ 1 := min_le_right r 1
    have ha_ler : a ≤ r := min_le_left r 1
    have hGa : 0 < G1 a := lt_of_lt_of_le (by positivity) (G1_ge_cube_div_six ha_pos.le ha_le1)
    have hdiff : ∀ t ∈ Set.uIcc a r, HasDerivAt G1 (t * Real.sin t) t := fun t _ => hasDerivAt_G1 t
    have hint : IntervalIntegrable (fun t : ℝ => t * Real.sin t) volume a r :=
      (continuous_id.mul Real.continuous_sin).intervalIntegrable a r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint
    have hnn : 0 ≤ ∫ t in a..r, t * Real.sin t := by
      refine intervalIntegral.integral_nonneg ha_ler fun t ht => ?_
      exact mul_nonneg (ha_pos.le.trans ht.1)
        (Real.sin_nonneg_of_nonneg_of_le_pi (ha_pos.le.trans ht.1) (ht.2.trans hpi))
    linarith
  · push Not at hpi
    have hsin_pos : 0 < Real.sin (r - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hr_pos : 0 < r := Real.pi_pos.trans hpi
    have hsub_pos : 0 < x₁ - r := by linarith
    exact lt_of_lt_of_le (by positivity) (G1_ge_near_x1 hx₁_lo hx₁_hi hx₁_eq hpi hr1.le)

/-- 1D Cauchy–Schwarz for continuous functions on `[a, b]` (`a ≤ b`). -/
private lemma sq_integral_mul_le_interval {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    (∫ t in a..b, u t * v t) ^ 2 ≤ (∫ t in a..b, (u t) ^ 2) * (∫ t in a..b, (v t) ^ 2) := by
  have hu2 : IntervalIntegrable (fun t => (u t) ^ 2) volume a b :=
    (hu.pow 2).intervalIntegrable_of_Icc hab
  have hv2 : IntervalIntegrable (fun t => (v t) ^ 2) volume a b :=
    (hv.pow 2).intervalIntegrable_of_Icc hab
  have huv : IntervalIntegrable (fun t => u t * v t) volume a b :=
    (hu.mul hv).intervalIntegrable_of_Icc hab
  set A := ∫ t in a..b, (u t) ^ 2
  set B := ∫ t in a..b, u t * v t
  set C := ∫ t in a..b, (v t) ^ 2
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := fun s => by
    have hnn : 0 ≤ ∫ t in a..b, (s * u t + v t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : (fun t : ℝ => (s * u t + v t) ^ 2) =
        fun t => s ^ 2 * (u t) ^ 2 + (2 * s * (u t * v t) + (v t) ^ 2) := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add (hu2.const_mul _) ((huv.const_mul _).add hv2),
      intervalIntegral.integral_add (huv.const_mul _) hv2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hgt
    push Not at hgt
    have hB_ne : B ≠ 0 := fun h0 => by rw [h0, hA0] at hgt; norm_num at hgt
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0, mul_zero, zero_add] at hq
    have : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB_ne]
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hmul : A * ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    have hnn : 0 ≤ A * C - B ^ 2 := by rw [← hmul]; exact mul_nonneg hA_pos.le hq
    linarith

/-- Unit-scale 1D radial 3D Neumann Poincaré inequality on `[0, x₁]` for zero-mean `C¹` functions. -/
private lemma radial_neumann_poincare_unit {x₁ : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hmean : ∫ r in (0 : ℝ)..x₁, r ^ 2 * g r = 0) :
    ∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2 ≤ ∫ r in (0 : ℝ)..x₁, r ^ 2 * (deriv g r) ^ 2 := by
  have hx₁_pos : 0 < x₁ := Real.pi_pos.trans hx₁_lo
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let G : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, t ^ 2 * g t
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (r ^ 2 * g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_pow 2 |>.mul hg_cont).intervalIntegrable 0 r)
      ((continuous_pow 2 |>.mul hg_cont).stronglyMeasurableAtFilter _ _)
      ((continuous_pow 2 |>.mul hg_cont).continuousAt)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun r => (hG_deriv r).continuousAt
  have hG_0 : G 0 = 0 := intervalIntegral.integral_same
  have hG_x1 : G x₁ = 0 := hmean
  -- Bound `|g t| ≤ Mg` on `[0, x₁]`.
  obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.continuousOn (s := Set.Icc 0 x₁))
  let Mg : ℝ := max Mg0 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) x₁, |g t| ≤ Mg := fun t ht =>
    (Real.norm_eq_abs _ ▸ hMg0 t ht).trans (le_max_left _ _)
  -- Quantitative bounds on `|G r|` near `0` and near `x₁`.
  have hG_bd0 : ∀ r ∈ Set.Icc (0 : ℝ) x₁, |G r| ≤ Mg * r ^ 3 / 3 := fun r hr => by
    have h1 : |∫ t in (0 : ℝ)..r, t ^ 2 * g t| ≤ ∫ t in (0 : ℝ)..r, t ^ 2 * Mg := by
      refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
      refine intervalIntegral.integral_mono_on hr.1
        ((continuous_pow 2 |>.mul hg_cont).norm.intervalIntegrable 0 r)
        ((continuous_pow 2 |>.mul continuous_const).intervalIntegrable 0 r) fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_left (hg_bd t ⟨ht.1, ht.2.trans hr.2⟩) (sq_nonneg t)
    have h2 : ∫ t in (0 : ℝ)..r, t ^ 2 * Mg = Mg * r ^ 3 / 3 := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      ring
    linarith
  have hG_bd1 : ∀ r ∈ Set.Icc (0 : ℝ) x₁, |G r| ≤ Mg * x₁ ^ 2 * (x₁ - r) := fun r hr => by
    have hsub : G r = -(∫ t in r..x₁, t ^ 2 * g t) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_pow 2 |>.mul hg_cont).intervalIntegrable (μ := volume) 0 r)
        ((continuous_pow 2 |>.mul hg_cont).intervalIntegrable (μ := volume) r x₁)
      change G r + ∫ t in r..x₁, t ^ 2 * g t = G x₁ at hadd
      linarith [hG_x1]
    rw [hsub, abs_neg]
    have h1 : |∫ t in r..x₁, t ^ 2 * g t| ≤ ∫ _t in r..x₁, Mg * x₁ ^ 2 := by
      refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hr.2).trans ?_
      refine intervalIntegral.integral_mono_on hr.2
        ((continuous_pow 2 |>.mul hg_cont).norm.intervalIntegrable r x₁)
        intervalIntegrable_const fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
      have ht_sq : t ^ 2 ≤ x₁ ^ 2 := pow_le_pow_left₀ (hr.1.trans ht.1) ht.2 2
      calc t ^ 2 * |g t| ≤ x₁ ^ 2 * Mg :=
            mul_le_mul ht_sq (hg_bd t ⟨hr.1.trans ht.1, ht.2⟩) (abs_nonneg _) (sq_nonneg _)
        _ = Mg * x₁ ^ 2 := mul_comm _ _
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  -- Define continuous `h(r) = G(r) / r` on `[0, x₁]`.
  let h : ℝ → ℝ := fun r => if r = 0 then 0 else G r / r
  have hh_cont : ContinuousOn h (Set.Icc 0 x₁) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ : ℝ := min 1 (Real.sqrt (3 * ε / (Mg + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
      refine ⟨δ, hδ_pos, fun t ht hdt => ?_⟩
      simp only [h, ↓reduceIte, Real.dist_eq, sub_zero] at hdt ⊢
      by_cases ht0 : t = 0
      · simp [ht0, hε]
      · simp only [ht0, ↓reduceIte, abs_div, abs_of_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))]
        have hgt : t > 0 := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htd : t < δ := by rwa [abs_of_pos hgt] at hdt
        have htd2 : t ^ 2 < 3 * ε / (Mg + 1) := by
          have h1 : t < Real.sqrt (3 * ε / (Mg + 1)) := htd.trans_le (min_le_right _ _)
          have h2 : t ^ 2 < (Real.sqrt (3 * ε / (Mg + 1))) ^ 2 :=
            pow_lt_pow_left₀ h1 hgt.le (by norm_num)
          rwa [Real.sq_sqrt (by positivity)] at h2
        have hG := hG_bd0 t ht
        have hdiv : |G t| / t ≤ Mg * t ^ 2 / 3 := by
          rw [div_le_iff₀ hgt]
          linarith [show Mg * t ^ 2 / 3 * t = Mg * t ^ 3 / 3 by ring]
        calc |G t| / t ≤ Mg * t ^ 2 / 3 := hdiv
          _ ≤ (Mg + 1) * t ^ 2 / 3 := by nlinarith [sq_nonneg t]
          _ < (Mg + 1) * (3 * ε / (Mg + 1)) / 3 := by
              have : (Mg + 1) * t ^ 2 < (Mg + 1) * (3 * ε / (Mg + 1)) :=
                mul_lt_mul_of_pos_left htd2 (by positivity)
              linarith
          _ = ε := by field_simp [(by positivity : Mg + 1 ≠ 0)]
    · have hne : r ≠ 0 := hr0
      have hc : ContinuousAt (fun t : ℝ => G t / t) r :=
        (hG_cont.continuousAt).div continuousAt_id hne
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [h, hne])
      have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hne)] with t ht
      simp [h, Set.mem_compl_singleton_iff.mp ht]
  -- Key step 1: `∫_0^{x₁} (h r)² ≤ ∫_0^{x₁} r² (g r)²` via ground-state factorization on `[ε, x₁ - ε]`.
  have hstep1 : ∫ r in (0 : ℝ)..x₁, (h r) ^ 2 ≤ ∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2 := by
    let B : ℝ → ℝ := fun r => (Real.sin r / (r * G1 r)) * (G r) ^ 2
    let c₀ : ℝ := (Real.pi + x₁) / 2
    have hc₀_lo : Real.pi < c₀ := by dsimp only [c₀]; linarith
    have hc₀_hi : c₀ < x₁ := by dsimp only [c₀]; linarith
    let δ₀ : ℝ := min 1 ((x₁ - Real.pi) / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by linarith)
    let εn : ℕ → ℝ := fun n => δ₀ / ((n : ℝ) + 2)
    have hεn_pos : ∀ n, 0 < εn n := fun n => by dsimp only [εn]; positivity
    have hεn_lt : ∀ n, εn n < δ₀ := fun n => by
      dsimp only [εn]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hεn_lim : Tendsto εn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
      simpa [εn, div_eq_mul_inv] using h1.const_mul δ₀
    have hsub_ineq : ∀ n : ℕ,
        B (x₁ - εn n) - B (εn n) ≤ ∫ r in (εn n)..(x₁ - εn n), (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) := by
      intro n
      have hlo : 0 < εn n := hεn_pos n
      have hhi : x₁ - εn n < x₁ := by linarith
      have hle_ep : εn n ≤ x₁ - εn n := by
        have h1 : εn n < (x₁ - Real.pi) / 2 := (hεn_lt n).trans_le (min_le_right _ _)
        linarith [Real.pi_pos]
      have hB_deriv : ∀ r ∈ Set.uIcc (εn n) (x₁ - εn n),
          HasDerivAt B (r ^ 2 * (g r) ^ 2 - (h r) ^ 2 -
            (r * g r - (Real.sin r / G1 r) * G r) ^ 2) r := by
        intro r hr
        rw [Set.uIcc_of_le hle_ep] at hr
        have hr_pos : 0 < r := hlo.trans_le hr.1
        have hr_lt : r < x₁ := hr.2.trans_lt hhi
        have hG1_pos : 0 < G1 r := G1_pos_of_mem_Ioo hx₁_lo hx₁_hi hx₁_eq hr_pos hr_lt
        have hrG1_ne : r * G1 r ≠ 0 := mul_ne_zero hr_pos.ne' hG1_pos.ne'
        have hd_denom : HasDerivAt (fun t => t * G1 t) (1 * G1 r + r * (r * Real.sin r)) r :=
          (hasDerivAt_id r).mul (hasDerivAt_G1 r)
        have hd_quot : HasDerivAt (fun t => Real.sin t / (t * G1 t))
            ((Real.cos r * (r * G1 r) - Real.sin r * (1 * G1 r + r * (r * Real.sin r))) /
              (r * G1 r) ^ 2) r :=
          (Real.hasDerivAt_sin r).div hd_denom hrG1_ne
        have hd_G2 : HasDerivAt (fun t => (G t) ^ 2) (2 * G r * (r ^ 2 * g r)) r := by
          have h1 : HasDerivAt (fun t => (G t) ^ 2) ((2 : ℕ) * G r ^ (2 - 1) * (r ^ 2 * g r)) r :=
            (hasDerivAt_pow 2 (G r)).comp r (hG_deriv r)
          convert h1 using 1; ring
        have hd_B := hd_quot.mul hd_G2
        convert hd_B using 1
        simp only [h, hr_pos.ne', ↓reduceIte]
        have hG1_def : G1 r = Real.sin r - r * Real.cos r := rfl
        field_simp [hr_pos.ne', hG1_pos.ne']
        rw [hG1_def]
        ring
      have hG1_ne_on : ∀ r ∈ Set.Icc (εn n) (x₁ - εn n), G1 r ≠ 0 := fun r hr =>
        (G1_pos_of_mem_Ioo hx₁_lo hx₁_hi hx₁_eq (hlo.trans_le hr.1) (hr.2.trans_lt hhi)).ne'
      have hcont_rhs : ContinuousOn (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2 -
          (r * g r - (Real.sin r / G1 r) * G r) ^ 2) (Set.Icc (εn n) (x₁ - εn n)) := by
        have h1 : ContinuousOn (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) (Set.Icc (εn n) (x₁ - εn n)) :=
          ((continuous_pow 2 |>.mul (hg_cont.pow 2)).continuousOn).sub
            ((hh_cont.mono fun r hr => ⟨hlo.le.trans hr.1, hr.2.trans hhi.le⟩).pow 2)
        have hG1_cont : Continuous G1 := Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)
        have h2 : ContinuousOn (fun r => (r * g r - (Real.sin r / G1 r) * G r) ^ 2)
            (Set.Icc (εn n) (x₁ - εn n)) :=
          ((continuous_id.mul hg_cont).continuousOn.sub
            ((Real.continuous_sin.continuousOn.div hG1_cont.continuousOn hG1_ne_on).mul hG_cont.continuousOn)).pow 2
        exact h1.sub h2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv
        (hcont_rhs.intervalIntegrable_of_Icc hle_ep)
      have hle_int : ∫ r in (εn n)..(x₁ - εn n),
          (r ^ 2 * (g r) ^ 2 - (h r) ^ 2 - (r * g r - (Real.sin r / G1 r) * G r) ^ 2) ≤
          ∫ r in (εn n)..(x₁ - εn n), (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) := by
        refine intervalIntegral.integral_mono_on hle_ep
          (hcont_rhs.intervalIntegrable_of_Icc hle_ep)
          ((((continuous_pow 2 |>.mul (hg_cont.pow 2)).continuousOn).sub
            ((hh_cont.mono fun r hr => ⟨hlo.le.trans hr.1, hr.2.trans hhi.le⟩).pow 2)).intervalIntegrable_of_Icc hle_ep)
          fun r _ => by linarith [sq_nonneg (r * g r - (Real.sin r / G1 r) * G r)]
      linarith
    -- Pass `n → ∞`: `B (εn n) → 0`, `B (x₁ - εn n) → 0`, and the integral tends to `∫_0^{x₁} (r² g² - h²)`.
    have hB0_lim : Tendsto (fun n => B (εn n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => (2 / 3) * Mg ^ 2 * (εn n) ^ 2) ?_ ?_
      · intro n
        have hr0 : 0 < εn n := hεn_pos n
        have hr1 : εn n ≤ 1 := (hεn_lt n).le.trans (min_le_left _ _)
        have hrx : εn n ≤ x₁ := hr1.trans (by linarith [Real.pi_gt_three])
        have hG1_lb : (εn n) ^ 3 / 6 ≤ G1 (εn n) := G1_ge_cube_div_six hr0.le hr1
        have hG1_pos : 0 < G1 (εn n) := lt_of_lt_of_le (by positivity) hG1_lb
        have hG_ub : |G (εn n)| ≤ Mg * (εn n) ^ 3 / 3 := hG_bd0 (εn n) ⟨hr0.le, hrx⟩
        have hsin_ub : |Real.sin (εn n)| ≤ 1 := Real.abs_sin_le_one _
        dsimp only [B]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos hr0 hG1_pos), abs_pow]
        have h1 : |Real.sin (εn n)| / (εn n * G1 (εn n)) ≤ 6 / (εn n) ^ 4 := by
          rw [div_le_div_iff₀ (mul_pos hr0 hG1_pos) (by positivity)]
          nlinarith [hG1_lb, hsin_ub, pow_nonneg hr0.le 4]
        have h2 : |G (εn n)| ^ 2 ≤ (Mg * (εn n) ^ 3 / 3) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hG_ub 2
        calc |Real.sin (εn n)| / (εn n * G1 (εn n)) * |G (εn n)| ^ 2
            ≤ (6 / (εn n) ^ 4) * (Mg * (εn n) ^ 3 / 3) ^ 2 :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = (2 / 3) * Mg ^ 2 * (εn n) ^ 2 := by field_simp [hr0.ne']; ring
      · have h0 : Tendsto (fun n => (2 / 3) * Mg ^ 2 * (εn n) ^ 2) atTop (𝓝 ((2 / 3) * Mg ^ 2 * (0 : ℝ) ^ 2)) :=
          (hεn_lim.pow 2).const_mul _
        simpa using h0
    have hB1_lim : Tendsto (fun n => B (x₁ - εn n)) atTop (𝓝 0) := by
      have hsc_pos : 0 < c₀ * Real.sin (c₀ - Real.pi) :=
        mul_pos (Real.pi_pos.trans hc₀_lo)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
      let C1 : ℝ := (Mg * x₁ ^ 2) ^ 2 / (c₀ * (c₀ * Real.sin (c₀ - Real.pi)))
      refine squeeze_zero_norm (a := fun n => C1 * εn n) ?_ ?_
      · intro n
        have hε_pos : 0 < εn n := hεn_pos n
        have hε_lt : εn n < (x₁ - Real.pi) / 2 := (hεn_lt n).trans_le (min_le_right _ _)
        set r := x₁ - εn n
        have hr_lo : c₀ < r := by dsimp only [r, c₀]; linarith
        have hr_pi : Real.pi < r := hc₀_lo.trans hr_lo
        have hr_le : r ≤ x₁ := by dsimp only [r]; linarith
        have hr_pos : 0 < r := Real.pi_pos.trans hr_pi
        have hsin_mono : Real.sin (c₀ - Real.pi) ≤ Real.sin (r - Real.pi) :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
        have hG1_lb : c₀ * Real.sin (c₀ - Real.pi) * εn n ≤ G1 r := by
          have h1 := G1_ge_near_x1 hx₁_lo hx₁_hi hx₁_eq hr_pi hr_le
          have hxr : x₁ - r = εn n := by dsimp only [r]; ring
          rw [hxr] at h1
          have hsin_c_pos : 0 < Real.sin (c₀ - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          have h2 : c₀ * Real.sin (c₀ - Real.pi) ≤ r * Real.sin (r - Real.pi) :=
            mul_le_mul hr_lo.le hsin_mono hsin_c_pos.le hr_pos.le
          exact (mul_le_mul_of_nonneg_right h2 hε_pos.le).trans h1
        have hG1_pos : 0 < G1 r := lt_of_lt_of_le (mul_pos hsc_pos hε_pos) hG1_lb
        have hG_ub : |G r| ≤ Mg * x₁ ^ 2 * εn n := by
          have h1 := hG_bd1 r ⟨hr_pos.le, hr_le⟩
          have hxr : x₁ - r = εn n := by dsimp only [r]; ring
          rwa [hxr] at h1
        have hsin_ub : |Real.sin r| ≤ 1 := Real.abs_sin_le_one _
        dsimp only [B]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos hr_pos hG1_pos), abs_pow]
        have h1 : |Real.sin r| / (r * G1 r) ≤ 1 / (c₀ * (c₀ * Real.sin (c₀ - Real.pi) * εn n)) := by
          rw [div_le_div_iff₀ (mul_pos hr_pos hG1_pos) (by positivity)]
          have hden : c₀ * (c₀ * Real.sin (c₀ - Real.pi) * εn n) ≤ r * G1 r :=
            mul_le_mul hr_lo.le hG1_lb (by positivity) hr_pos.le
          exact mul_le_mul hsin_ub hden (by positivity) zero_le_one
        have h2 : |G r| ^ 2 ≤ (Mg * x₁ ^ 2 * εn n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hG_ub 2
        calc |Real.sin r| / (r * G1 r) * |G r| ^ 2
            ≤ (1 / (c₀ * (c₀ * Real.sin (c₀ - Real.pi) * εn n))) * (Mg * x₁ ^ 2 * εn n) ^ 2 :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = C1 * εn n := by
              dsimp only [C1]
              have hc0_ne : c₀ ≠ 0 := (Real.pi_pos.trans hc₀_lo).ne'
              field_simp [hc0_ne, hsc_pos.ne', hε_pos.ne']
      · simpa using (hεn_lim.const_mul C1)
    have hdiff_cont : ContinuousOn (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) (Set.Icc 0 x₁) :=
      ((continuous_pow 2 |>.mul (hg_cont.pow 2)).continuousOn).sub (hh_cont.pow 2)
    have hF_lim : Tendsto (fun n => ∫ r in (εn n)..(x₁ - εn n), (r ^ 2 * (g r) ^ 2 - (h r) ^ 2))
        atTop (𝓝 (∫ r in (0 : ℝ)..x₁, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2))) := by
      let F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2)
      have hF_cont : ContinuousOn F (Set.Icc 0 x₁) := by
        have hint_full : IntervalIntegrable (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) volume 0 x₁ :=
          hdiff_cont.intervalIntegrable_of_Icc hx₁_pos.le
        obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
        intro s hs
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        let M1 := max M_f 0 + 1
        refine ⟨η / M1, div_pos hη (by positivity), fun t ht hdt => ?_⟩
        rw [Real.dist_eq] at hdt ⊢
        have hsub_F : F t - F s = ∫ r in s..t, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) := by
          have hi1 : IntervalIntegrable (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) volume 0 s :=
            (hdiff_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
          have hi2 : IntervalIntegrable (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) volume s t :=
            (hdiff_cont.mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable
          have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          change F s + ∫ r in s..t, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) = F t at h1
          linarith
        rw [hsub_F]
        have hbd : |∫ r in s..t, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2)| ≤ max M_f 0 * |t - s| := by
          refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_)
          have hr_mem : r ∈ Set.Icc 0 x₁ := Set.uIcc_subset_Icc hs ht (Set.Ioc_subset_Icc_self hr)
          exact (hM_f r hr_mem).trans (le_max_left _ _)
        calc |∫ r in s..t, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2)|
            ≤ max M_f 0 * |t - s| := hbd
          _ ≤ M1 * |t - s| := mul_le_mul_of_nonneg_right (by dsimp only [M1]; linarith) (abs_nonneg _)
          _ < M1 * (η / M1) := mul_lt_mul_of_pos_left hdt (by positivity)
          _ = η := mul_div_cancel₀ η (by positivity)
      have heq_n : ∀ n, ∫ r in (εn n)..(x₁ - εn n), (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) =
          F (x₁ - εn n) - F (εn n) := fun n => by
        have hε_le_x1 : εn n ≤ x₁ :=
          (hεn_lt n).le.trans ((min_le_left _ _).trans (by linarith [Real.pi_gt_three]))
        have hε_le_sub : εn n ≤ x₁ - εn n := by
          have := (hεn_lt n).trans_le (min_le_right _ _)
          linarith [Real.pi_pos]
        have hi1 : IntervalIntegrable (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) volume 0 (εn n) :=
          (hdiff_cont.mono (Set.Icc_subset_Icc le_rfl hε_le_x1)).intervalIntegrable_of_Icc (hεn_pos n).le
        have hi2 : IntervalIntegrable (fun r => r ^ 2 * (g r) ^ 2 - (h r) ^ 2) volume (εn n) (x₁ - εn n) :=
          (hdiff_cont.mono (Set.Icc_subset_Icc (hεn_pos n).le (by linarith [hεn_pos n]))).intervalIntegrable_of_Icc
            hε_le_sub
        have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        change F (εn n) + ∫ r in (εn n)..(x₁ - εn n), (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) = F (x₁ - εn n) at h1
        linarith
      simp_rw [heq_n]
      have ht1 : Tendsto (fun n => x₁ - εn n) atTop (𝓝[Set.Icc 0 x₁] x₁) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_nhds.sub hεn_lim, Eventually.of_forall fun n => ?_⟩
        have h1 : εn n < (x₁ - Real.pi) / 2 := (hεn_lt n).trans_le (min_le_right _ _)
        exact ⟨by linarith [Real.pi_pos], by linarith [hεn_pos n]⟩
      have ht0 : Tendsto εn atTop (𝓝[Set.Icc 0 x₁] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hεn_lim, Eventually.of_forall fun n => ?_⟩
        exact ⟨(hεn_pos n).le, (hεn_lt n).le.trans ((min_le_left _ _).trans (by linarith [Real.pi_gt_three]))⟩
      have hlim_diff := ((hF_cont x₁ ⟨hx₁_pos.le, le_rfl⟩).tendsto.comp ht1).sub
        ((hF_cont 0 ⟨le_rfl, hx₁_pos.le⟩).tendsto.comp ht0)
      have hF0 : F 0 = 0 := intervalIntegral.integral_same
      simpa [hF0] using hlim_diff
    have hlim_nn : 0 ≤ ∫ r in (0 : ℝ)..x₁, (r ^ 2 * (g r) ^ 2 - (h r) ^ 2) := by
      have hB_diff : Tendsto (fun n => B (x₁ - εn n) - B (εn n)) atTop (𝓝 0) := by
        simpa using hB1_lim.sub hB0_lim
      exact le_of_tendsto_of_tendsto' hB_diff hF_lim hsub_ineq
    have hi_rg2 : IntervalIntegrable (fun r : ℝ => r ^ 2 * (g r) ^ 2) volume 0 x₁ :=
      (continuous_pow 2 |>.mul (hg_cont.pow 2)).intervalIntegrable 0 x₁
    have hi_h2 : IntervalIntegrable (fun r : ℝ => (h r) ^ 2) volume 0 x₁ :=
      (hh_cont.pow 2).intervalIntegrable_of_Icc hx₁_pos.le
    rw [intervalIntegral.integral_sub hi_rg2 hi_h2] at hlim_nn
    linarith
  -- Key step 2: IBP `∫_0^{x₁} r² g² = -∫_0^{x₁} h(r) * (r * deriv g r)` + Cauchy–Schwarz!
  have hibp : ∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2 = -∫ r in (0 : ℝ)..x₁, h r * (r * deriv g r) := by
    have hdiff : ∀ r ∈ Set.uIcc (0 : ℝ) x₁,
        HasDerivAt (fun t => G t * g t) (r ^ 2 * (g r) ^ 2 + G r * deriv g r) r := fun r _ => by
      have h1 := (hG_deriv r).mul (hg.differentiable (by norm_num) r).hasDerivAt
      convert h1 using 1; ring
    have hi1 : IntervalIntegrable (fun r : ℝ => r ^ 2 * (g r) ^ 2) volume 0 x₁ :=
      (continuous_pow 2 |>.mul (hg_cont.pow 2)).intervalIntegrable 0 x₁
    have hi2 : IntervalIntegrable (fun r : ℝ => G r * deriv g r) volume 0 x₁ :=
      (hG_cont.mul hdg_cont).intervalIntegrable 0 x₁
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hi1.add hi2)
    rw [hG_x1, hG_0, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add hi1 hi2] at hftc
    have heq_G : ∫ r in (0 : ℝ)..x₁, G r * deriv g r = ∫ r in (0 : ℝ)..x₁, h r * (r * deriv g r) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      by_cases hr0 : r = 0
      · simp [hr0, hG_0, h]
      · simp only [h, hr0, ↓reduceIte]
        field_simp [hr0]
    linarith
  have hv_cont : ContinuousOn (fun r : ℝ => r * deriv g r) (Set.Icc 0 x₁) :=
    (continuous_id.mul hdg_cont).continuousOn
  have hcs := sq_integral_mul_le_interval hx₁_pos.le hh_cont hv_cont
  have hsq : (∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2) ^ 2 ≤
      (∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2) * (∫ r in (0 : ℝ)..x₁, r ^ 2 * (deriv g r) ^ 2) := by
    have hrhs_eq : ∫ r in (0 : ℝ)..x₁, (r * deriv g r) ^ 2 = ∫ r in (0 : ℝ)..x₁, r ^ 2 * (deriv g r) ^ 2 := by
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hrhs_eq] at hcs
    have hL : (∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2) ^ 2 =
        (∫ r in (0 : ℝ)..x₁, h r * (r * deriv g r)) ^ 2 := by
      rw [hibp, neg_sq]
    rw [hL]
    exact hcs.trans (mul_le_mul_of_nonneg_right hstep1
      (intervalIntegral.integral_nonneg hx₁_pos.le fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hI_nn : 0 ≤ ∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2 :=
    intervalIntegral.integral_nonneg hx₁_pos.le fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJ_nn : 0 ≤ ∫ r in (0 : ℝ)..x₁, r ^ 2 * (deriv g r) ^ 2 :=
    intervalIntegral.integral_nonneg hx₁_pos.le fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases hI_nn.eq_or_lt with h0 | hpos
  · linarith
  · nlinarith

/-- **1D Radial 3D Neumann Poincaré Inequality** on `[0, R]` for any `R > 0` and `f ∈ C¹(ℝ; ℝ)`. -/
theorem radial_neumann_poincare_1d {x₁ R : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    (hR : 0 < R) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * (f r - (3 / R ^ 3) * ∫ t in (0 : ℝ)..R, t ^ 2 * f t) ^ 2 ≤
      (R / x₁) ^ 2 * ∫ r in (0 : ℝ)..R, r ^ 2 * (deriv f r) ^ 2 := by
  have hx₁_pos : 0 < x₁ := Real.pi_pos.trans hx₁_lo
  let c : ℝ := R / x₁
  have hc_pos : 0 < c := div_pos hR hx₁_pos
  let fbar : ℝ := (3 / R ^ 3) * ∫ t in (0 : ℝ)..R, t ^ 2 * f t
  let g : ℝ → ℝ := fun r => f (c * r) - fbar
  have hg_cd : ContDiff ℝ 1 g := (hf.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hdg : ∀ r : ℝ, deriv g r = c * deriv f (c * r) := fun r => by
    have h1 : HasDerivAt (fun t : ℝ => c * t) c r := by simpa using (hasDerivAt_id r).const_mul c
    have h2 : HasDerivAt g (deriv f (c * r) * c) r :=
      ((hf.differentiable (by norm_num) (c * r)).hasDerivAt.comp r h1).sub_const fbar
    rw [h2.deriv]; ring
  have hchg : ∀ (φ : ℝ → ℝ), ∫ r in (0 : ℝ)..x₁, φ (c * r) = c⁻¹ * ∫ t in (0 : ℝ)..R, φ t := fun φ => by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := x₁) φ hc_pos.ne'
    have hmul0 : c * 0 = 0 := mul_zero c
    have hmul1 : c * x₁ = R := div_mul_cancel₀ R hx₁_pos.ne'
    rw [hmul0, hmul1] at h1
    simpa [smul_eq_mul] using h1
  have hmean : ∫ r in (0 : ℝ)..x₁, r ^ 2 * g r = 0 := by
    have hrew : (fun r : ℝ => r ^ 2 * g r) = fun r => c⁻¹ ^ 2 * ((c * r) ^ 2 * (f (c * r) - fbar)) := by
      ext r; dsimp only [g]; field_simp [hc_pos.ne']
    rw [hrew, intervalIntegral.integral_const_mul, hchg (fun t => t ^ 2 * (f t - fbar))]
    have hzero : ∫ t in (0 : ℝ)..R, t ^ 2 * (f t - fbar) = 0 := by
      have hsub : (fun t : ℝ => t ^ 2 * (f t - fbar)) = fun t => t ^ 2 * f t - t ^ 2 * fbar := by
        ext t; ring
      have hi1 : IntervalIntegrable (fun t : ℝ => t ^ 2 * f t) volume 0 R :=
        (continuous_pow 2 |>.mul hf.continuous).intervalIntegrable 0 R
      have hi2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * fbar) volume 0 R :=
        (continuous_pow 2 |>.mul continuous_const).intervalIntegrable 0 R
      rw [hsub, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_mul_const, integral_pow]
      dsimp only [fbar]
      field_simp [hR.ne']
      ring
    rw [hzero, mul_zero, mul_zero]
  have hunit := radial_neumann_poincare_unit hx₁_lo hx₁_hi hx₁_eq hg_cd hmean
  have hLHS : ∫ r in (0 : ℝ)..x₁, r ^ 2 * (g r) ^ 2 =
      c⁻¹ ^ 3 * ∫ t in (0 : ℝ)..R, t ^ 2 * (f t - fbar) ^ 2 := by
    have hrew : (fun r : ℝ => r ^ 2 * (g r) ^ 2) = fun r => c⁻¹ ^ 2 * ((c * r) ^ 2 * (f (c * r) - fbar) ^ 2) := by
      ext r; dsimp only [g]; field_simp [hc_pos.ne']
    rw [hrew, intervalIntegral.integral_const_mul, hchg (fun t => t ^ 2 * (f t - fbar) ^ 2)]
    ring
  have hRHS : ∫ r in (0 : ℝ)..x₁, r ^ 2 * (deriv g r) ^ 2 =
      c⁻¹ * ∫ t in (0 : ℝ)..R, t ^ 2 * (deriv f t) ^ 2 := by
    have hrew : (fun r : ℝ => r ^ 2 * (deriv g r) ^ 2) =
        fun r => (c * r) ^ 2 * (deriv f (c * r)) ^ 2 := by
      ext r; rw [hdg r]; ring
    rw [hrew, hchg (fun t => t ^ 2 * (deriv f t) ^ 2)]
  rw [hLHS, hRHS] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (pow_nonneg hc_pos.le 3)
  have h1 : c ^ 3 * (c⁻¹ ^ 3 * ∫ t in (0 : ℝ)..R, t ^ 2 * (f t - fbar) ^ 2) =
      ∫ t in (0 : ℝ)..R, t ^ 2 * (f t - fbar) ^ 2 := by
    field_simp [hc_pos.ne']
  have h2 : c ^ 3 * (c⁻¹ * ∫ t in (0 : ℝ)..R, t ^ 2 * (deriv f t) ^ 2) =
      c ^ 2 * ∫ t in (0 : ℝ)..R, t ^ 2 * (deriv f t) ^ 2 := by
    field_simp [hc_pos.ne']
  linarith

/-! ### Section 3: 3D Polar Integration, Radial Mollification, and Ball Neumann Poincaré -/

/-- Exact 3D Euclidean ball volume `volume.real (ball 0 R) = (4π / 3) R³` for `0 ≤ R`. -/
lemma volume_real_ball_zero_vec3 {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : Vec3) R) = (4 * Real.pi / 3) * R ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hR, ENNReal.toReal_ofReal (pow_nonneg hR 3),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- 3D polar coordinate integration on `Metric.ball (0 : Vec3) R` for `0 ≤ R`. -/
lemma integral_ball_fun_norm_vec3 {R : ℝ} (hR : 0 ≤ R) (F : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : Vec3) R, F ‖x‖ = 4 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ 2 * F r := by
  have h1 : ∫ x in Metric.ball (0 : Vec3) R, F ‖x‖ =
      ∫ x : Vec3, (Set.Iio R).indicator F ‖x‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : ‖x‖ < R
    · have hmem : x ∈ Metric.ball (0 : Vec3) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [hmem, Set.mem_Iio.mpr hx]
    · have hnot : x ∉ Metric.ball (0 : Vec3) R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [hnot, hx]
  rw [h1, MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3))
    (f := (Set.Iio R).indicator F)]
  have hdim : Module.finrank ℝ Vec3 = 3 := by simp [Vec3, Vec]
  rw [hdim, volume_real_ball_zero_vec3 zero_le_one, smul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    show ((3 : ℕ) : ℝ) * (4 * Real.pi / 3 * (1 : ℝ) ^ 3) = 4 * Real.pi by norm_num; ring]
  congr 1
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  have heq : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Iio R).indicator F y =
      ∫ y : ℝ, (Set.Ioo 0 R).indicator (fun r => r ^ 2 * F r) y := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy0 : 0 < y <;> by_cases hyR : y < R <;> simp [hy0, hyR, smul_eq_mul]
  exact heq

/-- Unnormalized manifestly radial `C_c^∞(ℝ³)` bump kernel supported in `closedBall 0 ε`. -/
private def rawRadialBump (ε : ℝ) (x : Vec3) : ℝ :=
  expNegInvGlue (1 - ‖x‖ ^ 2 / ε ^ 2)

private lemma rawRadialBump_contDiff (ε : ℝ) : ContDiff ℝ ∞ (rawRadialBump ε) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (ε ^ 2)))

private lemma rawRadialBump_nonneg (ε : ℝ) (x : Vec3) : 0 ≤ rawRadialBump ε x :=
  expNegInvGlue.nonneg _

private lemma rawRadialBump_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {x : Vec3} (hx : ε ≤ ‖x‖) :
    rawRadialBump ε x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h1 : ε ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hε.le hx 2
  have h2 : 1 ≤ ‖x‖ ^ 2 / ε ^ 2 := (one_le_div (pow_pos hε 2)).mpr h1
  linarith

private lemma rawRadialBump_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rawRadialBump ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) ε) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hx (rawRadialBump_eq_zero_of_le hε (not_le.mp hgt).le)

private lemma rawRadialBump_integral_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ x : Vec3, rawRadialBump ε x := by
  have hcont : Continuous (rawRadialBump ε) := (rawRadialBump_contDiff ε).continuous
  have hint : Integrable (rawRadialBump ε) volume :=
    hcont.integrable_of_hasCompactSupport (rawRadialBump_hasCompactSupport hε)
  have h0_pos : 0 < rawRadialBump ε 0 := by
    simp only [rawRadialBump, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero]
    exact expNegInvGlue.pos_of_pos zero_lt_one
  have hc0 := hcont.continuousAt (x := (0 : Vec3))
  rw [Metric.continuousAt_iff] at hc0
  obtain ⟨r, hr_pos, hr⟩ := hc0 (rawRadialBump ε 0 / 2) (half_pos h0_pos)
  have hmono : ∫ x in Metric.ball (0 : Vec3) r, (rawRadialBump ε 0 / 2) ≤
      ∫ x in Metric.ball (0 : Vec3) r, rawRadialBump ε x := by
    refine setIntegral_mono_on
      (integrableOn_const (C := rawRadialBump ε 0 / 2) (hs := measure_ball_lt_top.ne))
      hint.integrableOn Metric.isOpen_ball.measurableSet fun x hx => ?_
    have hdx : |rawRadialBump ε x - rawRadialBump ε 0| < rawRadialBump ε 0 / 2 := by
      simpa [Real.dist_eq] using hr (Metric.mem_ball.mp hx)
    linarith [(abs_lt.mp hdx).1]
  have hball_le : ∫ x in Metric.ball (0 : Vec3) r, rawRadialBump ε x ≤ ∫ x : Vec3, rawRadialBump ε x :=
    setIntegral_le_integral hint (Eventually.of_forall (rawRadialBump_nonneg ε))
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hvol_pos : 0 < volume.real (Metric.ball (0 : Vec3) r) := by
    rw [volume_real_ball_zero_vec3 hr_pos.le]; positivity
  linarith [mul_pos hvol_pos (half_pos h0_pos)]

/-- Normalized manifestly radial smooth mollifier `ρ_ε ∈ C_c^∞(ℝ³)` with `∫ ρ_ε = 1` and
`support ρ_ε ⊆ closedBall 0 ε`. -/
private def radialMoll (ε : ℝ) (x : Vec3) : ℝ :=
  (∫ y : Vec3, rawRadialBump ε y)⁻¹ * rawRadialBump ε x

private lemma radialMoll_contDiff (ε : ℝ) : ContDiff ℝ ∞ (radialMoll ε) :=
  contDiff_const.mul (rawRadialBump_contDiff ε)

private lemma radialMoll_nonneg {ε : ℝ} (hε : 0 < ε) (x : Vec3) : 0 ≤ radialMoll ε x :=
  mul_nonneg (inv_nonneg.mpr (rawRadialBump_integral_pos hε).le) (rawRadialBump_nonneg ε x)

private lemma radialMoll_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {x : Vec3} (hx : ε ≤ ‖x‖) :
    radialMoll ε x = 0 := by
  simp [radialMoll, rawRadialBump_eq_zero_of_le hε hx]

private lemma radialMoll_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialMoll ε) :=
  (rawRadialBump_hasCompactSupport hε).mul_left

private lemma radialMoll_integral {ε : ℝ} (hε : 0 < ε) : ∫ x : Vec3, radialMoll ε x = 1 := by
  unfold radialMoll
  rw [integral_const_mul, inv_mul_cancel₀ (rawRadialBump_integral_pos hε).ne']

private lemma radialMoll_radial (ε : ℝ) {x y : Vec3} (hxy : ‖x‖ = ‖y‖) :
    radialMoll ε x = radialMoll ε y := by
  simp [radialMoll, rawRadialBump, hxy]

/-- Radial convolution `(ρ_ε ⋆ f)(x) = ∫ y, ρ_ε(y) • f(x - y)`. -/
private def radialMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (f : Vec3 → E) : Vec3 → E :=
  (radialMoll ε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

private lemma radialMollify_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ε : ℝ) (f : Vec3 → E) (x : Vec3) :
    radialMollify ε f x = ∫ y : Vec3, radialMoll ε y • f (x - y) := by
  unfold radialMollify; rw [convolution_def]; rfl

private lemma radialMollify_apply_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ε : ℝ) (f : Vec3 → E) (x : Vec3) :
    radialMollify ε f x = ∫ y : Vec3, radialMoll ε (x - y) • f y := by
  unfold radialMollify; rw [convolution_eq_swap]; rfl

private lemma radialMollify_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {f : Vec3 → E} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (radialMollify ε f) :=
  (radialMoll_hasCompactSupport hε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (radialMoll_contDiff ε) hf

/-- Radial mollification preserves radial symmetry (via a single Householder reflection `reflLin`). -/
private lemma radialMollify_radial {ε : ℝ} {g : Vec3 → ℝ}
    (hg_rad : ∀ u v : Vec3, ‖u‖ = ‖v‖ → g u = g v) {x y : Vec3} (hxy : ‖x‖ = ‖y‖) :
    radialMollify ε g x = radialMollify ε g y := by
  by_cases hEq : x = y
  · rw [hEq]
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hEq
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
    let e : Vec3 := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hRx : reflLin he x = y := by
      rw [reflLin_apply]
      have h2ip : 2 * ⟪x, e⟫ = ‖x - y‖ := by
        dsimp only [e]
        rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
        have hsub_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
        field_simp [hpos.ne']
        rw [hxy] at hsub_sq ⊢
        linarith
      rw [h2ip]
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      abel
    have hmp : MeasurePreserving (reflLin he) volume volume :=
      (reflLin he).measurePreserving
    rw [radialMollify_apply, radialMollify_apply, ← hRx]
    simp_rw [smul_eq_mul]
    have hcomp := hmp.integral_comp' (f := (reflLin he).toHomeomorph.toMeasurableEquiv)
      (g := fun z : Vec3 => radialMoll ε z * g (reflLin he x - z))
    change ∫ z : Vec3, radialMoll ε (reflLin he z) * g (reflLin he x - reflLin he z) =
      ∫ z : Vec3, radialMoll ε z * g (reflLin he x - z) at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [radialMoll_radial ε (LinearIsometryEquiv.norm_map (reflLin he) z),
      ← map_sub (reflLin he), hg_rad (reflLin he (x - z)) (x - z)
        (LinearIsometryEquiv.norm_map (reflLin he) (x - z))]

/-- Weak gradient commutes with radial mollification on `ℝ³`. -/
private lemma gradC_radialMollify_eq {ε : ℝ} (hε : 0 < ε)
    {g : Vec3 → ℝ} {dg : Vec3 → Vec3C}
    (hg : HasWeakGradOn Set.univ (fun x => (g x : ℂ)) dg) (x : Vec3) :
    gradC (radialMollify ε g) x = radialMollify ε dg x := by
  let ρ : Vec3 → ℝ := radialMoll ε
  have hρ_cd : ContDiff ℝ ∞ ρ := radialMoll_contDiff ε
  have hρ_cs : HasCompactSupport ρ := radialMoll_hasCompactSupport hε
  have hg2 : MemLp (fun y => (g y : ℂ)) 2 volume := by simpa [Measure.restrict_univ] using hg.1
  have hdg2 : MemLp dg 2 volume := by simpa [Measure.restrict_univ] using hg.2.1
  have hg_loc : LocallyIntegrable g volume := by
    have hg_r2 : MemLp g 2 volume := by
      have h1 : (fun y => (g y : ℂ).re) = g := funext fun _ => Complex.ofReal_re _
      rw [← h1]
      exact Complex.reCLM.comp_memLp' hg2
    exact hg_r2.locallyIntegrable one_le_two
  have hdg_loc : LocallyIntegrable dg volume := hdg2.locallyIntegrable one_le_two
  ext i
  rw [gradC_apply]
  have hfd := hρ_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ_cd.of_le (by simp)) hg_loc x
  have happ := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis i)) hfd.fderiv
  have hL : fderiv ℝ (radialMollify ε g) x (stdBasis i) =
      ∫ y : Vec3, fderiv ℝ ρ (x - y) (stdBasis i) * g y := by
    rw [show radialMollify ε g = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g from rfl, happ,
      convolution_eq_swap]
    have hint_pre : Integrable (fun y : Vec3 =>
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vec3) (fderiv ℝ ρ (x - y)) (g y)) volume := by
      have hce := (hρ_cs.fderiv ℝ).convolutionExists_left
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vec3)
        (hρ_cd.continuous_fderiv (by simp)) hg_loc x
      simpa only [sub_sub_cancel] using hce.comp_sub_left x
    have heval := (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).integral_comp_comm hint_pre
    change (ContinuousLinearMap.apply ℝ ℝ (stdBasis i))
        (∫ y : Vec3, ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vec3)
          (fderiv ℝ ρ (x - y)) (g y)) = _
    rw [← heval]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  rw [hL]
  let φ : Vec3 → ℝ := fun y => ρ (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_contra hgt
    exact hy (radialMoll_eq_zero_of_le hε (not_le.mp hgt).le)
  have hφ_deriv : ∀ y : Vec3, fderiv ℝ φ y (stdBasis i) = -(fderiv ℝ ρ (x - y) (stdBasis i)) := fun y => by
    have h1 : HasFDerivAt (fun z : Vec3 => x - z) (0 - ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    have h2 := ((hρ_cd.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp y h1
    have hcomp : φ = ρ ∘ fun z => x - z := rfl
    rw [hcomp, h2.fderiv]; simp
  have hweak := hg.2.2 φ hφ_cd hφ_cs (Set.subset_univ _) i
  rw [Measure.restrict_univ] at hweak
  have hint_R : Integrable (fun y : Vec3 => fderiv ℝ ρ (x - y) (stdBasis i) * g y) volume := by
    have hce := (hρ_cs.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vec3)
      (hρ_cd.continuous_fderiv (by simp)) hg_loc x
    have hint_pre : Integrable (fun y : Vec3 =>
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vec3) (fderiv ℝ ρ (x - y)) (g y)) volume := by
      simpa only [sub_sub_cancel] using hce.comp_sub_left x
    simpa using (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).integrable_comp hint_pre
  have hC_L : ((∫ y : Vec3, fderiv ℝ ρ (x - y) (stdBasis i) * g y : ℝ) : ℂ) =
      -∫ y : Vec3, (fderiv ℝ φ y (stdBasis i) : ℂ) * (g y : ℂ) := by
    have hof := (Complex.ofRealCLM.integral_comp_comm hint_R).symm
    change ((∫ y : Vec3, fderiv ℝ ρ (x - y) (stdBasis i) * g y : ℝ) : ℂ) =
      ∫ y : Vec3, ((fderiv ℝ ρ (x - y) (stdBasis i) * g y : ℝ) : ℂ) at hof
    rw [hof, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [hφ_deriv y]; push_cast; ring
  have hC_R : (radialMollify ε dg x) i = ∫ y : Vec3, (φ y : ℂ) * dg y i := by
    rw [radialMollify_apply_swap]
    have hint_dg : Integrable (fun y : Vec3 => ρ (x - y) • dg y) volume := by
      have hce := hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd.continuous hdg_loc x
      convert hce.comp_sub_left x using 1
      ext y; simp
    have hproj := (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ |>.integral_comp_comm hint_dg
    change ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)
        (∫ y : Vec3, ρ (x - y) • dg y) = _
    rw [← hproj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [φ, Complex.real_smul]
  rw [hC_L, hC_R, hweak, neg_neg]

/-- Young / Jensen `L²` contraction for radial mollification:
`∫ ‖radialMollify ε v x‖² ≤ ∫ ‖v x‖²` for every `v ∈ L²(ℝ³; E)`. -/
private lemma integral_norm_sq_radialMollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {v : Vec3 → E} (hv : MemLp v 2 volume) :
    ∫ x : Vec3, ‖radialMollify ε v x‖ ^ 2 ≤ ∫ x : Vec3, ‖v x‖ ^ 2 := by
  let ρ : Vec3 → ℝ := radialMoll ε
  have hρ_nn : ∀ y, 0 ≤ ρ y := radialMoll_nonneg hε
  have hρ_int : ∫ y : Vec3, ρ y = 1 := radialMoll_integral hε
  have hρ_cont : Continuous ρ := (radialMoll_contDiff ε).continuous
  have hρ_cs : HasCompactSupport ρ := radialMoll_hasCompactSupport hε
  have hρ_L1 : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_cs
  have hρ_L2 : MemLp ρ 2 volume := hρ_cont.memLp_of_hasCompactSupport hρ_cs
  obtain ⟨Mρ, hMρ⟩ := hρ_cont.bounded_above_of_compact_support hρ_cs
  have hMρ_nn : 0 ≤ max Mρ 0 := le_max_right _ _
  -- Pointwise Jensen bound `‖(ρ ⋆ v)(x)‖² ≤ ∫ y, ρ y * ‖v (x - y)‖²`.
  have hpt : ∀ x : Vec3, ‖radialMollify ε v x‖ ^ 2 ≤ ∫ y : Vec3, ρ y * ‖v (x - y)‖ ^ 2 := fun x => by
    have hv_sh : MemLp (fun y : Vec3 => v (x - y)) 2 volume :=
      hv.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have htri : ‖radialMollify ε v x‖ ≤ ∫ y : Vec3, ρ y * ‖v (x - y)‖ := by
      rw [radialMollify_apply]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (hρ_nn y)]
    have hlin_int : Integrable (fun y : Vec3 => ρ y * ‖v (x - y)‖) volume := by
      have hprod := hρ_L2.norm.integrable_mul hv_sh.norm
      refine hprod.congr (Eventually.of_forall fun y => ?_)
      dsimp only [Pi.mul_apply]; rw [Real.norm_of_nonneg (hρ_nn y)]
    have hsq_int : Integrable (fun y : Vec3 => ρ y * ‖v (x - y)‖ ^ 2) volume := by
      refine (hv_sh.norm.integrable_sq.const_mul (max Mρ 0)).mono'
        (hρ_cont.aestronglyMeasurable.mul (hv_sh.aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn y) (sq_nonneg _))]
      have hρ_le : ρ y ≤ max Mρ 0 :=
        (Real.norm_of_nonneg (hρ_nn y) ▸ hMρ y).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hρ_le (sq_nonneg _)
    set A : ℝ := ∫ y : Vec3, ρ y * ‖v (x - y)‖
    have hquad : 0 ≤ ∫ y : Vec3, ρ y * (‖v (x - y)‖ - A) ^ 2 :=
      integral_nonneg fun y => mul_nonneg (hρ_nn y) (sq_nonneg _)
    have hexp : (fun y : Vec3 => ρ y * (‖v (x - y)‖ - A) ^ 2) =
        fun y => (ρ y * ‖v (x - y)‖ ^ 2 - 2 * A * (ρ y * ‖v (x - y)‖)) + A ^ 2 * ρ y := by
      ext y; ring
    have hsub_int : Integrable (fun y : Vec3 => ρ y * ‖v (x - y)‖ ^ 2 - 2 * A * (ρ y * ‖v (x - y)‖)) volume :=
      hsq_int.sub (hlin_int.const_mul _)
    rw [hexp, integral_add hsub_int (hρ_L1.const_mul _),
      integral_sub hsq_int (hlin_int.const_mul _), integral_const_mul, integral_const_mul,
      hρ_int, mul_one] at hquad
    have hcs : A ^ 2 ≤ ∫ y : Vec3, ρ y * ‖v (x - y)‖ ^ 2 := by nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  -- Joint integrability of `(x, y) ↦ ρ y * ‖v (x - y)‖²` on `volume.prod volume` via shear!
  let shear : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨u, y⟩ => by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hshear_mp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    refine ⟨shear.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply shear.measurable hs, Measure.prod_apply_symm hs,
      Measure.prod_apply_symm (shear.measurable hs)]
    refine lintegral_congr fun y => ?_
    have hpre : (fun x : Vec3 => (x, y)) ⁻¹' (shear ⁻¹' s) =
        (fun x : Vec3 => x + (-y)) ⁻¹' ((fun u : Vec3 => (u, y)) ⁻¹' s) := by
      ext x; simp [shear, sub_eq_add_neg]
    rw [hpre]
    exact (measurePreserving_add_right volume (-y)).measure_preimage
      (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  have hprod_int : Integrable (fun p : Vec3 × Vec3 => ρ p.2 * ‖v (p.1 - p.2)‖ ^ 2) (volume.prod volume) := by
    have hbase : Integrable (fun q : Vec3 × Vec3 => ‖v q.1‖ ^ 2 * ρ q.2) (volume.prod volume) :=
      hv.norm.integrable_sq.mul_prod hρ_L1
    have hcomp := (hshear_mp.integrable_comp_emb shear.measurableEmbedding).mpr hbase
    refine hcomp.congr (Eventually.of_forall fun p => ?_)
    change ‖v (p.1 - p.2)‖ ^ 2 * ρ p.2 = ρ p.2 * ‖v (p.1 - p.2)‖ ^ 2; ring
  have hint_rhs : Integrable (fun x : Vec3 => ∫ y : Vec3, ρ y * ‖v (x - y)‖ ^ 2) volume :=
    hprod_int.integral_prod_left
  have hint_lhs : Integrable (fun x : Vec3 => ‖radialMollify ε v x‖ ^ 2) volume := by
    have hcont : Continuous (radialMollify ε v) :=
      (radialMollify_contDiff hε (hv.locallyIntegrable one_le_two)).continuous
    refine hint_rhs.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  calc ∫ x : Vec3, ‖radialMollify ε v x‖ ^ 2
      ≤ ∫ x : Vec3, ∫ y : Vec3, ρ y * ‖v (x - y)‖ ^ 2 := integral_mono hint_lhs hint_rhs hpt
    _ = ∫ y : Vec3, ∫ x : Vec3, ρ y * ‖v (x - y)‖ ^ 2 := integral_integral_swap hprod_int
    _ = ∫ y : Vec3, ρ y * ∫ x : Vec3, ‖v (x - y)‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun y => integral_const_mul _ _)
    _ = ∫ y : Vec3, ρ y * ∫ u : Vec3, ‖v u‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; rw [integral_sub_right_eq_self (fun u => ‖v u‖ ^ 2) y]
    _ = (∫ y : Vec3, ρ y) * ∫ u : Vec3, ‖v u‖ ^ 2 := integral_mul_const _ _
    _ = ∫ u : Vec3, ‖v u‖ ^ 2 := by rw [hρ_int, one_mul]

/-- **3D Radial Ball Neumann Poincaré Inequality for continuous compactly supported radial `H¹`
functions** (upper-bounded by the full-space Dirichlet energy `∫_{ℝ³} ‖dg‖²`). -/
theorem radial_neumann_poincare_ball_H1 {x₁ R : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    (hR : 0 < R) {g : Vec3 → ℝ} {dg : Vec3 → Vec3C}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hg_rad : ∀ u v : Vec3, ‖u‖ = ‖v‖ → g u = g v)
    (hg_wg : HasWeakGradOn Set.univ (fun x => (g x : ℂ)) dg) :
    ∫ x in Metric.ball (0 : Vec3) R,
        (g x - (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
          ∫ y in Metric.ball (0 : Vec3) R, g y) ^ 2 ≤
      (R / x₁) ^ 2 * ∫ x : Vec3, ‖dg x‖ ^ 2 := by
  have hdg2 : MemLp dg 2 volume := by simpa [Measure.restrict_univ] using hg_wg.2.1
  have hg_loc : LocallyIntegrable g volume := hg_cont.locallyIntegrable
  have hV_eq : volume.real (Metric.ball (0 : Vec3) R) = (4 * Real.pi / 3) * R ^ 3 :=
    volume_real_ball_zero_vec3 hR.le
  have hV_pos : 0 < volume.real (Metric.ball (0 : Vec3) R) := by rw [hV_eq]; positivity
  -- First prove the bound for each radial mollification `g_ε = radialMollify ε g` (`ε > 0`).
  have hstep_eps : ∀ {ε : ℝ} (hε : 0 < ε),
      ∫ x in Metric.ball (0 : Vec3) R,
          (radialMollify ε g x - (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
            ∫ y in Metric.ball (0 : Vec3) R, radialMollify ε g y) ^ 2 ≤
        (R / x₁) ^ 2 * ∫ x : Vec3, ‖dg x‖ ^ 2 := by
    intro ε hε
    let gε : Vec3 → ℝ := radialMollify ε g
    have hgε_cd : ContDiff ℝ ∞ gε := radialMollify_contDiff hε hg_loc
    have hgε_rad : ∀ u v : Vec3, ‖u‖ = ‖v‖ → gε u = gε v := fun u v huv =>
      radialMollify_radial hg_rad huv
    let fε : ℝ → ℝ := fun r => gε (r • stdBasis 0)
    have hfε_cd : ContDiff ℝ 1 fε :=
      (hgε_cd.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
    have hgε_eq_fε : ∀ x : Vec3, gε x = fε ‖x‖ := fun x =>
      hgε_rad x (‖x‖ • stdBasis 0) (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_stdBasis, mul_one])
    -- Match 3D ball mean with 1D radial mean!
    have hmean_eq : (volume.real (Metric.ball (0 : Vec3) R))⁻¹ * ∫ y in Metric.ball (0 : Vec3) R, gε y =
        (3 / R ^ 3) * ∫ r in (0 : ℝ)..R, r ^ 2 * fε r := by
      have h1 : ∫ y in Metric.ball (0 : Vec3) R, gε y = 4 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ 2 * fε r := by
        simpa only [hgε_eq_fε] using integral_ball_fun_norm_vec3 hR.le fε
      rw [h1, hV_eq]
      field_simp [hR.ne', Real.pi_pos.ne']
    -- Pointwise radial derivative bound `|deriv fε ‖x‖|² ≤ ‖gradC gε x‖²` for `x ≠ 0`.
    have hderiv_le : ∀ x : Vec3, x ≠ 0 → (deriv fε ‖x‖) ^ 2 ≤ ‖gradC gε x‖ ^ 2 := by
      intro x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : Vec3 := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hev : (fun t : ℝ => gε (x + t • u)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => fε (‖x‖ + t) := by
        have hopen : IsOpen (Metric.ball (0 : ℝ) ‖x‖) := Metric.isOpen_ball
        have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ‖x‖ := by simp [hx_pos]
        filter_upwards [hopen.mem_nhds h0_mem] with t ht
        have ht_lt : |t| < ‖x‖ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have hsum_pos : 0 < ‖x‖ + t := by linarith [(abs_lt.mp ht_lt).1]
        have hx_eq : x + t • u = (‖x‖ + t) • u := by
          rw [add_smul]
          congr 1
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
        rw [hx_eq]
        have hnorm_eq : ‖(‖x‖ + t) • u‖ = ‖(‖x‖ + t) • stdBasis (0 : Fin 3)‖ := by
          rw [norm_smul, hu_norm, norm_smul, norm_stdBasis]
        exact hgε_rad _ _ hnorm_eq
      have hdL : HasDerivAt (fun t : ℝ => gε (x + t • u)) (fderiv ℝ gε x u) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add x
        have h0 : x + (0 : ℝ) • u = x := by simp
        have hfd0 : HasFDerivAt gε (fderiv ℝ gε x) (x + (0 : ℝ) • u) := by
          rw [h0]; exact ((hgε_cd.differentiable (by simp)) x).hasFDerivAt
        exact hfd0.comp_hasDerivAt 0 h1
      have hdR : HasDerivAt (fun t : ℝ => fε (‖x‖ + t)) (deriv fε ‖x‖) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ‖x‖ + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add ‖x‖
        have h2 : HasDerivAt (fun t : ℝ => fε (‖x‖ + t)) (deriv fε (‖x‖ + 0) * 1) 0 :=
          ((hfε_cd.differentiable (by norm_num) (‖x‖ + 0)).hasDerivAt).comp 0 h1
        rwa [add_zero, mul_one] at h2
      have hdeq : deriv fε ‖x‖ = fderiv ℝ gε x u :=
        (hdR.congr_of_eventuallyEq hev).unique hdL
      rw [hdeq]
      have hu_sum : u = ∑ i : Fin 3, (u i) • stdBasis i := by
        ext j; simp [Finset.sum_apply, stdBasis_apply]
      have hfd_sum : fderiv ℝ gε x u = ∑ i : Fin 3, (u i) * fderiv ℝ gε x (stdBasis i) := by
        conv_lhs => rw [hu_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
      rw [hfd_sum, norm_sq_vecC]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun i => u i) (fun i => fderiv ℝ gε x (stdBasis i))
      have hu_sq : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
        rw [← norm_sq_vec, hu_norm, one_pow]
      rw [hu_sq, one_mul] at hcs
      refine hcs.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gradC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1d := radial_neumann_poincare_1d hx₁_lo hx₁_hi hx₁_eq hR hfε_cd
    have hLHS_eq : ∫ x in Metric.ball (0 : Vec3) R,
        (gε x - (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
          ∫ y in Metric.ball (0 : Vec3) R, gε y) ^ 2 =
        4 * Real.pi * ∫ r in (0 : ℝ)..R,
          r ^ 2 * (fε r - (3 / R ^ 3) * ∫ t in (0 : ℝ)..R, t ^ 2 * fε t) ^ 2 := by
      rw [hmean_eq]
      simpa only [hgε_eq_fε] using integral_ball_fun_norm_vec3 hR.le
        (fun r => (fε r - (3 / R ^ 3) * ∫ t in (0 : ℝ)..R, t ^ 2 * fε t) ^ 2)
    have hRHS_eq : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ 2 * (deriv fε r) ^ 2 =
        ∫ x in Metric.ball (0 : Vec3) R, (deriv fε ‖x‖) ^ 2 :=
      (integral_ball_fun_norm_vec3 hR.le (fun r => (deriv fε r) ^ 2)).symm
    have hgrad_int_full : Integrable (fun x : Vec3 => ‖gradC gε x‖ ^ 2) volume := by
      have heq : (fun x : Vec3 => ‖gradC gε x‖ ^ 2) = fun x => ‖radialMollify ε dg x‖ ^ 2 :=
        funext fun x => by rw [gradC_radialMollify_eq hε hg_wg x]
      rw [heq]
      -- Directly from `MemLp` / boundedness via `integral_norm_sq_radialMollify_le` argument:
      have hcont_dg : Continuous (radialMollify ε dg) :=
        (radialMollify_contDiff hε (hdg2.locallyIntegrable one_le_two)).continuous
      -- Use `hgε_cd`? Actually `g` has compact support so `gε` has compact support!
      have hgε_cs : HasCompactSupport gε :=
        (radialMoll_hasCompactSupport hε).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_cs
      have hgrad_cs : HasCompactSupport (fun x : Vec3 => ‖gradC gε x‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact hgε_cs fun x hx => by
          by_contra hnot
          have hopen : IsOpen (tsupport gε)ᶜ := isClosed_tsupport gε |>.isOpen_compl
          have hev : gε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hfd0 : fderiv ℝ gε x = 0 :=
            ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
          have hg0 : gradC gε x = 0 := by ext i; simp [gradC_apply, hfd0]
          exact hx (by simp [hg0])
      exact (show Continuous (fun x : Vec3 => ‖radialMollify ε dg x‖ ^ 2) from
        hcont_dg.norm.pow 2).integrable_of_hasCompactSupport (heq ▸ hgrad_cs)
    have hball_le_full : ∫ x in Metric.ball (0 : Vec3) R, (deriv fε ‖x‖) ^ 2 ≤
        ∫ x : Vec3, ‖gradC gε x‖ ^ 2 := by
      have hint_df : IntegrableOn (fun x : Vec3 => (deriv fε ‖x‖) ^ 2) (Metric.ball 0 R) volume :=
        (((hfε_cd.continuous_deriv le_rfl).comp continuous_norm).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall
      have h1 : ∫ x in Metric.ball (0 : Vec3) R, (deriv fε ‖x‖) ^ 2 ≤
          ∫ x in Metric.ball (0 : Vec3) R, ‖gradC gε x‖ ^ 2 := by
        refine setIntegral_mono_ae_restrict hint_df hgrad_int_full.integrableOn ?_
        have h0_null : volume ({(0 : Vec3)} : Set Vec3) = 0 := measure_singleton 0
        have hne0 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Vec3) R)), x ≠ 0 := by
          rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
          filter_upwards [compl_mem_ae_iff.mpr h0_null] with x hx _
          exact Set.mem_compl_singleton_iff.mp hx
        filter_upwards [hne0] with x hx
        exact hderiv_le x hx
      exact h1.trans (setIntegral_le_integral hgrad_int_full (Eventually.of_forall fun _ => sq_nonneg _))
    have hcon : ∫ x : Vec3, ‖gradC gε x‖ ^ 2 ≤ ∫ x : Vec3, ‖dg x‖ ^ 2 := by
      have heq : (fun x : Vec3 => ‖gradC gε x‖ ^ 2) = fun x => ‖radialMollify ε dg x‖ ^ 2 :=
        funext fun x => by rw [gradC_radialMollify_eq hε hg_wg x]
      rw [heq]
      exact integral_norm_sq_radialMollify_le hε hdg2
    calc ∫ x in Metric.ball (0 : Vec3) R,
            (gε x - (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
              ∫ y in Metric.ball (0 : Vec3) R, gε y) ^ 2
        = 4 * Real.pi * ∫ r in (0 : ℝ)..R,
            r ^ 2 * (fε r - (3 / R ^ 3) * ∫ t in (0 : ℝ)..R, t ^ 2 * fε t) ^ 2 := hLHS_eq
      _ ≤ 4 * Real.pi * ((R / x₁) ^ 2 * ∫ r in (0 : ℝ)..R, r ^ 2 * (deriv fε r) ^ 2) :=
          mul_le_mul_of_nonneg_left h1d (by positivity)
      _ = (R / x₁) ^ 2 * (4 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ 2 * (deriv fε r) ^ 2) := by ring
      _ = (R / x₁) ^ 2 * ∫ x in Metric.ball (0 : Vec3) R, (deriv fε ‖x‖) ^ 2 := by rw [hRHS_eq]
      _ ≤ (R / x₁) ^ 2 * ∫ x : Vec3, ‖gradC gε x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hball_le_full (sq_nonneg _)
      _ ≤ (R / x₁) ^ 2 * ∫ x : Vec3, ‖dg x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcon (sq_nonneg _)
  -- Pass `ε_n = 1 / (n + 1) → 0⁺` via uniform convergence `radialMollify ε_n g → g`!
  let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεn_pos : ∀ n, 0 < εn n := fun n => by dsimp only [εn]; positivity
  have hunif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : Vec3, |radialMollify (εn n) g x - g x| ≤ η := by
    intro η hη
    have huc := hg_cs.uniformContinuous_of_continuous hg_cont
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn x => ?_⟩
    have hε_lt : εn n < δ := by
      dsimp only [εn]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      rw [div_lt_iff₀ hδ_pos] at h1
      linarith
    have hρ_nn := radialMoll_nonneg (hεn_pos n)
    have hρ_int := radialMoll_integral (hεn_pos n)
    have hρ_L1 : Integrable (radialMoll (εn n)) volume :=
      (radialMoll_contDiff (εn n)).continuous.integrable_of_hasCompactSupport
        (radialMoll_hasCompactSupport (hεn_pos n))
    have hint1 : Integrable (fun y : Vec3 => radialMoll (εn n) y * g (x - y)) volume :=
      ((radialMoll_contDiff (εn n)).continuous.mul
        (hg_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (radialMoll_hasCompactSupport (hεn_pos n)).mul_right
    have hint2 : Integrable (fun y : Vec3 => radialMoll (εn n) y * g x) volume := hρ_L1.mul_const (g x)
    have hdiff : radialMollify (εn n) g x - g x =
        ∫ y : Vec3, radialMoll (εn n) y * (g (x - y) - g x) := by
      rw [radialMollify_apply]
      have hgx : g x = ∫ y : Vec3, radialMoll (εn n) y * g x := by
        rw [integral_mul_const, hρ_int, one_mul]
      conv_lhs => rw [hgx]
      simpa only [smul_eq_mul, mul_sub] using (integral_sub hint1 hint2).symm
    rw [hdiff]
    have hmono : |∫ y : Vec3, radialMoll (εn n) y * (g (x - y) - g x)| ≤
        ∫ y : Vec3, radialMoll (εn n) y * η := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (hint1.sub hint2 |>.congr (Eventually.of_forall fun y => by simp [mul_sub])).norm
        (hρ_L1.mul_const η) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
      by_cases hy : ‖y‖ < εn n
      · have hdist : dist (x - y) x < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hy.trans hε_lt
        have hgy : |g (x - y) - g x| < η := by simpa [Real.dist_eq] using hδ hdist
        exact mul_le_mul_of_nonneg_left hgy.le (hρ_nn y)
      · rw [radialMoll_eq_zero_of_le (hεn_pos n) (not_lt.mp hy), zero_mul, zero_mul]
    rwa [integral_mul_const, hρ_int, one_mul] at hmono
  -- Uniform convergence implies convergence of the mean and of the variance integral on `ball 0 R`!
  have hmean_tend : Tendsto (fun n => (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
      ∫ y in Metric.ball (0 : Vec3) R, radialMollify (εn n) g y)
      atTop (𝓝 ((volume.real (Metric.ball (0 : Vec3) R))⁻¹ * ∫ y in Metric.ball (0 : Vec3) R, g y)) := by
    refine Tendsto.const_mul _ ?_
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := hunif (η / (volume.real (Metric.ball (0 : Vec3) R) + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hint_n : IntegrableOn (radialMollify (εn n) g) (Metric.ball 0 R) volume :=
      (radialMollify_contDiff (hεn_pos n) hg_loc).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall
    have hint_g : IntegrableOn g (Metric.ball 0 R) volume :=
      hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
        |>.mono_set Metric.ball_subset_closedBall
    rw [← integral_sub hint_n hint_g]
    have hle : |∫ y in Metric.ball (0 : Vec3) R, (radialMollify (εn n) g y - g y)| ≤
        volume.real (Metric.ball (0 : Vec3) R) * (η / (volume.real (Metric.ball (0 : Vec3) R) + 1)) := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      have h1 : ∫ y in Metric.ball (0 : Vec3) R, ‖radialMollify (εn n) g y - g y‖ ≤
          ∫ _y in Metric.ball (0 : Vec3) R, (η / (volume.real (Metric.ball (0 : Vec3) R) + 1)) := by
        refine setIntegral_mono_on (hint_n.sub hint_g).norm
          (integrableOn_const (C := η / (volume.real (Metric.ball (0 : Vec3) R) + 1))
            (hs := measure_ball_lt_top.ne))
          Metric.isOpen_ball.measurableSet fun y _ => Real.norm_eq_abs _ ▸ hN n hn y
      rwa [setIntegral_const, smul_eq_mul] at h1
    calc |∫ y in Metric.ball (0 : Vec3) R, (radialMollify (εn n) g y - g y)|
        ≤ volume.real (Metric.ball (0 : Vec3) R) * (η / (volume.real (Metric.ball (0 : Vec3) R) + 1)) := hle
      _ < (volume.real (Metric.ball (0 : Vec3) R) + 1) * (η / (volume.real (Metric.ball (0 : Vec3) R) + 1)) := by
          have : 0 < η / (volume.real (Metric.ball (0 : Vec3) R) + 1) := by positivity
          nlinarith
      _ = η := mul_div_cancel₀ η (by positivity)
  have hvar_tend : Tendsto (fun n => ∫ x in Metric.ball (0 : Vec3) R,
      (radialMollify (εn n) g x - (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
        ∫ y in Metric.ball (0 : Vec3) R, radialMollify (εn n) g y) ^ 2)
      atTop (𝓝 (∫ x in Metric.ball (0 : Vec3) R,
        (g x - (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
          ∫ y in Metric.ball (0 : Vec3) R, g y) ^ 2)) := by
    obtain ⟨Mg0, hMg0⟩ := hg_cont.bounded_above_of_compact_support hg_cs
    let Mg : ℝ := max Mg0 0
    have hg_bd : ∀ x : Vec3, |g x| ≤ Mg := fun x => (Real.norm_eq_abs _ ▸ hMg0 x).trans (le_max_left _ _)
    have hgn_bd : ∀ n x, |radialMollify (εn n) g x| ≤ Mg := fun n x => by
      rw [radialMollify_apply]
      have hρ_L1 : Integrable (radialMoll (εn n)) volume :=
        (radialMoll_contDiff (εn n)).continuous.integrable_of_hasCompactSupport
          (radialMoll_hasCompactSupport (hεn_pos n))
      have hint1 : Integrable (fun y : Vec3 => radialMoll (εn n) y * g (x - y)) volume :=
        ((radialMoll_contDiff (εn n)).continuous.mul
          (hg_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (radialMoll_hasCompactSupport (hεn_pos n)).mul_right
      have h1 : |∫ y : Vec3, radialMoll (εn n) y * g (x - y)| ≤ ∫ y : Vec3, radialMoll (εn n) y * Mg := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
        refine integral_mono hint1.norm (hρ_L1.mul_const Mg) fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialMoll_nonneg (hεn_pos n) y)]
        exact mul_le_mul_of_nonneg_left (hg_bd (x - y)) (radialMoll_nonneg (hεn_pos n) y)
      rw [integral_mul_const, radialMoll_integral (hεn_pos n), one_mul] at h1
      simpa only [smul_eq_mul] using h1
    have hmean_bd : ∀ n, |(volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
        ∫ y in Metric.ball (0 : Vec3) R, radialMollify (εn n) g y| ≤ Mg := fun n => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
      have hint_n : IntegrableOn (radialMollify (εn n) g) (Metric.ball 0 R) volume :=
        (radialMollify_contDiff (hεn_pos n) hg_loc).continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall
      have h1 : |∫ y in Metric.ball (0 : Vec3) R, radialMollify (εn n) g y| ≤
          ∫ _y in Metric.ball (0 : Vec3) R, Mg := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on hint_n.norm
          (integrableOn_const (C := Mg) (hs := measure_ball_lt_top.ne))
          Metric.isOpen_ball.measurableSet fun y _ => Real.norm_eq_abs _ ▸ hgn_bd n y
      rw [setIntegral_const, smul_eq_mul] at h1
      calc (volume.real (Metric.ball (0 : Vec3) R))⁻¹ *
              |∫ y in Metric.ball (0 : Vec3) R, radialMollify (εn n) g y|
          ≤ (volume.real (Metric.ball (0 : Vec3) R))⁻¹ * (volume.real (Metric.ball (0 : Vec3) R) * Mg) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hV_pos.le)
        _ = Mg := by field_simp [hV_pos.ne']
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * Mg) ^ 2)
      (fun n => (((radialMollify_contDiff (hεn_pos n) hg_loc).continuous.sub continuous_const).pow 2).aestronglyMeasurable)
      (integrableOn_const (C := (2 * Mg) ^ 2) (hs := measure_ball_lt_top.ne)) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact (abs_sub _ _).trans (by linarith [hgn_bd n x, hmean_bd n])
    · refine Eventually.of_forall fun x => ?_
      have hpt_x : Tendsto (fun n => radialMollify (εn n) g x) atTop (𝓝 (g x)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := hunif (η / 2) (half_pos hη)
        exact ⟨N, fun n hn => (Real.dist_eq _ _ ▸ hN n hn x).trans_lt (half_lt_self hη)⟩
      exact (hpt_x.sub hmean_tend).pow 2
  exact le_of_tendsto' hvar_tend fun n => hstep_eps (hεn_pos n)

/-! ### Section 4: Carlen–Loss Optimal Ball Splitting for Radially Decreasing `H¹` Functions -/

/-- **Sharp 3D Nash Inequality for Radially Decreasing Nonnegative `H¹(ℝ³)` Functions**
(Carlen–Loss ball splitting + optimal radius optimization). -/
theorem sharpNash_radial_decreasing {x₁ : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    {g : Vec3 → ℝ} {dg : Vec3 → Vec3C}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_dec : ∀ x y : Vec3, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hg_wg : HasWeakGradOn Set.univ (fun x => (g x : ℂ)) dg) :
    (∫ x : Vec3, (g x) ^ 2) ^ (5 / 3 : ℝ) ≤
      nashConst3DAt x₁ * (∫ x : Vec3, ‖dg x‖ ^ 2) * (∫ x : Vec3, g x) ^ (4 / 3 : ℝ) := by
  have hx₁_pos : 0 < x₁ := Real.pi_pos.trans hx₁_lo
  have hg_rad : ∀ u v : Vec3, ‖u‖ = ‖v‖ → g u = g v := fun u v huv =>
    le_antisymm (hg_dec v u huv.ge) (hg_dec u v huv.le)
  have hg_L1 : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg_sq_cs : HasCompactSupport (fun x : Vec3 => (g x) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hg_cs fun x hx =>
      subset_tsupport g fun h0 => hx (by simp [h0])
  have hg_L2 : Integrable (fun x : Vec3 => (g x) ^ 2) volume :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport hg_sq_cs
  set I₂ : ℝ := ∫ x : Vec3, (g x) ^ 2
  set K : ℝ := ∫ x : Vec3, ‖dg x‖ ^ 2
  set M : ℝ := ∫ x : Vec3, g x
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ => sq_nonneg _
  have hK_nn : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hM_nn : 0 ≤ M := integral_nonneg hg_nn
  -- Carlen–Loss splitting inequality for ANY radius `R > 0`:
  -- `I₂ ≤ (R / x₁)² K + ((4π / 3) R³)⁻¹ M²`.
  have hsplit : ∀ R : ℝ, 0 < R → I₂ ≤ (R / x₁) ^ 2 * K + M ^ 2 / ((4 * Real.pi / 3) * R ^ 3) := by
    intro R hR
    let B : Set Vec3 := Metric.ball (0 : Vec3) R
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hV_eq : volume.real B = (4 * Real.pi / 3) * R ^ 3 := volume_real_ball_zero_vec3 hR.le
    have hV_pos : 0 < volume.real B := by rw [hV_eq]; positivity
    set M₁ : ℝ := ∫ x in B, g x
    set M₂ : ℝ := ∫ x in Bᶜ, g x
    have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg hB_meas fun x _ => hg_nn x
    have hM₂_nn : 0 ≤ M₂ := setIntegral_nonneg hB_meas.compl fun x _ => hg_nn x
    have hM_sum : M₁ + M₂ = M := integral_add_compl hB_meas hg_L1
    have hI₂_sum : (∫ x in B, (g x) ^ 2) + ∫ x in Bᶜ, (g x) ^ 2 = I₂ :=
      integral_add_compl hB_meas hg_L2
    -- Inside `B`: Pythagoras `∫_B g² = ∫_B (g - ḡ)² + |B|⁻¹ M₁²` + Neumann Poincaré!
    let gbar : ℝ := (volume.real B)⁻¹ * M₁
    have hpyth : ∫ x in B, (g x) ^ 2 = (∫ x in B, (g x - gbar) ^ 2) + M₁ ^ 2 / volume.real B := by
      have hexp : (fun x : Vec3 => (g x - gbar) ^ 2) =
          fun x => (g x) ^ 2 - 2 * gbar * g x + gbar ^ 2 := by ext x; ring
      have hsub_on : IntegrableOn (fun x : Vec3 => (g x) ^ 2 - 2 * gbar * g x) B volume :=
        hg_L2.integrableOn.sub (hg_L1.integrableOn.const_mul _)
      rw [hexp, integral_add hsub_on (integrableOn_const (C := gbar ^ 2) (hs := measure_ball_lt_top.ne)),
        integral_sub hg_L2.integrableOn (hg_L1.integrableOn.const_mul _),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      dsimp only [gbar]
      field_simp [hV_pos.ne']
      ring
    have hpoinc : ∫ x in B, (g x - gbar) ^ 2 ≤ (R / x₁) ^ 2 * K :=
      radial_neumann_poincare_ball_H1 hx₁_lo hx₁_hi hx₁_eq hR hg_cont hg_cs hg_rad hg_wg
    -- Outside `B`: by radial monotonicity, `g y ≤ gbar` for every `y ∈ Bᶜ`!
    have hout_pt : ∀ y ∈ Bᶜ, g y ≤ gbar := fun y hy => by
      have hy_ge : R ≤ ‖y‖ := by
        simpa [B, Metric.mem_ball, dist_zero_right] using hy
      have h1 : ∫ _x in B, g y ≤ ∫ x in B, g x := by
        refine setIntegral_mono_on (integrableOn_const (C := g y) (hs := measure_ball_lt_top.ne))
          hg_L1.integrableOn hB_meas fun x hx => ?_
        have hx_lt : ‖x‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
        exact hg_dec x y (hx_lt.le.trans hy_ge)
      rw [setIntegral_const, smul_eq_mul] at h1
      dsimp only [gbar]
      rw [inv_mul_eq_div, le_div_iff₀' hV_pos]
      exact h1
    have hout_int : ∫ y in Bᶜ, (g y) ^ 2 ≤ M₁ * M₂ / volume.real B := by
      have h1 : ∫ y in Bᶜ, (g y) ^ 2 ≤ ∫ y in Bᶜ, gbar * g y := by
        refine setIntegral_mono_on hg_L2.integrableOn (hg_L1.integrableOn.const_mul gbar)
          hB_meas.compl fun y hy => ?_
        have := hout_pt y hy
        nlinarith [hg_nn y]
      rw [integral_const_mul] at h1
      have heq : gbar * M₂ = M₁ * M₂ / volume.real B := by dsimp only [gbar]; ring
      linarith
    have htail : M₁ ^ 2 / volume.real B + M₁ * M₂ / volume.real B ≤ M ^ 2 / volume.real B := by
      rw [← add_div, div_le_div_iff_of_pos_right hV_pos, ← hM_sum]
      nlinarith [hM₁_nn, hM₂_nn]
    rw [← hV_eq]
    linarith
  -- Handle degenerate cases `M = 0` or `K = 0`, then optimize `R > 0` for `M > 0, K > 0`.
  by_cases hI₂_zero : I₂ = 0
  · rw [hI₂_zero, Real.zero_rpow (by norm_num)]
    have hCN : 0 ≤ nashConst3DAt x₁ := (nashConst3DAt_pos hx₁_pos).le
    positivity
  · have hI₂_pos : 0 < I₂ := lt_of_le_of_ne hI₂_nn (Ne.symm hI₂_zero)
    have hM_pos : 0 < M := by
      by_contra hM0
      have hMeq : M = 0 := le_antisymm (not_lt.mp hM0) hM_nn
      have hle := hsplit 1 zero_lt_one
      -- Actually if `M = 0`, `g = 0` everywhere since `g ≥ 0` continuous!
      have hg_zero : ∀ x : Vec3, g x = 0 := fun x => by
        by_contra hne
        have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
        have hc := hg_cont.continuousAt (x := x)
        rw [Metric.continuousAt_iff] at hc
        obtain ⟨r, hr_pos, hr⟩ := hc (g x / 2) (half_pos hpos)
        have hmono : ∫ _y in Metric.ball x r, (g x / 2) ≤ ∫ y in Metric.ball x r, g y := by
          refine setIntegral_mono_on (integrableOn_const (C := g x / 2) (hs := measure_ball_lt_top.ne))
            hg_L1.integrableOn Metric.isOpen_ball.measurableSet fun y hy => ?_
          have hdy : |g y - g x| < g x / 2 := by simpa [Real.dist_eq] using hr (Metric.mem_ball.mp hy)
          linarith [(abs_lt.mp hdy).1]
        have hball_le : ∫ y in Metric.ball x r, g y ≤ M :=
          setIntegral_le_integral hg_L1 (Eventually.of_forall hg_nn)
        rw [setIntegral_const, smul_eq_mul] at hmono
        have hvol_pos : 0 < volume.real (Metric.ball x r) := by
          rw [Measure.real]
          exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
        linarith [mul_pos hvol_pos (half_pos hpos)]
      have : I₂ = 0 := by simp [I₂, hg_zero]
      linarith
    have hK_pos : 0 < K := by
      by_contra hK0
      have hKeq : K = 0 := le_antisymm (not_lt.mp hK0) hK_nn
      have hlim : Tendsto (fun n : ℕ => M ^ 2 / ((4 * Real.pi / 3) * ((n : ℝ) + 1) ^ 3)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ 3) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
        have heq : (fun n : ℕ => M ^ 2 / ((4 * Real.pi / 3) * ((n : ℝ) + 1) ^ 3)) =
            fun n : ℕ => (M ^ 2 / (4 * Real.pi / 3)) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 3 := by
          ext n
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [Real.pi_pos.ne', hn1]
        rw [heq]
        simpa using hinv.const_mul (M ^ 2 / (4 * Real.pi / 3))
      have hle_n : ∀ n : ℕ, I₂ ≤ M ^ 2 / ((4 * Real.pi / 3) * ((n : ℝ) + 1) ^ 3) := fun n => by
        have h := hsplit ((n : ℝ) + 1) (by positivity)
        rw [hKeq, mul_zero, zero_add] at h
        exact h
      have : I₂ ≤ 0 := ge_of_tendsto' hlim hle_n
      linarith
    -- Nondegenerate case `K > 0, M > 0`: plug in `R = (3 B / (2 A))^(1/5)`!
    let A : ℝ := K / x₁ ^ 2
    let B : ℝ := M ^ 2 / (4 * Real.pi / 3)
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    let R : ℝ := (3 * B / (2 * A)) ^ (1 / 5 : ℝ)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
    have h1 := hsplit R hR_pos
    have hterm1 : (R / x₁) ^ 2 * K = A * R ^ 2 := by dsimp only [A]; ring
    have hterm2 : M ^ 2 / ((4 * Real.pi / 3) * R ^ 3) = B * R ^ (-3 : ℝ) := by
      dsimp only [B]
      rw [Real.rpow_neg hR_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hterm1, hterm2] at h1
    have hR2 : R ^ 2 = (3 * B / (2 * A)) ^ (2 / 5 : ℝ) := by
      dsimp only [R]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hRm3 : R ^ (-3 : ℝ) = (3 * B / (2 * A)) ^ (-3 / 5 : ℝ) := by
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hAR2 : A * R ^ 2 = (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
      rw [hR2]
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
      ring
    have hBRm3 : B * R ^ (-3 : ℝ) = (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
      rw [hRm3]
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
      ring
    have hI₂_le : I₂ ≤ (5 / 3 : ℝ) * (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
      linarith [h1, hAR2, hBRm3]
    have hpow := Real.rpow_le_rpow hI₂_nn hI₂_le (by norm_num : (0 : ℝ) ≤ 5 / 3)
    have hrhs_eq : ((5 / 3 : ℝ) * (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * A ^ (3 / 5 : ℝ) * B ^ (2 / 5 : ℝ)) ^ (5 / 3 : ℝ) =
        nashConst3DAt x₁ * K * M ^ (4 / 3 : ℝ) := by
      have hCN_pos : 0 < nashConst3DAt x₁ := nashConst3DAt_pos hx₁_pos
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      unfold nashConst3DAt
      dsimp only [A, B]
      simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
      ring
    rwa [hrhs_eq] at hpow

/-! ### Section 5: Full `H¹(ℝ³; ℂ) ∩ L¹(ℝ³; ℂ)` Sharp 3D Nash Inequality -/

/-- **Sharp 3D Nash Inequality for Nonnegative Smooth Compactly Supported Functions**
(via Pólya–Szegő rearrangement + Carlen–Loss ball splitting). -/
theorem sharpNash_smooth_nonneg {x₁ : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    {f : Vec3 → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) (hf_nn : ∀ x, 0 ≤ f x) :
    (∫ x : Vec3, (f x) ^ 2) ^ (5 / 3 : ℝ) ≤
      nashConst3DAt x₁ * (∫ x : Vec3, ‖gradC f x‖ ^ 2) * (∫ x : Vec3, f x) ^ (4 / 3 : ℝ) := by
  obtain ⟨g, dg, hg_cont, hg_cs, hg_nn, hg_dec, hg_wg, hg_I1, hg_I2, hg_grad⟩ :=
    exists_radial_decreasing_polya_szego hf_cd hf_cs hf_nn
  have h1 := sharpNash_radial_decreasing hx₁_lo hx₁_hi hx₁_eq hg_cont hg_cs hg_nn hg_dec hg_wg
  rw [hg_I1, hg_I2] at h1
  have hx₁_pos : 0 < x₁ := Real.pi_pos.trans hx₁_lo
  have hCN_nn : 0 ≤ nashConst3DAt x₁ := (nashConst3DAt_pos hx₁_pos).le
  have hM_nn : 0 ≤ (∫ x : Vec3, f x) ^ (4 / 3 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg hf_nn) _
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_grad hCN_nn) hM_nn)

private lemma tendsto_integral_norm_sq_of_L2_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fn : ℕ → Vec3 → E} {f : Vec3 → E}
    (hfn : ∀ n, MemLp (fn n) 2 volume) (hf : MemLp f 2 volume)
    (hdiff : ∀ n, ∫ x : Vec3, ‖fn n x - f x‖ ^ 2 < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => ∫ x : Vec3, ‖fn n x‖ ^ 2) atTop (𝓝 (∫ x : Vec3, ‖f x‖ ^ 2)) := by
  have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrt : Tendsto (fun n => Real.sqrt (∫ x : Vec3, ‖fn n x‖ ^ 2))
      atTop (𝓝 (Real.sqrt (∫ x : Vec3, ‖f x‖ ^ 2))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hinv_lim.sqrt) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have htri : |Real.sqrt (∫ x : Vec3, ‖fn n x‖ ^ 2) - Real.sqrt (∫ x : Vec3, ‖f x‖ ^ 2)| ≤
        Real.sqrt (∫ x : Vec3, ‖fn n x - f x‖ ^ 2) := by
      have hnorm_eq : ∀ {w : Vec3 → E} (hw : MemLp w 2 volume),
          ‖hw.toLp w‖ = Real.sqrt (∫ x : Vec3, ‖w x‖ ^ 2) := fun {w} hw => by
        have hsq : ‖hw.toLp w‖ ^ 2 = ∫ x : Vec3, ‖w x‖ ^ 2 := by
          rw [Lp.norm_def, ← ENNReal.toReal_pow]
          have h1 := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := volume) (p := 2)
            (by norm_num) (by norm_num) (Lp.aestronglyMeasurable (hw.toLp w))
          rw [h1, show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
          have h2 : ((∫⁻ x, ‖(hw.toLp w : Vec3 → E) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ 2 =
              ∫⁻ x, ‖(hw.toLp w : Vec3 → E) x‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
            norm_num
          rw [h2]
          have h3 : ∫⁻ x, ‖(hw.toLp w : Vec3 → E) x‖ₑ ^ (2 : ℝ) ∂volume =
              ENNReal.ofReal (∫ x : Vec3, ‖w x‖ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hw.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)]
            refine lintegral_congr_ae ?_
            filter_upwards [hw.coeFn_toLp] with x hx
            rw [hx, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [h3, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hsub_mem : MemLp (fun x => fn n x - f x) 2 volume := (hfn n).sub hf
      have hsub_eq : (hfn n).toLp (fn n) - hf.toLp f = hsub_mem.toLp (fun x => fn n x - f x) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub ((hfn n).toLp (fn n)) (hf.toLp f),
          (hfn n).coeFn_toLp, hf.coeFn_toLp, hsub_mem.coeFn_toLp] with x a b c d
        rw [a, Pi.sub_apply, b, c, d]
      rw [← hnorm_eq (hfn n), ← hnorm_eq hf, ← hnorm_eq hsub_mem, ← hsub_eq]
      exact abs_norm_sub_norm_le _ _
    have hlt : Real.sqrt (∫ x : Vec3, ‖fn n x - f x‖ ^ 2) < Real.sqrt (1 / ((n : ℝ) + 1)) :=
      Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) (hdiff n)
    have hNlt : Real.sqrt (1 / ((n : ℝ) + 1)) < ε := by
      have h := hN n hn
      rw [Real.dist_eq, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
      exact h
    linarith
  have hsq_lim := hrt.pow 2
  have heq_n : (fun n => (Real.sqrt (∫ x : Vec3, ‖fn n x‖ ^ 2)) ^ 2) =
      fun n => ∫ x : Vec3, ‖fn n x‖ ^ 2 :=
    funext fun n => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [heq_n, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq_lim
  exact hsq_lim

/-- **Sharp 3D Nash Inequality (Carlen–Loss 1993)** for all `u ∈ H¹(ℝ³; ℂ) ∩ L¹(ℝ³; ℂ)`:
`(∫ ‖u‖²)^(5/3) ≤ nashConst3DAt x₁ * (∫ ‖∇u‖²) * (∫ ‖u‖)^(4/3)`. -/
theorem sharpNash_3D {x₁ : ℝ}
    (hx₁_lo : Real.pi < x₁) (hx₁_hi : x₁ < 3 * Real.pi / 2)
    (hx₁_eq : Real.sin x₁ = x₁ * Real.cos x₁)
    {u : Vec3 → ℂ} {g : Vec3 → Vec3C}
    (hu : HasWeakGradOn Set.univ u g) (hu_L1 : Integrable u volume) :
    (∫ x : Vec3, ‖u x‖ ^ 2) ^ (5 / 3 : ℝ) ≤
      nashConst3DAt x₁ * (∫ x : Vec3, ‖g x‖ ^ 2) * (∫ x : Vec3, ‖u x‖) ^ (4 / 3 : ℝ) := by
  have hx₁_pos : 0 < x₁ := Real.pi_pos.trans hx₁_lo
  -- Step 1: Diamagnetic reduction `u ↦ v(x) = ‖u x‖`.
  let v : Vec3 → ℝ := fun x => ‖u x‖
  have hv_wg_raw := HasWeakGradOn.norm_abs isOpen_univ hu
  have hv_inH1 : InH1On Set.univ (fun x => (v x : ℂ)) := ⟨_, hv_wg_raw⟩
  have hv_wg : HasWeakGradOn Set.univ (fun x => (v x : ℂ)) (weakGradOn Set.univ (fun x => (v x : ℂ))) :=
    hv_inH1.hasWeakGradOn_weakGradOn
  let dv : Vec3 → Vec3C := weakGradOn Set.univ (fun x => (v x : ℂ))
  have hdiam : ∫ x : Vec3, ‖dv x‖ ^ 2 ≤ ∫ x : Vec3, ‖g x‖ ^ 2 := by
    have hmag_int : Integrable (magGradSq (0 : Vec3 → Vec3) u g) (volume.restrict Set.univ) := by
      rw [Measure.restrict_univ]
      have hg2 : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hu.2.1
      refine hg2.norm.integrable_sq.congr (Eventually.of_forall fun x => ?_)
      simp [magGradSq, EuclideanSpace.norm_sq_eq]
    have hd := diamagnetic_integral_le isOpen_univ hu (0 : Vec3 → Vec3) hmag_int
    rw [Measure.restrict_univ] at hd
    refine hd.trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [magGradSq, EuclideanSpace.norm_sq_eq]
  -- Step 2: Approximate `(v, dv)` in `H¹ ∩ L¹` by nonnegative `φ_n ∈ C_c^∞(ℝ³; ℝ)`.
  have hv_L1 : Integrable v volume := hu_L1.norm
  have hex : ∀ n : ℕ, ∃ φ : Vec3 → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∫ x : Vec3, (φ x - v x) ^ 2 < 1 / ((n : ℝ) + 1)) ∧
      (∫ x : Vec3, ‖gradC φ x - dv x‖ ^ 2 < 1 / ((n : ℝ) + 1)) ∧
      (∫ x : Vec3, |φ x - v x| < 1 / ((n : ℝ) + 1)) := fun n =>
    exists_contDiff_hasCompactSupport_real_nonneg_approx_H1_L1 hv_wg hv_L1
      (Eventually.of_forall fun x => norm_nonneg (u x)) (by positivity)
  choose φ hφ_cd hφ_cs hφ_nn hφ_L2 hφ_grad hφ_L1 using hex
  have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- Convergence of `∫ φ_n`, `∫ φ_n²`, and `∫ ‖gradC φ_n‖²`!
  have hL1_lim : Tendsto (fun n => ∫ x : Vec3, φ n x) atTop (𝓝 (∫ x : Vec3, v x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv_lim ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hint_n : Integrable (φ n) volume := (hφ_cd n).continuous.integrable_of_hasCompactSupport (hφ_cs n)
    rw [← integral_sub hint_n hv_L1]
    have h1 : |∫ x : Vec3, (φ n x - v x)| ≤ ∫ x : Vec3, |φ n x - v x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => φ n x - v x)
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
      exact h
    linarith [hφ_L1 n]
  have hI₂_lim : Tendsto (fun n => ∫ x : Vec3, (φ n x) ^ 2) atTop (𝓝 (∫ x : Vec3, ‖u x‖ ^ 2)) := by
    have h1 := tendsto_integral_norm_sq_of_L2_approx
      (fun n => (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n))
      (by
        have hu2 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1
        exact hu2.norm)
      (fun n => by
        simpa only [Real.norm_eq_abs, sq_abs] using hφ_L2 n)
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hgrad_lim : Tendsto (fun n => ∫ x : Vec3, ‖gradC (φ n) x‖ ^ 2)
      atTop (𝓝 (∫ x : Vec3, ‖dv x‖ ^ 2)) := by
    refine tendsto_integral_norm_sq_of_L2_approx (fun n => ?_)
      (by simpa [Measure.restrict_univ] using hv_wg.2.1) hφ_grad
    have hcs_g : HasCompactSupport (gradC (φ n)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_cs n) fun x hx => by
        by_contra hnot
        have hopen : IsOpen (tsupport (φ n))ᶜ := isClosed_tsupport (φ n) |>.isOpen_compl
        have hev : φ n =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hfd0 : fderiv ℝ (φ n) x = 0 :=
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
        exact hx (by ext i; simp [gradC_apply, hfd0])
    have hcont_g : Continuous (gradC (φ n)) := by
      have hsum : gradC (φ n) = fun x => ∑ i : Fin 3, ((fderiv ℝ (φ n) x (stdBasis i) : ℝ) : ℂ) • stdBasisC i := by
        ext x j; simp [gradC_apply, Finset.sum_apply, stdBasisC_apply]
      rw [hsum]
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact (Complex.continuous_ofReal.comp
        (((hφ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const)).smul continuous_const
    exact hcont_g.memLp_of_hasCompactSupport hcs_g
  -- Pass `n → ∞` in `sharpNash_smooth_nonneg` and finish via `hdiam`!
  have hLHS_lim : Tendsto (fun n => (∫ x : Vec3, (φ n x) ^ 2) ^ (5 / 3 : ℝ))
      atTop (𝓝 ((∫ x : Vec3, ‖u x‖ ^ 2) ^ (5 / 3 : ℝ))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).continuousAt.tendsto.comp hI₂_lim
  have hRHS_lim : Tendsto (fun n => nashConst3DAt x₁ * (∫ x : Vec3, ‖gradC (φ n) x‖ ^ 2) *
        (∫ x : Vec3, φ n x) ^ (4 / 3 : ℝ))
      atTop (𝓝 (nashConst3DAt x₁ * (∫ x : Vec3, ‖dv x‖ ^ 2) * (∫ x : Vec3, v x) ^ (4 / 3 : ℝ))) :=
    (hgrad_lim.const_mul (nashConst3DAt x₁)).mul
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).continuousAt.tendsto.comp hL1_lim)
  have hv_ineq : (∫ x : Vec3, ‖u x‖ ^ 2) ^ (5 / 3 : ℝ) ≤
      nashConst3DAt x₁ * (∫ x : Vec3, ‖dv x‖ ^ 2) * (∫ x : Vec3, ‖u x‖) ^ (4 / 3 : ℝ) :=
    le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun n =>
      sharpNash_smooth_nonneg hx₁_lo hx₁_hi hx₁_eq (hφ_cd n) (hφ_cs n) (hφ_nn n)
  have hCN_nn : 0 ≤ nashConst3DAt x₁ := (nashConst3DAt_pos hx₁_pos).le
  have hM_nn : 0 ≤ (∫ x : Vec3, ‖u x‖) ^ (4 / 3 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _
  exact hv_ineq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam hCN_nn) hM_nn)

end PauliFierzUV.Foundations.Analysis
