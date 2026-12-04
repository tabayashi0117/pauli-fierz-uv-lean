import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.Weierstrass
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.BandLimited
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.PaperI.FrameJensen
import PauliFierzUV.PaperI.GramTrace
import PauliFierzUV.PaperI.HardyGap
import PauliFierzUV.PaperII.PartII.ExternalSubspace
import PauliFierzUV.PaperII.PartII.FieldKernels
import PauliFierzUV.PaperII.PartII.HardyLocalized
import PauliFierzUV.PaperII.PartII.SurgeryBounds

/-!
# Paper II, Part II: External Operator Spectral Decomposition, Kernel Decay, and Lemma 8.4(ii)

This file formalizes Setting 8.1 (`set:box`), the super-polynomial tail decay for Corollary 8.9
(`cor:far`), and the complete concrete proof of **Lemma 8.4(ii)** (`lem:hardy(ii)`, Section 8 and
Appendix B) of Paper II (`arXiv:2610.34125`):

1. **Smooth radial band profile `RadialBandProfile` & kernel decay**:
   - Concrete witness `RadialBandProfile.standard` and closure under positive integer powers `P.pow m`.
   - Super-polynomial decay of `𝒮_m(w) = schwartzKernelS (S^m) w` via iterated 1D radial integration
     by parts, immediately giving `σ_𝒮(x) ≤ vol(ℰ) C_N (1 + D)^{-2N}` for Corollary 8.9 (`cor:far`).
   - Exact radial representation `𝒩_P(w) = -(2 π² ‖w‖)⁻¹ ∫₀^π P.S'(ρ) Si(ρ ‖w‖) dρ`, yielding
     `‖∇𝒩_{S^m}(w)‖ ≤ C'_m (1 + ‖w‖)⁻²`, `‖K_m(w)‖_HS ≤ C_m (1 + ‖w‖)⁻³`, and the exact curl
     representation `K_m(w) e_l = curl (∇𝒩_{S^m}(·) × e_l)`.
2. **Compact self-adjoint spectral decomposition of `X = S P_σ S` on `FieldL2C`**:
   - Hilbert–Schmidt ⇒ `IsCompactOperator`, proving `X = S P_σ S` is compact, positive, self-adjoint,
     and commutes with position-space complex conjugation `conjFieldL2`.
   - Extraction of the finite real orthonormal eigenbasis `{v_m}_{m : Fin M}` of
     `W_ext = 1_{[t₀, 1]}(X)` with `M ≤ (π / (3 t₀)) vol(ℰ)` and spectral projection inequality
     `p_Π(X) ≤ P_{W_ext}` for every polynomial `p ≤ 1_{[t₀, 1]}` on `[0, 1]`.
3. **Hilbert–Schmidt & curl-cutoff boundary-layer bounds**:
   - Exact kernel trace formula `∑_i ‖A S^m Π 1_Q b_i‖² = ∫_Q ∑_l ‖A φ_{y,l}^{(m)}‖² dy`.
   - Far-cut bound `‖1_{ℰ^c} Π S^m 1_Q‖_{HS}² ≤ (4 π / 3) C_m² |Q| D_Q⁻³`.
   - Leray boundary-layer bound `‖R'^{1/2} S^m Π 1_Q‖_{HS}² ≤ C''_m |Q| D_Q⁻³` using the smooth
     radial curl cutoff `ψ = curl (χ a_{y,l}) ∈ L²_σ(ℰ)`.
   - Exact main term `tr(1_Q S^{2j} Π 1_Q) = ρ_m |Q| ⟨S^{2j}⟩` and telescoping trace bound for
     `|tr(1_Q (X^j - S^{2j} Π) 1_Q)|`.
4. **Complete concrete Lemma 8.4(ii) (`lem:hardy(ii)`)**:
   - Exact identification `PaperII.transverseProjBand = PaperI.bandProjR3` and boundary-term
     bound `tr(P_{∇,Q} P_{W_ext} P_{∇,Q}) ≤ 20 |∂Q|` via `PaperI.paperI_corollary_6_7_a`.
   - General polynomial trace bound
     `tr G'_e ≥ ρ_m |Q| (⟨p(S²)⟩ - C_p D_Q^{-3/2}) - 20 |∂Q|`.
   - Weierstrass approximation with `p(0) = 0` and uniform positive Hardy gap
     `g'_e(Q) ≥ κ_e ρ_m |Q|` for all cubes `Q ⊂ ℰ` of side `s ≥ s₀` at distance `≥ D_η` from `ℰ^c`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Polynomial ContDiff

namespace PauliFierzUV.PaperII.PartII

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier (physFourierInt physFourierₗᵢ
  radialFourier3D_ball radialFourier3D_ball_zero sineIntegral hasDerivAt_sineIntegral
  abs_sineIntegral_le_pi integrableOn_inv_norm_sq_ball integrableOn_inv_norm_ball
  transverseProjMat)
open PauliFierzUV.PaperII

private lemma mul_le_one_of_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-! ### Section 1: Smooth Radial Band Profile & Decay of `𝒮_m`, `∇𝒩_{S^m}`, `K_m` -/

/-- **Paper II, Setting 8.1 (`set:box`)**: smooth radial band profile `S : ℝ → ℝ` satisfying
`0 ≤ S ≤ 1`, `S = 1` on `(-∞, δ₀]`, and `S = 0` on `[π - δ₁, ∞)` with `δ₀, δ₁ > 0` and
`δ₀ + δ₁ < π`. -/
structure RadialBandProfile where
  S : ℝ → ℝ
  smooth : ContDiff ℝ ∞ S
  bounds : ∀ r : ℝ, 0 ≤ S r ∧ S r ≤ 1
  δ₀ : ℝ
  δ₀_pos : 0 < δ₀
  δ₁ : ℝ
  δ₁_pos : 0 < δ₁
  hδ : δ₀ + δ₁ < π
  eq_one_near_zero : ∀ r : ℝ, r ≤ δ₀ → S r = 1
  eq_zero_near_pi : ∀ r : ℝ, π - δ₁ ≤ r → S r = 0

namespace RadialBandProfile

lemma continuous (P : RadialBandProfile) : Continuous P.S :=
  P.smooth.continuous

lemma measurable (P : RadialBandProfile) : Measurable P.S :=
  P.continuous.measurable

lemma continuousOn_Icc (P : RadialBandProfile) : ContinuousOn P.S (Icc 0 π) :=
  P.continuous.continuousOn

lemma eq_one_zero (P : RadialBandProfile) : P.S 0 = 1 :=
  P.eq_one_near_zero 0 P.δ₀_pos.le

lemma eq_zero_pi (P : RadialBandProfile) : P.S π = 0 :=
  P.eq_zero_near_pi π (by linarith [P.δ₁_pos])

lemma supp_le_pi (P : RadialBandProfile) : ∀ r : ℝ, π < r → P.S r = 0 := fun r hr =>
  P.eq_zero_near_pi r (by linarith [P.δ₁_pos])

/-- Positive integer powers `S^m` (`m ≥ 1`) preserve `RadialBandProfile`. -/
def pow (P : RadialBandProfile) {m : ℕ} (hm : 1 ≤ m) : RadialBandProfile where
  S := fun r => P.S r ^ m
  smooth := P.smooth.pow m
  bounds := fun r => ⟨pow_nonneg (P.bounds r).1 m, pow_le_one₀ (P.bounds r).1 (P.bounds r).2⟩
  δ₀ := P.δ₀
  δ₀_pos := P.δ₀_pos
  δ₁ := P.δ₁
  δ₁_pos := P.δ₁_pos
  hδ := P.hδ
  eq_one_near_zero := fun r hr => by rw [P.eq_one_near_zero r hr, one_pow]
  eq_zero_near_pi := fun r hr => by rw [P.eq_zero_near_pi r hr, zero_pow (by omega)]

/-- Explicit smooth witness for `RadialBandProfile` using `Real.smoothTransition` with
`δ₀ = 1` and `δ₁ = 1`. -/
def standard : RadialBandProfile where
  S := fun r => 1 - Real.smoothTransition ((r - 1) / (π - 2))
  smooth := by
    have hlin : ContDiff ℝ ∞ (fun r : ℝ => (r - 1) / (π - 2)) :=
      (contDiff_id.sub contDiff_const).div_const (π - 2)
    exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hlin)
  bounds := fun r =>
    ⟨by linarith [Real.smoothTransition.le_one ((r - 1) / (π - 2))],
     by linarith [Real.smoothTransition.nonneg ((r - 1) / (π - 2))]⟩
  δ₀ := 1
  δ₀_pos := one_pos
  δ₁ := 1
  δ₁_pos := one_pos
  hδ := by linarith [Real.pi_gt_three]
  eq_one_near_zero := fun r hr => by
    have hden : 0 < π - 2 := by linarith [Real.pi_gt_three]
    have hle : (r - 1) / (π - 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  eq_zero_near_pi := fun r hr => by
    have hden : 0 < π - 2 := by linarith [Real.pi_gt_three]
    have hge : 1 ≤ (r - 1) / (π - 2) := (one_le_div hden).2 (by linarith)
    rw [Real.smoothTransition.one_of_one_le hge, sub_self]

end RadialBandProfile

/-! #### 1.1 Iterated 1D Radial Integration by Parts & Super-Polynomial Decay of `𝒮_m` -/

/-- If a smooth real function vanishes on `(-∞, a)` and `(b, ∞)`, then so does its derivative. -/
private lemma deriv_eq_zero_outside {h : ℝ → ℝ} {a b : ℝ}
    (h0 : ∀ t < a, h t = 0) (h1 : ∀ t > b, h t = 0) :
    (∀ t < a, deriv h t = 0) ∧ (∀ t > b, deriv h t = 0) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hev : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact h0 s hs
    rw [hev.deriv_eq, deriv_const]
  · have hev : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact h1 s hs
    rw [hev.deriv_eq, deriv_const]

/-- 1D integration by parts for `∫₀^π h(ρ) sin(ρ r) dρ` when `h 0 = 0` and `h π = 0`. -/
private lemma integral_mul_sin_ibp {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (h0 : h 0 = 0) (hpi : h π = 0) {r : ℝ} (hr : 0 < r) :
    ∫ ρ in (0 : ℝ)..π, h ρ * Real.sin (ρ * r) =
      r⁻¹ * ∫ ρ in (0 : ℝ)..π, deriv h ρ * Real.cos (ρ * r) := by
  have hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun t : ℝ => -(h t * Real.cos (t * r)) / r)
        (h ρ * Real.sin (ρ * r) - r⁻¹ * (deriv h ρ * Real.cos (ρ * r))) ρ := fun ρ _ => by
    have hh' : HasDerivAt h (deriv h ρ) ρ := (hh.differentiable (by norm_num) ρ).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => t * r) r ρ := by
      simpa using (hasDerivAt_id ρ).mul_const r
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * r)) (-Real.sin (ρ * r) * r) ρ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ρ * r)).comp ρ hlin
    have hmul := (hh'.mul hcos).neg.div_const r
    convert hmul using 1
    field_simp [hr.ne']
    ring
  have hcont_h' : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hint1 : IntervalIntegrable (fun ρ : ℝ => h ρ * Real.sin (ρ * r)) volume 0 π :=
    (hh.continuous.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ρ : ℝ => r⁻¹ * (deriv h ρ * Real.cos (ρ * r))) volume 0 π :=
    (continuous_const.mul (hcont_h'.mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  simp only [h0, hpi, zero_mul, neg_zero, zero_div, sub_self] at hftc
  linarith

/-- 1D integration by parts for `∫₀^π h(ρ) cos(ρ r) dρ` when `h π = 0` (the lower endpoint
automatically vanishes because `sin 0 = 0`). -/
private lemma integral_mul_cos_ibp {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hpi : h π = 0) {r : ℝ} (hr : 0 < r) :
    ∫ ρ in (0 : ℝ)..π, h ρ * Real.cos (ρ * r) =
      -(r⁻¹ * ∫ ρ in (0 : ℝ)..π, deriv h ρ * Real.sin (ρ * r)) := by
  have hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun t : ℝ => (h t * Real.sin (t * r)) / r)
        (h ρ * Real.cos (ρ * r) + r⁻¹ * (deriv h ρ * Real.sin (ρ * r))) ρ := fun ρ _ => by
    have hh' : HasDerivAt h (deriv h ρ) ρ := (hh.differentiable (by norm_num) ρ).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => t * r) r ρ := by
      simpa using (hasDerivAt_id ρ).mul_const r
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * r)) (Real.cos (ρ * r) * r) ρ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ρ * r)).comp ρ hlin
    have hmul := (hh'.mul hsin).div_const r
    convert hmul using 1
    field_simp [hr.ne']
    ring
  have hcont_h' : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hint1 : IntervalIntegrable (fun ρ : ℝ => h ρ * Real.cos (ρ * r)) volume 0 π :=
    (hh.continuous.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ρ : ℝ => r⁻¹ * (deriv h ρ * Real.sin (ρ * r))) volume 0 π :=
    (continuous_const.mul (hcont_h'.mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  simp only [hpi, zero_mul, zero_div, Real.sin_zero, mul_zero, sub_self] at hftc
  linarith

/-- Iterated 1D IBP bound for smooth functions supported strictly inside `(0, π)`. -/
private lemma abs_integral_sin_cos_iterated_ibp :
    ∀ (n : ℕ) {h : ℝ → ℝ} {a b : ℝ}, 0 < a → b < π → ContDiff ℝ ∞ h →
      (∀ t < a, h t = 0) → (∀ t > b, h t = 0) → ∀ {r : ℝ}, 0 < r →
      |∫ ρ in (0 : ℝ)..π, h ρ * Real.sin (ρ * r)| ≤
        r⁻¹ ^ n * ∫ ρ in (0 : ℝ)..π, |deriv^[n] h ρ| ∧
      |∫ ρ in (0 : ℝ)..π, h ρ * Real.cos (ρ * r)| ≤
        r⁻¹ ^ n * ∫ ρ in (0 : ℝ)..π, |deriv^[n] h ρ| := by
  intro n
  induction n with
  | zero =>
    intro h a b _ _ hh _ _ r _
    have htrig : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ x, |trig x| ≤ 1) →
        |∫ ρ in (0 : ℝ)..π, h ρ * trig (ρ * r)| ≤ ∫ ρ in (0 : ℝ)..π, |h ρ| := fun trig hct hbt => by
      calc |∫ ρ in (0 : ℝ)..π, h ρ * trig (ρ * r)|
          ≤ ∫ ρ in (0 : ℝ)..π, |h ρ * trig (ρ * r)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ ρ in (0 : ℝ)..π, |h ρ| := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hh.continuous.mul (hct.comp (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
              (hh.continuous.abs.intervalIntegrable _ _) fun ρ _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hbt _)
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    exact ⟨htrig Real.sin Real.continuous_sin Real.abs_sin_le_one,
      htrig Real.cos Real.continuous_cos Real.abs_cos_le_one⟩
  | succ k ih =>
    intro h a b ha hb hh h0 h1 r hr
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by simp)
    have hdh_smooth : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hh).2
    have ⟨hd0, hd1⟩ := deriv_eq_zero_outside h0 h1
    have hrec := ih ha hb hdh_smooth hd0 hd1 hr
    have hiter : ∀ ρ, deriv^[k] (deriv h) ρ = deriv^[k + 1] h ρ := fun ρ => by
      rw [Function.iterate_succ_apply]
    simp_rw [hiter] at hrec
    constructor
    · rw [integral_mul_sin_ibp hh1 (h0 0 ha) (h1 π hb) hr, abs_mul,
        abs_of_pos (inv_pos.2 hr), pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hrec.2 (inv_nonneg.2 hr.le)
    · rw [integral_mul_cos_ibp hh1 (h1 π hb) hr, abs_neg, abs_mul,
        abs_of_pos (inv_pos.2 hr), pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hrec.1 (inv_nonneg.2 hr.le)

/-- Exact 1D radial sine-integral representation of `schwartzKernelS P.S w` for `w ≠ 0`. -/
theorem schwartzKernelS_eq_radial (P : RadialBandProfile) {w : Vec3} (hw : w ≠ 0) :
    schwartzKernelS P.S w =
      (1 / (2 * π ^ 2 * ‖w‖)) * ∫ ρ in (0 : ℝ)..π, ρ * P.S ρ * Real.sin (ρ * ‖w‖) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hC := complex_integral_eq_schwartzKernelS P.measurable P.bounds w
  have hrad := radialFourier3D_ball Real.pi_pos
    (g := fun ρ : ℝ => (P.S ρ : ℂ)) (Complex.continuous_ofReal.comp P.continuous).continuousOn hw
  rw [hrad] at hC
  have hint_ofReal : ∫ ρ in (0 : ℝ)..π, (ρ : ℂ) * (P.S ρ : ℂ) * (Real.sin (ρ * ‖w‖) : ℂ) =
      ((∫ ρ in (0 : ℝ)..π, ρ * P.S ρ * Real.sin (ρ * ‖w‖) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    push_cast; ring
  rw [hint_ofReal] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.inv_re, Complex.normSq_ofReal] at hre
  have hre' : (((2 * π) ^ 3 : ℝ)⁻¹ * (4 * π / ‖w‖)) *
      (∫ ρ in (0 : ℝ)..π, ρ * P.S ρ * Real.sin (ρ * ‖w‖)) = schwartzKernelS P.S w := by
    have hC' : ((((2 * π) ^ 3 : ℝ)⁻¹ * (4 * π / ‖w‖) *
        ∫ ρ in (0 : ℝ)..π, ρ * P.S ρ * Real.sin (ρ * ‖w‖) : ℝ) : ℂ) =
        (schwartzKernelS P.S w : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc] using hC
    exact Complex.ofReal_injective hC'
  rw [← hre']
  congr 1
  field_simp [Real.pi_pos.ne', hr.ne']
  ring

/-- Global uniform bound `|schwartzKernelS P.S w| ≤ π / 6` for all `w ∈ ℝ³`. -/
lemma abs_schwartzKernelS_le_pi_div_six (P : RadialBandProfile) (w : Vec3) :
    |schwartzKernelS P.S w| ≤ π / 6 := by
  unfold schwartzKernelS
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hint_le : |∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * Real.cos ⟪k, w⟫_ℝ| ≤
      (volume (Metric.ball (0 : Vec3) π)).toReal := by
    calc |∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * Real.cos ⟪k, w⟫_ℝ|
        ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖P.S ‖k‖ * Real.cos ⟪k, w⟫_ℝ‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _k in Metric.ball (0 : Vec3) π, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun k _ => ?_
          · refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_
              (ae_of_all _ fun k => ?_)
            · exact ((P.continuous.comp continuous_norm).mul
                (Real.continuous_cos.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.norm
            · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (P.bounds ‖k‖).1]
              exact mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (Real.abs_cos_le_one _)
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
            exact mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (Real.abs_cos_le_one _)
      _ = (volume (Metric.ball (0 : Vec3) π)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [volume_ball_vec3 Real.pi_pos] at hint_le
  have hcalc : ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3) = π / 6 := by
    field_simp [Real.pi_pos.ne']; ring
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq hcalc

/-- **Super-polynomial decay of `𝒮(w) = schwartzKernelS P.S w`** (`Setting 8.1` & `Corollary 8.9`):
for every `N : ℕ`, there exists `C ≥ 0` such that `|𝒮(w)| ≤ C / (1 + ‖w‖)^N` for all `w ∈ ℝ³`. -/
theorem schwartzKernelS_superpoly_decay (P : RadialBandProfile) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Vec3, |schwartzKernelS P.S w| ≤ C / (1 + ‖w‖) ^ N := by
  -- Define `g(ρ) = ρ * S(ρ)` and `h = g''`. Since `g(ρ) = ρ` near `0` and `g = 0` near `π`,
  -- `h` is smooth and supported strictly inside `(δ₀, π - δ₁)`.
  let g : ℝ → ℝ := fun ρ => ρ * P.S ρ
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_id.mul P.smooth
  have hg0 : g 0 = 0 := by simp [g]
  have hg_pi : g π = 0 := by simp [g, P.eq_zero_pi]
  have hdg_zero : ∀ t < P.δ₀, deriv g t = 1 := fun t ht => by
    have hev : g =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      simp [g, P.eq_one_near_zero s hs.le]
    rw [hev.deriv_eq, deriv_id']
  have hdg_pi_area : ∀ t > π - P.δ₁, deriv g t = 0 := fun t ht => by
    have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [g, P.eq_zero_near_pi s hs.le]
    rw [hev.deriv_eq, deriv_const]
  let h : ℝ → ℝ := deriv (deriv g)
  have hdg_smooth : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg_smooth).2
  have hh_smooth : ContDiff ℝ ∞ h := (contDiff_infty_iff_deriv.1 hdg_smooth).2
  have hh_zero : ∀ t < P.δ₀, h t = 0 := fun t ht => by
    have hev : deriv g =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact hdg_zero s hs
    dsimp only [h]; rw [hev.deriv_eq, deriv_const]
  have hh_pi_area : ∀ t > π - P.δ₁, h t = 0 := fun t ht => by
    have hev : deriv g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hdg_pi_area s hs
    dsimp only [h]; rw [hev.deriv_eq, deriv_const]
  -- Two IBPs give `|𝒮(w)| ≤ (2 π² ‖w‖³)⁻¹ |∫₀^π h(ρ) sin(ρ ‖w‖) dρ|` for all `w ≠ 0`,
  -- then `N` more IBPs give `≤ M_N / ‖w‖^{N+3} ≤ M_N / ‖w‖^N` for `‖w‖ ≥ 1`.
  let M : ℝ := (1 / (2 * π ^ 2)) * ∫ ρ in (0 : ℝ)..π, |deriv^[N] h ρ|
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _)
  let C : ℝ := max (2 ^ N * (π / 6)) (2 ^ N * M)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC_nn, fun w => ?_⟩
  by_cases hw1 : ‖w‖ ≤ 1
  · have hden : (1 + ‖w‖) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    calc |schwartzKernelS P.S w|
        ≤ π / 6 := abs_schwartzKernelS_le_pi_div_six P w
      _ = (2 ^ N * (π / 6)) / 2 ^ N := by field_simp
      _ ≤ C / 2 ^ N := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C / (1 + ‖w‖) ^ N := div_le_div_of_nonneg_left hC_nn (by positivity) hden
  · push Not at hw1
    have hr : 0 < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 hr
    have hrad := schwartzKernelS_eq_radial P hw0
    have hibp1 := integral_mul_sin_ibp (hg_smooth.of_le (by simp)) hg0 hg_pi hr
    have hibp2 := integral_mul_cos_ibp (hdg_smooth.of_le (by simp))
      (hdg_pi_area π (by linarith [P.δ₁_pos])) hr
    have hiter := (abs_integral_sin_cos_iterated_ibp N P.δ₀_pos (by linarith [P.δ₁_pos])
      hh_smooth hh_zero hh_pi_area hr).1
    have hbound_r : |schwartzKernelS P.S w| ≤ M / ‖w‖ ^ N := by
      rw [hrad, hibp1, hibp2, abs_mul, abs_mul, abs_neg, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / (2 * π ^ 2 * ‖w‖)),
        abs_of_pos (inv_pos.2 hr)]
      have h1 := mul_le_mul_of_nonneg_left hiter
        (show 0 ≤ 1 / (2 * π ^ 2 * ‖w‖) * (‖w‖⁻¹ * ‖w‖⁻¹) by positivity)
      have hpow_ge : ‖w‖ ^ N ≤ ‖w‖ ^ (N + 3) := by
        rw [pow_add]
        have h3 : (1 : ℝ) ≤ ‖w‖ ^ 3 := one_le_pow₀ hw1.le
        nlinarith [pow_pos hr N]
      have hinv_le : ‖w‖⁻¹ ^ (N + 3) ≤ ‖w‖⁻¹ ^ N := by
        rw [inv_pow, inv_pow]
        exact inv_anti₀ (pow_pos hr N) hpow_ge
      have hsimp : 1 / (2 * π ^ 2 * ‖w‖) * (‖w‖⁻¹ * ‖w‖⁻¹) *
          (‖w‖⁻¹ ^ N * ∫ ρ in (0 : ℝ)..π, |deriv^[N] h ρ|) =
          M * ‖w‖⁻¹ ^ (N + 3) := by
        dsimp only [M]
        rw [pow_add]
        have h3 : ‖w‖⁻¹ ^ 3 = ‖w‖⁻¹ * ‖w‖⁻¹ * ‖w‖⁻¹ := by ring
        rw [h3]
        field_simp [Real.pi_pos.ne', hr.ne']
      rw [hsimp] at h1
      calc 1 / (2 * π ^ 2 * ‖w‖) * (‖w‖⁻¹ * (‖w‖⁻¹ *
              |∫ ρ in (0 : ℝ)..π, deriv (deriv g) ρ * Real.sin (ρ * ‖w‖)|))
          = 1 / (2 * π ^ 2 * ‖w‖) * (‖w‖⁻¹ * ‖w‖⁻¹) *
              |∫ ρ in (0 : ℝ)..π, h ρ * Real.sin (ρ * ‖w‖)| := by
                dsimp only [h]; ring
        _ ≤ M * ‖w‖⁻¹ ^ (N + 3) := h1
        _ ≤ M * ‖w‖⁻¹ ^ N := mul_le_mul_of_nonneg_left hinv_le hM_nn
        _ = M / ‖w‖ ^ N := by rw [inv_pow, div_eq_mul_inv]
    have hden : (1 + ‖w‖) ^ N ≤ (2 * ‖w‖) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc |schwartzKernelS P.S w|
        ≤ M / ‖w‖ ^ N := hbound_r
      _ = (2 ^ N * M) / (2 * ‖w‖) ^ N := by rw [mul_pow]; field_simp
      _ ≤ C / (2 * ‖w‖) ^ N := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C / (1 + ‖w‖) ^ N := div_le_div_of_nonneg_left hC_nn (by positivity) hden

/-- **Paper II, Corollary 8.9 (`cor:far`) — super-polynomial tail decay of `σ_𝒮(x)`**:
for every `N : ℕ`, there exists `C_N ≥ 0` depending only on `(P, N)` such that whenever
`dist(x, ℰ) ≥ D > 0`, `σ_𝒮(x) ≤ vol(ℰ) C_N / (1 + D)^{2N} ≤ vol(ℰ) C_N / D^{2N}`. -/
theorem cor_far_schwartzTailSigma_superpoly (P : RadialBandProfile) (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ {ℰ : Set Vec3}, MeasurableSet ℰ → volume ℰ < ⊤ →
      ∀ {x : Vec3} {D : ℝ}, 0 < D → (∀ z ∈ ℰ, D ≤ ‖x - z‖) →
      schwartzTailSigma P.S ℰ x ≤ (volume ℰ).toReal * (C_N / (1 + D) ^ (2 * N)) ∧
      schwartzTailSigma P.S ℰ x ≤ (volume ℰ).toReal * (C_N / D ^ (2 * N)) := by
  obtain ⟨C, hC_nn, hC⟩ := schwartzKernelS_superpoly_decay P N
  refine ⟨C ^ 2, sq_nonneg C, fun {ℰ} hℰ hℰ_fin {x} {D} hD hdist => ?_⟩
  have htail : ∀ w : Vec3, D ≤ ‖w‖ → |schwartzKernelS P.S w| ≤ C / (1 + D) ^ N := fun w hw =>
    (hC w).trans (div_le_div_of_nonneg_left hC_nn (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) N))
  have hcf := cor_far_kappa_and_sigma P.measurable P.bounds hℰ hℰ_fin
    zero_le_one zero_le_one one_pos le_rfl (div_nonneg hC_nn (by positivity)) hdist htail
  have hsq1 : (C / (1 + D) ^ N) ^ 2 = C ^ 2 / (1 + D) ^ (2 * N) := by
    rw [div_pow, ← pow_mul, mul_comm N 2]
  have h1 : schwartzTailSigma P.S ℰ x ≤ (volume ℰ).toReal * (C ^ 2 / (1 + D) ^ (2 * N)) := by
    simpa only [hsq1] using hcf.2.2.2
  have h2 : C ^ 2 / (1 + D) ^ (2 * N) ≤ C ^ 2 / D ^ (2 * N) :=
    div_le_div_of_nonneg_left (sq_nonneg C) (pow_pos hD _)
      (pow_le_pow_left₀ hD.le (by linarith) (2 * N))
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg)⟩

/-! #### 1.2 Smooth Newton Kernel `𝒩_P`, Gradient `∇𝒩_P`, Transverse Kernel `K_P`, and Exact Decay -/

/-- Smooth radial Newton potential kernel
`𝒩_P(w) = (2π)⁻³ ∫_{|k| < π} (P.S ‖k‖ / ‖k‖²) cos ⟪k, w⟫ dk` (`Setting 8.1`). -/
def newtonKernelP (P : RadialBandProfile) (w : Vec3) : ℝ :=
  ((2 * π) ^ 3)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ

/-- Gradient of `newtonKernelP`:
`(∇𝒩_P(w))_i = (2π)⁻³ ∫_{|k| < π} -(P.S ‖k‖ k_i / ‖k‖²) sin ⟪k, w⟫ dk`. -/
def gradNewtonKernelP (P : RadialBandProfile) (w : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    ((2 * π) ^ 3)⁻¹ *
      ∫ k in Metric.ball (0 : Vec3) π, -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ

/-- Hessian of `newtonKernelP`:
`(∂_j ∂_i 𝒩_P(w)) = -(2π)⁻³ ∫_{|k| < π} (P.S ‖k‖ k_i k_j / ‖k‖²) cos ⟪k, w⟫ dk`. -/
def hessNewtonKernelP (P : RadialBandProfile) (w : Vec3) (i j : Fin 3) : ℝ :=
  -((2 * π) ^ 3)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ

/-- Smooth band-limited transverse kernel `K_P(w)_{ij} = (2π)⁻³ ∫_{|k| < π} P.S ‖k‖ P_⊥(k)_{ij} cos ⟪k, w⟫ dk`. -/
def transverseSmoothKernelP (P : RadialBandProfile) (w : Vec3) (i j : Fin 3) : ℝ :=
  ((2 * π) ^ 3)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ

/-- Complex Fourier integral identity for `transverseSmoothKernelP`. -/
lemma complex_integral_eq_transverseSmoothKernelP (P : RadialBandProfile) (w : Vec3) (i j : Fin 3) :
    (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ k in Metric.ball (0 : Vec3) π,
        (P.S ‖k‖ : ℂ) * (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ)) =
      (transverseSmoothKernelP P w i j : ℂ) := by
  have hm_mat : Measurable (fun k : Vec3 => transverseProjMat k i j) := by
    unfold transverseProjMat
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact measurable_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable)
  have hbd_mat : ∀ k : Vec3, |transverseProjMat k i j| ≤ 1 := fun k => by
    unfold transverseProjMat
    split_ifs with hk hij
    · norm_num
    · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
      have hki : k i ^ 2 ≤ ‖k‖ ^ 2 := by
        have h1 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        nlinarith [sq_abs (k i), abs_nonneg (k i)]
      have h0 : 0 ≤ k i * k j / ‖k‖ ^ 2 := by subst hij; exact div_nonneg (by nlinarith) hpos.le
      have h1 : k i * k j / ‖k‖ ^ 2 ≤ 1 := by subst hij; exact (div_le_one hpos).2 (by linarith)
      rw [abs_le]; constructor <;> linarith
    · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
      have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
      have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
      rw [zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
      nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
  have hint_cos : IntegrableOn (fun k : Vec3 => P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ)
      (Metric.ball 0 π) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (((P.measurable.comp continuous_norm.measurable).mul hm_mat).mul
        (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
      exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
        (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
        (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint_sin : IntegrableOn (fun k : Vec3 => P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ)
      (Metric.ball 0 π) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (((P.measurable.comp continuous_norm.measurable).mul hm_mat).mul
        (Real.continuous_sin.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
      exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
        (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
        (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsin_zero : ∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ = 0 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure Vec3)
    have hset := hmp.setIntegral_image_emb (Homeomorph.neg Vec3).measurableEmbedding
      (fun k : Vec3 => P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ) (Metric.ball (0 : Vec3) π)
    have himg : Neg.neg '' Metric.ball (0 : Vec3) π = Metric.ball (0 : Vec3) π := by
      ext k; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
      exact ⟨fun ⟨z, hz, hzk⟩ => by rw [← hzk, norm_neg]; exact hz,
        fun hk => ⟨-k, by rwa [norm_neg], neg_neg k⟩⟩
    rw [himg] at hset
    have hneg_eq : ∫ k in Metric.ball (0 : Vec3) π, P.S ‖-k‖ * transverseProjMat (-k) i j * Real.sin ⟪-k, w⟫_ℝ =
        -(∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
      have hmat_neg : transverseProjMat (-k) i j = transverseProjMat k i j := by
        unfold transverseProjMat
        by_cases hk : k = 0
        · simp [hk]
        · simp [hk, neg_eq_zero, norm_neg]
      rw [norm_neg, hmat_neg, inner_neg_left, Real.sin_neg, mul_neg]
    rw [hneg_eq] at hset
    linarith
  have hsplit : (fun k : Vec3 => (P.S ‖k‖ : ℂ) * (transverseProjMat k i j : ℂ) *
        Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ))) =
      fun k => ((P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) := by
    ext k
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hint_cosC : IntegrableOn (fun k : Vec3 => ((P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ))
      (Metric.ball 0 π) volume := Complex.ofRealCLM.integrable_comp hint_cos
  have hint_sinC : IntegrableOn (fun k : Vec3 => Complex.I * ((P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ))
      (Metric.ball 0 π) volume := (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
  have hof1 : ∫ k in Metric.ball (0 : Vec3) π, ((P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) =
      ((∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) :=
    integral_ofReal
  have hof2 : ∫ k in Metric.ball (0 : Vec3) π, ((P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) =
      ((∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hsplit, integral_add hint_cosC hint_sinC, hof1, integral_const_mul, hof2, hsin_zero,
    Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rfl

/-- Exact kernel decomposition: `K_P(w)_{ij} = 𝒮_P(w) δ_{ij} + ∂_i ∂_j 𝒩_P(w)`. -/
theorem transverseSmoothKernelP_eq_schwartz_add_hess (P : RadialBandProfile) (w : Vec3) (i j : Fin 3) :
    transverseSmoothKernelP P w i j =
      (if i = j then schwartzKernelS P.S w else 0) + hessNewtonKernelP P w i j := by
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  have hint_s : IntegrableOn (fun k : Vec3 => (if i = j then (1 : ℝ) else 0) * (P.S ‖k‖ * Real.cos ⟪k, w⟫_ℝ))
      (Metric.ball 0 π) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (continuous_const.mul ((P.continuous.comp continuous_norm).mul
        (Real.continuous_cos.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
      have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      exact mul_le_one_of_le_one (abs_nonneg _) h1 (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
        (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (Real.abs_cos_le_one _))
  have hint_h : IntegrableOn (fun k : Vec3 => (P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ)
      (Metric.ball 0 π) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (((P.measurable.comp continuous_norm.measurable).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div
          (continuous_norm.pow 2).measurable)).mul
        (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    · by_cases hk : k = 0
      · simp [hk]
      · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        have hfrac : |k i * k j / ‖k‖ ^ 2| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
          nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
        exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
          (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) hfrac)
          (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold transverseSmoothKernelP schwartzKernelS hessNewtonKernelP
  have hcongr : ∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ =
      ∫ k in Metric.ball (0 : Vec3) π,
        ((if i = j then (1 : ℝ) else 0) * (P.S ‖k‖ * Real.cos ⟪k, w⟫_ℝ) -
          (P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with k hk
    simp only [transverseProjMat, hk, ↓reduceIte]
    ring
  rw [hcongr, integral_sub hint_s hint_h, integral_const_mul]
  split_ifs <;> ring

/-- Exact Laplacian identity: `-∑_j hessNewtonKernelP P w j j = schwartzKernelS P.S w`. -/
lemma neg_sum_hessNewtonKernelP_diag (P : RadialBandProfile) (w : Vec3) :
    -(∑ j : Fin 3, hessNewtonKernelP P w j j) = schwartzKernelS P.S w := by
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  have hint_j : ∀ j : Fin 3,
      IntegrableOn (fun k : Vec3 => (P.S ‖k‖ * (k j * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ)
        (Metric.ball 0 π) volume := fun j => by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (((P.measurable.comp continuous_norm.measurable).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div
          (continuous_norm.pow 2).measurable)).mul
        (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
    · by_cases hk : k = 0
      · simp [hk]
      · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        have hfrac : |k j * k j / ‖k‖ ^ 2| ≤ 1 := by
          rw [abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
          nlinarith [abs_nonneg (k j)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
        exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
          (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) hfrac)
          (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold hessNewtonKernelP schwartzKernelS
  rw [← Finset.mul_sum, neg_mul, neg_neg, ← integral_finsetSum Finset.univ fun j _ => hint_j j]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with k hk
  have hsum : ∑ j : Fin 3, k j * k j = ‖k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  calc ∑ j : Fin 3, (P.S ‖k‖ * (k j * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ
      = P.S ‖k‖ * ((∑ j : Fin 3, k j * k j) / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    _ = P.S ‖k‖ * Real.cos ⟪k, w⟫_ℝ := by
        rw [hsum, div_self (sq_pos_of_pos (norm_pos_iff.2 hk)).ne', mul_one]

/-- First directional derivative of `newtonKernelP` everywhere on `ℝ³`. -/
theorem hasDerivAt_newtonKernelP (P : RadialBandProfile) (w : Vec3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => newtonKernelP P (w + t • stdBasis i)) (gradNewtonKernelP P w i) 0 := by
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  unfold newtonKernelP gradNewtonKernelP
  refine HasDerivAt.const_mul _ ?_
  let F : ℝ → Vec3 → ℝ := fun t k => (P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w + t • stdBasis i⟫_ℝ
  let F' : ℝ → Vec3 → ℝ := fun t k => -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w + t • stdBasis i⟫_ℝ
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Metric.ball (0 : Vec3) π)) := fun t =>
    (((P.measurable.comp continuous_norm.measurable).div (continuous_norm.pow 2).measurable).mul
      (Real.continuous_cos.measurable.comp
        (continuous_id.inner (continuous_const (y := w + t • stdBasis i))).measurable)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Metric.ball (0 : Vec3) π)) :=
    ((((P.measurable.comp continuous_norm.measurable).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
      (continuous_norm.pow 2).measurable).neg.mul
      (Real.continuous_sin.measurable.comp
        (continuous_id.inner (continuous_const (y := w + (0 : ℝ) • stdBasis i))).measurable)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (volume.restrict (Metric.ball (0 : Vec3) π)) := by
    refine (integrableOn_inv_norm_sq_ball Real.pi_pos).mono' (hF_meas 0) (ae_of_all _ fun k => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (P.bounds ‖k‖).1, abs_of_nonneg (sq_nonneg ‖k‖),
      div_eq_mul_inv]
    calc P.S ‖k‖ * (‖k‖ ^ 2)⁻¹ * |Real.cos ⟪k, w + (0 : ℝ) • stdBasis i⟫_ℝ|
        ≤ 1 * (‖k‖ ^ 2)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (P.bounds ‖k‖).2 (inv_nonneg.2 (sq_nonneg _)))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = (‖k‖ ^ 2)⁻¹ := by ring
  have hbound : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), ∀ t ∈ (Set.univ : Set ℝ),
      ‖F' t k‖ ≤ ‖k‖⁻¹ := by
    filter_upwards [hae] with k hk t _
    dsimp only [F']
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1,
      abs_of_nonneg (sq_nonneg ‖k‖)]
    calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.sin ⟪k, w + t • stdBasis i⟫_ℝ|
        ≤ 1 * ‖k‖ / ‖k‖ ^ 2 * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = ‖k‖⁻¹ := by field_simp [hk_pos.ne']
  have hdiff : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · k) (F' t k) t :=
    ae_of_all _ fun k t _ => by
      have harg : (fun s : ℝ => ⟪k, w + s • stdBasis i⟫_ℝ) = fun s => ⟪k, w⟫_ℝ + s * k i := by
        ext s; rw [inner_add_right, inner_smul_right, inner_stdBasis_right]
      have hlin : HasDerivAt (fun s : ℝ => ⟪k, w + s • stdBasis i⟫_ℝ) (k i) t := by
        rw [harg]
        simpa using ((hasDerivAt_id t).mul_const (k i)).const_add ⟪k, w⟫_ℝ
      have hcos : HasDerivAt (fun s : ℝ => Real.cos ⟪k, w + s • stdBasis i⟫_ℝ)
          (-Real.sin ⟪k, w + t • stdBasis i⟫_ℝ * k i) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos ⟪k, w + t • stdBasis i⟫_ℝ).comp t hlin
      have hmul := hcos.const_mul (P.S ‖k‖ / ‖k‖ ^ 2)
      convert hmul using 1
      dsimp only [F']; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound (integrableOn_inv_norm_ball Real.pi_pos) hdiff).2
  simpa only [F, F', zero_smul, add_zero] using hres

/-- Second directional derivative of `newtonKernelP` everywhere on `ℝ³`. -/
theorem hasDerivAt_gradNewtonKernelP (P : RadialBandProfile) (w : Vec3) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => gradNewtonKernelP P (w + t • stdBasis j) i)
      (hessNewtonKernelP P w i j) 0 := by
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  unfold gradNewtonKernelP hessNewtonKernelP
  have hneg : -((2 * π) ^ 3)⁻¹ *
      ∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ =
      ((2 * π) ^ 3)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) π, -(P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ := by
    simp_rw [neg_mul, integral_neg]; ring
  rw [hneg]
  refine HasDerivAt.const_mul _ ?_
  let F : ℝ → Vec3 → ℝ := fun t k => -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w + t • stdBasis j⟫_ℝ
  let F' : ℝ → Vec3 → ℝ := fun t k => -(P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w + t • stdBasis j⟫_ℝ
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Metric.ball (0 : Vec3) π)) := fun t =>
    ((((P.measurable.comp continuous_norm.measurable).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
      (continuous_norm.pow 2).measurable).neg.mul
      (Real.continuous_sin.measurable.comp
        (continuous_id.inner (continuous_const (y := w + t • stdBasis j))).measurable)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Metric.ball (0 : Vec3) π)) :=
    (((P.measurable.comp continuous_norm.measurable).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div
        (continuous_norm.pow 2).measurable)).neg.mul
      (Real.continuous_cos.measurable.comp
        (continuous_id.inner (continuous_const (y := w + (0 : ℝ) • stdBasis j))).measurable)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (volume.restrict (Metric.ball (0 : Vec3) π)) := by
    refine (integrableOn_inv_norm_ball Real.pi_pos).mono' (hF_meas 0) ?_
    filter_upwards [hae] with k hk
    dsimp only [F]
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1,
      abs_of_nonneg (sq_nonneg ‖k‖)]
    calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.sin ⟪k, w + (0 : ℝ) • stdBasis j⟫_ℝ|
        ≤ 1 * ‖k‖ / ‖k‖ ^ 2 * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = ‖k‖⁻¹ := by field_simp [hk_pos.ne']
  have hbound : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), ∀ t ∈ (Set.univ : Set ℝ),
      ‖F' t k‖ ≤ (1 : ℝ) := by
    filter_upwards [hae] with k hk t _
    dsimp only [F']
    have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
    have hfrac : |k i * k j / ‖k‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
      nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
    exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
      (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) hfrac)
      (abs_nonneg _) (Real.abs_cos_le_one _)
  have hdiff : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · k) (F' t k) t :=
    ae_of_all _ fun k t _ => by
      have harg : (fun s : ℝ => ⟪k, w + s • stdBasis j⟫_ℝ) = fun s => ⟪k, w⟫_ℝ + s * k j := by
        ext s; rw [inner_add_right, inner_smul_right, inner_stdBasis_right]
      have hlin : HasDerivAt (fun s : ℝ => ⟪k, w + s • stdBasis j⟫_ℝ) (k j) t := by
        rw [harg]
        simpa using ((hasDerivAt_id t).mul_const (k j)).const_add ⟪k, w⟫_ℝ
      have hsin : HasDerivAt (fun s : ℝ => Real.sin ⟪k, w + s • stdBasis j⟫_ℝ)
          (Real.cos ⟪k, w + t • stdBasis j⟫_ℝ * k j) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin ⟪k, w + t • stdBasis j⟫_ℝ).comp t hlin
      have hmul := hsin.const_mul (-(P.S ‖k‖ * k i / ‖k‖ ^ 2))
      convert hmul using 1
      dsimp only [F']; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hdiff).2
  simpa only [F, F', zero_smul, add_zero] using hres

/-- Continuity of `hessNewtonKernelP P · i j` everywhere on `ℝ³`. -/
lemma continuous_hessNewtonKernelP (P : RadialBandProfile) (i j : Fin 3) :
    Continuous (fun w : Vec3 => hessNewtonKernelP P w i j) := by
  unfold hessNewtonKernelP
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ : Vec3 => (1 : ℝ)) ?_ ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_
  · exact fun w => (((P.measurable.comp continuous_norm.measurable).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div
        (continuous_norm.pow 2).measurable)).mul
      (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  · intro w
    refine ae_of_all _ fun k => ?_
    by_cases hk : k = 0
    · simp [hk]
    · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
      have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
      have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
      have hfrac : |k i * k j / ‖k‖ ^ 2| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
        nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
      exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
        (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) hfrac)
        (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact ae_of_all _ fun k => continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.inner continuous_id))

/-- Continuity of `gradNewtonKernelP P` everywhere on `ℝ³`. -/
lemma continuous_gradNewtonKernelP (P : RadialBandProfile) :
    Continuous (gradNewtonKernelP P) := by
  unfold gradNewtonKernelP
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  refine continuous_const.mul ?_
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  refine continuous_of_dominated (bound := fun k : Vec3 => ‖k‖⁻¹) ?_ ?_
    (integrableOn_inv_norm_ball Real.pi_pos) ?_
  · exact fun w => ((((P.measurable.comp continuous_norm.measurable).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
      (continuous_norm.pow 2).measurable).neg.mul
      (Real.continuous_sin.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  · intro w
    filter_upwards [hae] with k hk
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1,
      abs_of_nonneg (sq_nonneg ‖k‖)]
    calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.sin ⟪k, w⟫_ℝ|
        ≤ 1 * ‖k‖ / ‖k‖ ^ 2 * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = ‖k‖⁻¹ := by field_simp [hk_pos.ne']
  · exact ae_of_all _ fun k => continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.inner continuous_id))

/-- `gradNewtonKernelP P` is `C¹` everywhere on `ℝ³` with exact partial derivatives `hessNewtonKernelP`. -/
lemma hasFDerivAt_gradNewtonKernelP_coord (P : RadialBandProfile) (w : Vec3) (i : Fin 3) :
    HasFDerivAt (fun x : Vec3 => gradNewtonKernelP P x i)
      (∑ j : Fin 3, (hessNewtonKernelP P w i j) • EuclideanSpace.proj (𝕜 := ℝ) j) w := by
  -- Use `ContDiff` / continuous partial derivatives via `hasFDerivAt_of_partial` via total derivative:
  -- Prove directly using `hasFDerivAt_integral_of_dominated_of_fderiv_le`.
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  let L : Vec3 →L[ℝ] ℝ := ∑ j : Fin 3, (hessNewtonKernelP P w i j) • EuclideanSpace.proj (𝕜 := ℝ) j
  have hL_eq : L = ((2 * π) ^ 3)⁻¹ •
      ∫ k in Metric.ball (0 : Vec3) π,
        (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) • innerSL ℝ k := by
    ext v
    have hv : v = ∑ j : Fin 3, v j • stdBasis j := by
      ext m; simp [Finset.sum_apply, stdBasis_apply]
    have hL_std : ∀ j : Fin 3, L (stdBasis j) = hessNewtonKernelP P w i j := fun j => by
      simp [L, stdBasis_apply]
    have hR_int : IntegrableOn (fun k : Vec3 =>
        (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) • innerSL ℝ k) (Metric.ball 0 π) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ ?_
      · have hm1 : Measurable (fun k : Vec3 => -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) :=
          ((((P.measurable.comp continuous_norm.measurable).mul
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
            (continuous_norm.pow 2).measurable).neg.mul
            (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable))
        exact (hm1.aestronglyMeasurable.smul (innerSL ℝ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ).continuous.aestronglyMeasurable)
      · filter_upwards [hae] with k hk
        have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul,
          abs_of_nonneg (P.bounds ‖k‖).1, abs_of_nonneg (sq_nonneg ‖k‖), innerSL_apply_norm]
        calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.cos ⟪k, w⟫_ℝ| * ‖k‖
            ≤ (1 * ‖k‖ / ‖k‖ ^ 2 * 1) * ‖k‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
                (norm_nonneg k)
          _ = 1 := by field_simp [hk_pos.ne']
    have hR_apply : (((2 * π) ^ 3)⁻¹ • ∫ k in Metric.ball (0 : Vec3) π,
        (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) • innerSL ℝ k) v =
        ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π,
          (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) * ⟪k, v⟫_ℝ := by
      rw [smul_apply, smul_eq_mul]
      congr 1
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hR_int
      simpa [ContinuousLinearMap.apply_apply, innerSL_apply_apply] using hcomp.symm
    rw [hR_apply, hv, map_sum]
    simp_rw [map_smul, smul_eq_mul, hL_std, inner_sum, inner_smul_right, inner_stdBasis_right,
      Finset.mul_sum]
    have hint_j : ∀ j : Fin 3, IntegrableOn (fun k : Vec3 =>
        (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) * (v j * k j)) (Metric.ball 0 π) volume := fun j => by
      refine (integrableOn_const (C := |v j|) measure_ball_lt_top.ne).mono' ?_ ?_
      · exact ((((((P.measurable.comp continuous_norm.measurable).mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
          (continuous_norm.pow 2).measurable).neg.mul
          (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).mul
          (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)).aestronglyMeasurable)
      · filter_upwards [hae] with k hk
        have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_mul,
          abs_of_nonneg (P.bounds ‖k‖).1, abs_of_nonneg (sq_nonneg ‖k‖)]
        have h1 : P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.cos ⟪k, w⟫_ℝ| * |k j| ≤ 1 := by
          calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.cos ⟪k, w⟫_ℝ| * |k j|
              ≤ (1 * ‖k‖ / ‖k‖ ^ 2 * 1) * ‖k‖ :=
                mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)) hkj (abs_nonneg _) (by positivity)
            _ = 1 := by field_simp [(norm_pos_iff.2 hk).ne']
        nlinarith [abs_nonneg (v j)]
    rw [integral_finsetSum Finset.univ fun j _ => hint_j j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hessNewtonKernelP
    have hpull : ∫ k in Metric.ball (0 : Vec3) π,
        (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) * (v j * k j) =
        -(v j * ∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ * (k i * k j / ‖k‖ ^ 2)) * Real.cos ⟪k, w⟫_ℝ) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun k => by ring)
    rw [hpull]; ring
  change HasFDerivAt (fun x : Vec3 => gradNewtonKernelP P x i) L w
  rw [hL_eq]
  change HasFDerivAt (fun x : Vec3 => ((2 * π) ^ 3)⁻¹ *
      ∫ k in Metric.ball (0 : Vec3) π, -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, x⟫_ℝ) _ w
  refine HasFDerivAt.const_mul ?_ _
  let F : Vec3 → Vec3 → ℝ := fun x k => -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, x⟫_ℝ
  let F' : Vec3 → Vec3 → Vec3 →L[ℝ] ℝ := fun x k =>
    (-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, x⟫_ℝ) • innerSL ℝ k
  have hF_meas : ∀ x : Vec3, AEStronglyMeasurable (F x) (volume.restrict (Metric.ball (0 : Vec3) π)) := fun x =>
    ((((P.measurable.comp continuous_norm.measurable).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
      (continuous_norm.pow 2).measurable).neg.mul
      (Real.continuous_sin.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Metric.ball (0 : Vec3) π)) := by
    have hm1 : Measurable (fun k : Vec3 => -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ) :=
      ((((P.measurable.comp continuous_norm.measurable).mul
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
        (continuous_norm.pow 2).measurable).neg.mul
        (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable))
    exact hm1.aestronglyMeasurable.smul (innerSL ℝ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ).continuous.aestronglyMeasurable
  have hF_int : Integrable (F w) (volume.restrict (Metric.ball (0 : Vec3) π)) := by
    refine (integrableOn_inv_norm_ball Real.pi_pos).mono' (hF_meas w) ?_
    filter_upwards [hae] with k hk
    dsimp only [F]
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1,
      abs_of_nonneg (sq_nonneg ‖k‖)]
    calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.sin ⟪k, w⟫_ℝ|
        ≤ 1 * ‖k‖ / ‖k‖ ^ 2 * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = ‖k‖⁻¹ := by field_simp [hk_pos.ne']
  have hbound : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), ∀ x ∈ Metric.ball w 1,
      ‖F' x k‖ ≤ (1 : ℝ) := by
    filter_upwards [hae] with k hk x _
    dsimp only [F']
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul,
      abs_of_nonneg (P.bounds ‖k‖).1, abs_of_nonneg (sq_nonneg ‖k‖), innerSL_apply_norm]
    calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.cos ⟪k, x⟫_ℝ| * ‖k‖
        ≤ (1 * ‖k‖ / ‖k‖ ^ 2 * 1) * ‖k‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (norm_nonneg k)
      _ = 1 := by field_simp [hk_pos.ne']
  have hdiff : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), ∀ x ∈ Metric.ball w 1,
      HasFDerivAt (F · k) (F' x k) x :=
    ae_of_all _ fun k x _ => by
      have hsin : HasFDerivAt (fun y : Vec3 => Real.sin ⟪k, y⟫_ℝ) (Real.cos ⟪k, x⟫_ℝ • innerSL ℝ k) x := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin ⟪k, x⟫_ℝ).comp_hasFDerivAt x (innerSL ℝ k).hasFDerivAt
      have hmul := hsin.const_mul (-(P.S ‖k‖ * k i / ‖k‖ ^ 2))
      convert hmul using 1
      dsimp only [F']
      ext v; simp [mul_assoc]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds w one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hdiff

/-- **Exact radial Sine-Integral representation of `𝒩_P(w)` for `w ≠ 0`**:
`𝒩_P(w) = -(2 π² ‖w‖)⁻¹ ∫₀^π P.S'(ρ) Si(ρ ‖w‖) dρ`. -/
theorem newtonKernelP_eq_radial_si (P : RadialBandProfile) {w : Vec3} (hw : w ≠ 0) :
    newtonKernelP P w =
      -(1 / (2 * π ^ 2 * ‖w‖)) * ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * sineIntegral (ρ * ‖w‖) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  -- Step 1: Complex integral equals `(newtonKernelP P w : ℂ)` (odd `sin` vanishes).
  have hC_eq : (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ k in Metric.ball (0 : Vec3) π,
        ((P.S ‖k‖ / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ)) =
      (newtonKernelP P w : ℂ) := by
    have hint_cos : IntegrableOn (fun k : Vec3 => (P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ)
        (Metric.ball 0 π) volume := by
      refine (integrableOn_inv_norm_sq_ball Real.pi_pos).mono' ?_ (ae_of_all _ fun k => ?_)
      · exact (((P.measurable.comp continuous_norm.measurable).div (continuous_norm.pow 2).measurable).mul
          (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (P.bounds ‖k‖).1,
          abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
        calc P.S ‖k‖ * (‖k‖ ^ 2)⁻¹ * |Real.cos ⟪k, w⟫_ℝ|
            ≤ 1 * (‖k‖ ^ 2)⁻¹ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (P.bounds ‖k‖).2 (inv_nonneg.2 (sq_nonneg _)))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = (‖k‖ ^ 2)⁻¹ := by ring
    have hint_sin : IntegrableOn (fun k : Vec3 => (P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ)
        (Metric.ball 0 π) volume := by
      refine (integrableOn_inv_norm_sq_ball Real.pi_pos).mono' ?_ (ae_of_all _ fun k => ?_)
      · exact (((P.measurable.comp continuous_norm.measurable).div (continuous_norm.pow 2).measurable).mul
          (Real.continuous_sin.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (P.bounds ‖k‖).1,
          abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
        calc P.S ‖k‖ * (‖k‖ ^ 2)⁻¹ * |Real.sin ⟪k, w⟫_ℝ|
            ≤ 1 * (‖k‖ ^ 2)⁻¹ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (P.bounds ‖k‖).2 (inv_nonneg.2 (sq_nonneg _)))
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = (‖k‖ ^ 2)⁻¹ := by ring
    have hsin_zero : ∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ = 0 := by
      have hmp := Measure.measurePreserving_neg (volume : Measure Vec3)
      have hset := hmp.setIntegral_image_emb (Homeomorph.neg Vec3).measurableEmbedding
        (fun k : Vec3 => (P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ) (Metric.ball (0 : Vec3) π)
      have himg : Neg.neg '' Metric.ball (0 : Vec3) π = Metric.ball (0 : Vec3) π := by
        ext k; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
        exact ⟨fun ⟨z, hz, hzk⟩ => by rw [← hzk, norm_neg]; exact hz,
          fun hk => ⟨-k, by rwa [norm_neg], neg_neg k⟩⟩
      rw [himg] at hset
      have hneg_eq : ∫ k in Metric.ball (0 : Vec3) π, (P.S ‖-k‖ / ‖-k‖ ^ 2) * Real.sin ⟪-k, w⟫_ℝ =
          -(∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
        rw [norm_neg, inner_neg_left, Real.sin_neg, mul_neg]
      rw [hneg_eq] at hset
      linarith
    have hsplit : (fun k : Vec3 => ((P.S ‖k‖ / ‖k‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ))) =
        fun k => (((P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) +
          Complex.I * (((P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) := by
      ext k
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hint_cosC : IntegrableOn (fun k : Vec3 => (((P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ))
        (Metric.ball 0 π) volume := Complex.ofRealCLM.integrable_comp hint_cos
    have hint_sinC : IntegrableOn (fun k : Vec3 => Complex.I * (((P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ))
        (Metric.ball 0 π) volume := (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
    have hof1 : ∫ k in Metric.ball (0 : Vec3) π, (((P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) =
        ((∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ / ‖k‖ ^ 2) * Real.cos ⟪k, w⟫_ℝ : ℝ) : ℂ) :=
      integral_ofReal
    have hof2 : ∫ k in Metric.ball (0 : Vec3) π, (((P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) =
        ((∫ k in Metric.ball (0 : Vec3) π, (P.S ‖k‖ / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ : ℝ) : ℂ) :=
      integral_ofReal
    rw [hsplit, integral_add hint_cosC hint_sinC, hof1, integral_const_mul, hof2, hsin_zero,
      Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rfl
  -- Step 2: Regularize `1 / ‖k‖²` by `1 / (‖k‖² + ε_n²)` and pass to the limit via `radialFourier3D_ball`.
  let ε : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos n))
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_L : Tendsto (fun n : ℕ => ∫ k in Metric.ball (0 : Vec3) π,
        ((P.S ‖k‖ / (‖k‖ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ)))
      atTop (𝓝 (∫ k in Metric.ball (0 : Vec3) π,
        ((P.S ‖k‖ / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun k => (‖k‖ ^ 2)⁻¹) ?_
      (integrableOn_inv_norm_sq_ball Real.pi_pos) ?_ ?_
    · intro n
      have hcont : Continuous (fun k : Vec3 =>
          ((P.S ‖k‖ / (‖k‖ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ))) :=
        (Complex.continuous_ofReal.comp ((P.continuous.comp continuous_norm).div
          ((continuous_norm.pow 2).add continuous_const) fun k =>
            (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne')).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [hae] with k hk
      have hden_pos : 0 < ‖k‖ ^ 2 + (ε n) ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (P.bounds ‖k‖).1 hden_pos.le),
        div_eq_mul_inv]
      have hle : (‖k‖ ^ 2 + (ε n) ^ 2)⁻¹ ≤ (‖k‖ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (norm_pos_iff.2 hk)) (by linarith [sq_nonneg (ε n)])
      calc P.S ‖k‖ * (‖k‖ ^ 2 + (ε n) ^ 2)⁻¹
          ≤ 1 * (‖k‖ ^ 2)⁻¹ :=
            mul_le_mul (P.bounds ‖k‖).2 hle (inv_nonneg.2 hden_pos.le) zero_le_one
        _ = (‖k‖ ^ 2)⁻¹ := one_mul _
    · filter_upwards [hae] with k hk
      have hden : Tendsto (fun n => ‖k‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖k‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.div hden (sq_pos_of_pos (norm_pos_iff.2 hk)).ne')).mul_const _
  have hlim_R : Tendsto (fun n : ℕ =>
        (((4 * π / ‖w‖ : ℝ) : ℂ) *
          ∫ ρ in (0 : ℝ)..π, (ρ : ℂ) * ((P.S ρ / (ρ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) *
            (Real.sin (ρ * ‖w‖) : ℂ)))
      atTop (𝓝 (((4 * π / ‖w‖ : ℝ) : ℂ) *
        ∫ ρ in (0 : ℝ)..π, ((P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖)) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖w‖) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hcont : Continuous (fun ρ : ℝ =>
          (ρ : ℂ) * ((P.S ρ / (ρ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) * (Real.sin (ρ * ‖w‖) : ℂ)) :=
        (Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
          (P.continuous.div ((continuous_pow 2).add continuous_const) fun ρ =>
            (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne'))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hden_pos : 0 < ρ ^ 2 + (ε n) ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le,
        Real.norm_of_nonneg (div_nonneg (P.bounds ρ).1 hden_pos.le),
        Real.norm_eq_abs]
      have hsin : |Real.sin (ρ * ‖w‖)| ≤ ρ * ‖w‖ := by
        calc |Real.sin (ρ * ‖w‖)| ≤ |ρ * ‖w‖| := Real.abs_sin_le_abs
          _ = ρ * ‖w‖ := abs_of_nonneg (mul_nonneg hρ.1.le hr.le)
      have hfrac : P.S ρ / (ρ ^ 2 + (ε n) ^ 2) ≤ (ρ ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        calc P.S ρ * (ρ ^ 2 + (ε n) ^ 2)⁻¹
            ≤ 1 * (ρ ^ 2)⁻¹ :=
              mul_le_mul (P.bounds ρ).2
                (inv_anti₀ (sq_pos_of_pos hρ.1) (by linarith [sq_nonneg (ε n)]))
                (inv_nonneg.2 hden_pos.le) zero_le_one
          _ = (ρ ^ 2)⁻¹ := one_mul _
      calc ρ * (P.S ρ / (ρ ^ 2 + (ε n) ^ 2)) * |Real.sin (ρ * ‖w‖)|
          ≤ ρ * (ρ ^ 2)⁻¹ * (ρ * ‖w‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfrac hρ.1.le) hsin (abs_nonneg _)
              (mul_nonneg hρ.1.le (inv_nonneg.2 (sq_nonneg ρ)))
        _ = ‖w‖ := by field_simp [hρ.1.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hden : Tendsto (fun n => ρ ^ 2 + (ε n) ^ 2) atTop (𝓝 (ρ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have h1 : Tendsto (fun n => (ρ : ℂ) * ((P.S ρ / (ρ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) *
            (Real.sin (ρ * ‖w‖) : ℂ))
          atTop (𝓝 ((ρ : ℂ) * ((P.S ρ / ρ ^ 2 : ℝ) : ℂ) * (Real.sin (ρ * ‖w‖) : ℂ))) :=
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.div hden (sq_pos_of_pos hρ.1).ne'))).mul_const _
      have htarget : (ρ : ℂ) * ((P.S ρ / ρ ^ 2 : ℝ) : ℂ) * (Real.sin (ρ * ‖w‖) : ℂ) =
          ((P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖)) : ℝ) : ℂ) := by
        rw [Real.sinc_of_ne_zero (mul_pos hρ.1 hr).ne']
        push_cast
        field_simp [Complex.ofReal_ne_zero.2 hρ.1.ne', Complex.ofReal_ne_zero.2 hr.ne']
      rwa [htarget] at h1
  have hagree : ∀ n : ℕ,
      (∫ k in Metric.ball (0 : Vec3) π,
        ((P.S ‖k‖ / (‖k‖ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫_ℝ : ℂ))) =
      (((4 * π / ‖w‖ : ℝ) : ℂ) *
        ∫ ρ in (0 : ℝ)..π, (ρ : ℂ) * ((P.S ρ / (ρ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ) *
          (Real.sin (ρ * ‖w‖) : ℂ)) := fun n => by
    have hcg : Continuous (fun ρ : ℝ => ((P.S ρ / (ρ ^ 2 + (ε n) ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (P.continuous.div ((continuous_pow 2).add continuous_const) fun ρ =>
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne')
    exact radialFourier3D_ball Real.pi_pos hcg.continuousOn hw
  have heq := tendsto_nhds_unique (hlim_L.congr hagree) hlim_R
  rw [heq, intervalIntegral.integral_ofReal] at hC_eq
  have hreal : newtonKernelP P w =
      (1 / (2 * π ^ 2 * ‖w‖)) * ∫ ρ in (0 : ℝ)..π, P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖)) := by
    have hC' : ((((2 * π) ^ 3 : ℝ)⁻¹ * (4 * π / ‖w‖) *
        ∫ ρ in (0 : ℝ)..π, P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖)) : ℝ) : ℂ) =
        (newtonKernelP P w : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc] using hC_eq
    have hinj := Complex.ofReal_injective hC'
    rw [← hinj]
    congr 1
    field_simp [Real.pi_pos.ne', hr.ne']
    ring
  -- Step 3: 1D IBP with `F(ρ) = P.S ρ * Si(ρ ‖w‖)` (`F(0) = 0`, `F(π) = 0`).
  have hd_ibp : ∀ ρ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun t : ℝ => P.S t * sineIntegral (t * ‖w‖))
        (deriv P.S ρ * sineIntegral (ρ * ‖w‖) + P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖))) ρ := fun ρ _ => by
    have hS' : HasDerivAt P.S (deriv P.S ρ) ρ :=
      (P.smooth.differentiable (by simp) ρ).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => t * ‖w‖) ‖w‖ ρ := by
      simpa using (hasDerivAt_id ρ).mul_const ‖w‖
    have hSi : HasDerivAt (fun t : ℝ => sineIntegral (t * ‖w‖)) (Real.sinc (ρ * ‖w‖) * ‖w‖) ρ := by
      simpa only [Function.comp_def] using (hasDerivAt_sineIntegral (ρ * ‖w‖)).comp ρ hlin
    convert hS'.mul hSi using 1
    ring
  have hcont_S' : Continuous (deriv P.S) := P.smooth.continuous_deriv (by simp)
  have hint_a : IntervalIntegrable (fun ρ : ℝ => deriv P.S ρ * sineIntegral (ρ * ‖w‖)) volume 0 π :=
    (hcont_S'.mul (Fourier.continuous_sineIntegral.comp
      (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hint_b : IntervalIntegrable (fun ρ : ℝ => P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖))) volume 0 π :=
    (P.continuous.mul (continuous_const.mul
      (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ibp (hint_a.add hint_b)
  rw [intervalIntegral.integral_add hint_a hint_b, P.eq_zero_pi, zero_mul,
    zero_mul, Fourier.sineIntegral_zero, mul_zero, sub_self] at hftc
  have hibp : ∫ ρ in (0 : ℝ)..π, P.S ρ * (‖w‖ * Real.sinc (ρ * ‖w‖)) =
      -(∫ ρ in (0 : ℝ)..π, deriv P.S ρ * sineIntegral (ρ * ‖w‖)) := by linarith
  rw [hreal, hibp]
  ring

/-- Auxiliary radial integral `G_P(r) := ∫₀^π P.S'(ρ) Si(ρ r) dρ`. -/
private def newtonRadialG (P : RadialBandProfile) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * sineIntegral (ρ * r)

/-- First derivative of `G_P(r)` for `r > 0`:
`G_P'(r) = r⁻¹ ∫₀^π P.S'(ρ) sin(ρ r) dρ`. -/
private lemma hasDerivAt_newtonRadialG (P : RadialBandProfile) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonRadialG P)
      (r⁻¹ * ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * r)) r := by
  unfold newtonRadialG
  have hcont_S' : Continuous (deriv P.S) := P.smooth.continuous_deriv (by simp)
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [← integral_const_mul]
  let F : ℝ → ℝ → ℝ := fun s ρ => deriv P.S ρ * sineIntegral (ρ * s)
  let F' : ℝ → ℝ → ℝ := fun s ρ => s⁻¹ * (deriv P.S ρ * Real.sin (ρ * s))
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.restrict (Ioc 0 π)) := fun s =>
    (hcont_S'.mul (Fourier.continuous_sineIntegral.comp
      (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r) (volume.restrict (Ioc 0 π)) :=
    (continuous_const.mul (hcont_S'.mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable
  have hF_int : Integrable (F r) (volume.restrict (Ioc 0 π)) :=
    ((hcont_S'.mul (Fourier.continuous_sineIntegral.comp
      (continuous_id.mul continuous_const))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hbound : ∀ᵐ ρ ∂(volume.restrict (Ioc 0 π)), ∀ s ∈ Metric.ball r (r / 2),
      ‖F' s ρ‖ ≤ (2 / r) * |deriv P.S ρ| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ _ s hs
    have hs_pos : r / 2 < s := by
      have hdist : |s - r| < r / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      linarith [(abs_lt.1 hdist).1]
    have hs_inv : s⁻¹ ≤ 2 / r := by
      rw [show (2 : ℝ) / r = (r / 2)⁻¹ by field_simp [hr.ne']]
      exact inv_anti₀ (by positivity) hs_pos.le
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (by linarith))]
    calc s⁻¹ * (|deriv P.S ρ| * |Real.sin (ρ * s)|)
        ≤ (2 / r) * (|deriv P.S ρ| * 1) :=
          mul_le_mul hs_inv (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = (2 / r) * |deriv P.S ρ| := by ring
  have hint_bd : Integrable (fun ρ : ℝ => (2 / r) * |deriv P.S ρ|) (volume.restrict (Ioc 0 π)) :=
    ((continuous_const.mul hcont_S'.abs).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hdiff : ∀ᵐ ρ ∂(volume.restrict (Ioc 0 π)), ∀ s ∈ Metric.ball r (r / 2),
      HasDerivAt (F · ρ) (F' s ρ) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ s hs
    have hs_pos : 0 < s := by
      have hdist : |s - r| < r / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      linarith [(abs_lt.1 hdist).1]
    have hlin : HasDerivAt (fun t : ℝ => ρ * t) ρ s := by
      simpa using (hasDerivAt_id s).const_mul ρ
    have hSi : HasDerivAt (fun t : ℝ => sineIntegral (ρ * t)) (Real.sinc (ρ * s) * ρ) s := by
      simpa only [Function.comp_def] using (hasDerivAt_sineIntegral (ρ * s)).comp s hlin
    have hmul := hSi.const_mul (deriv P.S ρ)
    convert hmul using 1
    dsimp only [F']
    rw [Real.sinc_of_ne_zero (mul_pos hρ.1 hs_pos).ne']
    field_simp [hρ.1.ne', hs_pos.ne']
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r (by positivity : 0 < r / 2))
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hint_bd hdiff).2

/-- Derivative of `H_P(r) := ∫₀^π P.S'(ρ) sin(ρ r) dρ`. -/
private lemma hasDerivAt_newtonRadialH (P : RadialBandProfile) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * s))
      (∫ ρ in (0 : ℝ)..π, (ρ * deriv P.S ρ) * Real.cos (ρ * r)) r := by
  have hcont_S' : Continuous (deriv P.S) := P.smooth.continuous_deriv (by simp)
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  let F : ℝ → ℝ → ℝ := fun s ρ => deriv P.S ρ * Real.sin (ρ * s)
  let F' : ℝ → ℝ → ℝ := fun s ρ => (ρ * deriv P.S ρ) * Real.cos (ρ * s)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.restrict (Ioc 0 π)) := fun s =>
    (hcont_S'.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r) (volume.restrict (Ioc 0 π)) :=
    (((continuous_id.mul hcont_S').mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable
  have hF_int : Integrable (F r) (volume.restrict (Ioc 0 π)) :=
    ((hcont_S'.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ᵐ ρ ∂(volume.restrict (Ioc 0 π)), ∀ s ∈ Metric.ball r 1,
      ‖F' s ρ‖ ≤ π * |deriv P.S ρ| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ s _
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ.1]
    calc ρ * |deriv P.S ρ| * |Real.cos (ρ * s)|
        ≤ π * |deriv P.S ρ| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hρ.2 (abs_nonneg _))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = π * |deriv P.S ρ| := mul_one _
  have hint_bd : Integrable (fun ρ : ℝ => π * |deriv P.S ρ|) (volume.restrict (Ioc 0 π)) :=
    ((continuous_const.mul hcont_S'.abs).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hdiff : ∀ᵐ ρ ∂(volume.restrict (Ioc 0 π)), ∀ s ∈ Metric.ball r 1,
      HasDerivAt (F · ρ) (F' s ρ) s :=
    ae_of_all _ fun ρ s _ => by
      have hlin : HasDerivAt (fun t : ℝ => ρ * t) ρ s := by
        simpa using (hasDerivAt_id s).const_mul ρ
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (ρ * t)) (Real.cos (ρ * s) * ρ) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ρ * s)).comp s hlin
      convert hsin.const_mul (deriv P.S ρ) using 1
      dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hint_bd hdiff).2

/-- Radial first derivative of `N_rad(r) = -(2 π² r)⁻¹ G_P(r)`. -/
private def newtonRadialDeriv (P : RadialBandProfile) (r : ℝ) : ℝ :=
  (newtonRadialG P r - (∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * r))) / (2 * π ^ 2 * r ^ 2)

/-- Radial second derivative of `N_rad(r)`. -/
private def newtonRadialDeriv2 (P : RadialBandProfile) (r : ℝ) : ℝ :=
  (-2 * newtonRadialG P r + 3 * (∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * r)) -
    r * (∫ ρ in (0 : ℝ)..π, (ρ * deriv P.S ρ) * Real.cos (ρ * r))) / (2 * π ^ 2 * r ^ 3)

private lemma hasDerivAt_norm_shift' {w : Vec3} (hw : w ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖w + t • stdBasis i‖) (w i / ‖w‖) 0 := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hsq : HasDerivAt (fun t : ℝ => ‖w + t • stdBasis i‖ ^ 2) (2 * w i) 0 := by
    have heq : (fun t : ℝ => ‖w + t • stdBasis i‖ ^ 2) = fun t => ‖w‖ ^ 2 + 2 * w i * t + t ^ 2 := by
      ext t
      rw [norm_add_sq_real, norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, inner_stdBasis_right]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => ‖w‖ ^ 2 + 2 * w i * t) (2 * w i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * w i)).const_add (‖w‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    convert h1.add h2 using 1
    ring
  have hsqrt := hsq.sqrt (by rw [zero_smul, add_zero]; exact pow_ne_zero 2 hr.ne')
  have hrew : (fun t : ℝ => Real.sqrt (‖w + t • stdBasis i‖ ^ 2)) = fun t => ‖w + t • stdBasis i‖ := by
    ext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [hrew, zero_smul, add_zero, Real.sqrt_sq hr.le] at hsqrt
  convert hsqrt using 1
  field_simp [hr.ne']

private lemma hasDerivAt_newtonRadial (P : RadialBandProfile) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => -(1 / (2 * π ^ 2 * s)) * newtonRadialG P s)
      (newtonRadialDeriv P r) r := by
  have h1 : HasDerivAt (fun s : ℝ => -(1 / (2 * π ^ 2 * s)))
      (1 / (2 * π ^ 2 * r ^ 2)) r := by
    have hden : HasDerivAt (fun s : ℝ => 2 * π ^ 2 * s) (2 * π ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * π ^ 2)
    have hinv := ((hasDerivAt_const r (1 : ℝ)).div hden (by positivity)).neg
    convert hinv using 1
    field_simp [Real.pi_pos.ne', hr.ne']
    ring
  have h2 := hasDerivAt_newtonRadialG P hr
  have hmul := h1.mul h2
  convert hmul using 1
  unfold newtonRadialDeriv
  set I₁ : ℝ := ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * r)
  field_simp [Real.pi_pos.ne', hr.ne']
  ring

private lemma hasDerivAt_newtonRadialDeriv (P : RadialBandProfile) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonRadialDeriv P) (newtonRadialDeriv2 P r) r := by
  unfold newtonRadialDeriv newtonRadialDeriv2
  have hG := hasDerivAt_newtonRadialG P hr
  have hH := hasDerivAt_newtonRadialH P r
  have hnum := hG.sub hH
  have hden : HasDerivAt (fun s : ℝ => 2 * π ^ 2 * s ^ 2) (4 * π ^ 2 * r) r := by
    convert (hasDerivAt_pow 2 r).const_mul (2 * π ^ 2) using 1
    ring
  have hq := hnum.div hden (by positivity)
  convert hq using 1
  simp only [Pi.sub_apply]
  set I₁ : ℝ := ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * r)
  set I₂ : ℝ := ∫ ρ in (0 : ℝ)..π, (ρ * deriv P.S ρ) * Real.cos (ρ * r)
  field_simp [Real.pi_pos.ne', hr.ne']
  ring

/-- Exact radial expression for `gradNewtonKernelP P w i` at `w ≠ 0`. -/
private lemma gradNewtonKernelP_eq_radial (P : RadialBandProfile) {w : Vec3} (hw : w ≠ 0) (i : Fin 3) :
    gradNewtonKernelP P w i = (newtonRadialDeriv P ‖w‖ / ‖w‖) * w i := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hD1 := hasDerivAt_newtonKernelP P w i
  have hD2 : HasDerivAt (fun t : ℝ => -(1 / (2 * π ^ 2 * ‖w + t • stdBasis i‖)) *
        newtonRadialG P ‖w + t • stdBasis i‖)
      ((newtonRadialDeriv P ‖w‖ / ‖w‖) * w i) 0 := by
    have hnr := hasDerivAt_newtonRadial P hr
    rw [show ‖w‖ = ‖w + (0 : ℝ) • stdBasis i‖ by simp] at hnr
    have hcomp := hnr.comp 0 (hasDerivAt_norm_shift' hw i)
    simp only [Function.comp_def, zero_smul, add_zero] at hcomp
    convert hcomp using 1
    ring
  have hev : (fun t : ℝ => newtonKernelP P (w + t • stdBasis i)) =ᶠ[𝓝 0]
      fun t => -(1 / (2 * π ^ 2 * ‖w + t • stdBasis i‖)) * newtonRadialG P ‖w + t • stdBasis i‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have hne : w + t • stdBasis i ≠ 0 := by
      intro h0
      have hnorm : ‖t • stdBasis i‖ = ‖w‖ := by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg]
      rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs] at hnorm
      have hlt : |t| < ‖w‖ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith
    exact newtonKernelP_eq_radial_si P hne
  exact hD1.unique (hD2.congr_of_eventuallyEq hev)

/-- Exact radial expression for `hessNewtonKernelP P w i j` at `w ≠ 0`. -/
private lemma hessNewtonKernelP_eq_radial (P : RadialBandProfile) {w : Vec3} (hw : w ≠ 0) (i j : Fin 3) :
    hessNewtonKernelP P w i j =
      (newtonRadialDeriv P ‖w‖ / ‖w‖) * (if i = j then 1 else 0) +
        (newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖) * (w i * w j / ‖w‖ ^ 2) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hD1 := hasDerivAt_gradNewtonKernelP P w i j
  let q : ℝ → ℝ := fun r => newtonRadialDeriv P r / r
  have hq_deriv : HasDerivAt q ((newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖) / ‖w‖) ‖w‖ := by
    have h1 := (hasDerivAt_newtonRadialDeriv P hr).div (hasDerivAt_id' ‖w‖) hr.ne'
    convert h1 using 1
    field_simp [hr.ne']
  have hcoord : HasDerivAt (fun t : ℝ => (w + t • stdBasis j) i) (if i = j then 1 else 0) 0 := by
    have heq : (fun t : ℝ => (w + t • stdBasis j) i) =
        fun t => w i + t * (if i = j then 1 else 0) := by
      ext t; simp [stdBasis_apply]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (w i)
  have hD2 : HasDerivAt (fun t : ℝ => q ‖w + t • stdBasis j‖ * (w + t • stdBasis j) i)
      ((newtonRadialDeriv P ‖w‖ / ‖w‖) * (if i = j then 1 else 0) +
        (newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖) * (w i * w j / ‖w‖ ^ 2)) 0 := by
    have hq0 := hq_deriv
    rw [show ‖w‖ = ‖w + (0 : ℝ) • stdBasis j‖ by simp] at hq0
    have hcomp := (hq0.comp 0 (hasDerivAt_norm_shift' hw j)).mul hcoord
    simp only [Function.comp_def, zero_smul, add_zero] at hcomp
    convert hcomp using 1
    dsimp only [q]
    field_simp [hr.ne']
    ring
  have hev : (fun t : ℝ => gradNewtonKernelP P (w + t • stdBasis j) i) =ᶠ[𝓝 0]
      fun t => q ‖w + t • stdBasis j‖ * (w + t • stdBasis j) i := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have hne : w + t • stdBasis j ≠ 0 := by
      intro h0
      have hnorm : ‖t • stdBasis j‖ = ‖w‖ := by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg]
      rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs] at hnorm
      have hlt : |t| < ‖w‖ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith
    exact gradNewtonKernelP_eq_radial P hne i
  exact hD1.unique (hD2.congr_of_eventuallyEq hev)

/-- **Paper II, Setting 8.1 & Lemma 8.4(ii) (`appB_cited.tex:78`)**:
Newton-gradient decay `‖∇𝒩_P(w)‖ ≤ C' / (1 + ‖w‖)²` for all `w ∈ ℝ³`. -/
theorem gradNewtonKernelP_decay (P : RadialBandProfile) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : Vec3, ‖gradNewtonKernelP P w‖ ≤ C' / (1 + ‖w‖) ^ 2 := by
  have hcont_S' : Continuous (deriv P.S) := P.smooth.continuous_deriv (by simp)
  let V₁ : ℝ := ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ|
  have hV₁_nn : 0 ≤ V₁ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _
  -- Uniform global bound `‖gradNewtonKernelP P w‖ ≤ √3 / 4` for all `w`.
  have hglob : ∀ w : Vec3, ‖gradNewtonKernelP P w‖ ≤ Real.sqrt 3 / 4 := fun w => by
    have hcomp : ∀ i : Fin 3, |gradNewtonKernelP P w i| ≤ 1 / 4 := fun i => by
      unfold gradNewtonKernelP
      simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 * π) ^ 3)⁻¹)]
      have hae : ∀ᵐ k : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
      have hint_le : |∫ k in Metric.ball (0 : Vec3) π, -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ| ≤
          ∫ k in Metric.ball (0 : Vec3) π, 1 / ‖k‖ := by
        calc |∫ k in Metric.ball (0 : Vec3) π, -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ|
            ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖-(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ k in Metric.ball (0 : Vec3) π, 1 / ‖k‖ := by
              have hint_inv : IntegrableOn (fun k : Vec3 => 1 / ‖k‖) (Metric.ball 0 π) volume := by
                simpa only [one_div] using integrableOn_inv_norm_ball Real.pi_pos
              refine integral_mono_ae ?_ hint_inv ?_
              · refine hint_inv.mono' ?_ ?_
                · exact ((((P.measurable.comp continuous_norm.measurable).mul
                    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).div
                    (continuous_norm.pow 2).measurable).neg.mul
                    (Real.continuous_sin.measurable.comp
                      (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable.norm
                · filter_upwards [hae] with k hk
                  have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
                  have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
                  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
                    abs_mul, abs_of_nonneg (P.bounds ‖k‖).1, abs_of_nonneg (sq_nonneg ‖k‖)]
                  calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.sin ⟪k, w⟫_ℝ|
                      ≤ 1 * ‖k‖ / ‖k‖ ^ 2 * 1 :=
                        mul_le_mul (div_le_div_of_nonneg_right
                          (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
                          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
                    _ = 1 / ‖k‖ := by field_simp [hk_pos.ne']
              · filter_upwards [hae] with k hk
                have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
                have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
                rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul,
                  abs_of_nonneg (P.bounds ‖k‖).1, abs_of_nonneg (sq_nonneg ‖k‖)]
                calc P.S ‖k‖ * |k i| / ‖k‖ ^ 2 * |Real.sin ⟪k, w⟫_ℝ|
                    ≤ 1 * ‖k‖ / ‖k‖ ^ 2 * 1 :=
                      mul_le_mul (div_le_div_of_nonneg_right
                        (mul_le_mul (P.bounds ‖k‖).2 hki (abs_nonneg _) zero_le_one) (sq_nonneg _))
                        (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
                  _ = 1 / ‖k‖ := by field_simp [hk_pos.ne']
      rw [integral_ball_inv_norm Real.pi_pos] at hint_le
      calc ((2 * π) ^ 3)⁻¹ *
            |∫ k in Metric.ball (0 : Vec3) π, -(P.S ‖k‖ * k i / ‖k‖ ^ 2) * Real.sin ⟪k, w⟫_ℝ|
          ≤ ((2 * π) ^ 3)⁻¹ * (2 * π * π ^ 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 1 / 4 := by field_simp [Real.pi_pos.ne']; ring
    have hsq : ‖gradNewtonKernelP P w‖ ^ 2 ≤ (Real.sqrt 3 / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h3 : ∑ i : Fin 3, ‖gradNewtonKernelP P w i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      linarith
    nlinarith [norm_nonneg (gradNewtonKernelP P w), show (0 : ℝ) ≤ Real.sqrt 3 / 4 by positivity]
  -- Decay for `w ≠ 0`: `|newtonRadialDeriv P r| ≤ ((π + 1) V₁ / (2 π²)) / r²`.
  let M : ℝ := (π + 1) * V₁ / (2 * π ^ 2)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  let C' : ℝ := max (4 * (Real.sqrt 3 / 4)) (4 * M)
  have hC'_nn : 0 ≤ C' := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C', hC'_nn, fun w => ?_⟩
  by_cases hw1 : ‖w‖ ≤ 1
  · have hden : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
    calc ‖gradNewtonKernelP P w‖
        ≤ Real.sqrt 3 / 4 := hglob w
      _ = (4 * (Real.sqrt 3 / 4)) / 4 := by ring
      _ ≤ C' / 4 := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
      _ ≤ C' / (1 + ‖w‖) ^ 2 := div_le_div_of_nonneg_left hC'_nn (by positivity) hden
  · push Not at hw1
    have hr : 0 < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 hr
    have hnorm_eq : ‖gradNewtonKernelP P w‖ = |newtonRadialDeriv P ‖w‖| := by
      have hsq : ‖gradNewtonKernelP P w‖ ^ 2 = |newtonRadialDeriv P ‖w‖| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, sq_abs]
        have hcomp : ∀ i : Fin 3, ‖gradNewtonKernelP P w i‖ ^ 2 =
            (newtonRadialDeriv P ‖w‖ / ‖w‖) ^ 2 * w i ^ 2 := fun i => by
          rw [Real.norm_eq_abs, sq_abs, gradNewtonKernelP_eq_radial P hw0 i, mul_pow]
        simp_rw [hcomp, ← Finset.mul_sum]
        have hsumw : ∑ i : Fin 3, w i ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [hsumw, div_pow]
        field_simp [hr.ne']
      nlinarith [norm_nonneg (gradNewtonKernelP P w), abs_nonneg (newtonRadialDeriv P ‖w‖)]
    have hG_bd : |newtonRadialG P ‖w‖| ≤ π * V₁ := by
      unfold newtonRadialG
      calc |∫ ρ in (0 : ℝ)..π, deriv P.S ρ * sineIntegral (ρ * ‖w‖)|
          ≤ ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ * sineIntegral (ρ * ‖w‖)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ ρ in (0 : ℝ)..π, π * |deriv P.S ρ| := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_S'.mul (Fourier.continuous_sineIntegral.comp
                (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
              ((continuous_const.mul hcont_S'.abs).intervalIntegrable _ _) fun ρ _ => ?_
            rw [abs_mul, mul_comm π]
            exact mul_le_mul_of_nonneg_left (abs_sineIntegral_le_pi _) (abs_nonneg _)
        _ = π * V₁ := intervalIntegral.integral_const_mul π _
    have hH_bd : |∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)| ≤ V₁ := by
      calc |∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)|
          ≤ ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ * Real.sin (ρ * ‖w‖)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ| := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_S'.mul (Real.continuous_sin.comp
                (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
              (hcont_S'.abs.intervalIntegrable _ _) fun ρ _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hd_bd : |newtonRadialDeriv P ‖w‖| ≤ M / ‖w‖ ^ 2 := by
      unfold newtonRadialDeriv
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π ^ 2 * ‖w‖ ^ 2)]
      have htri : |newtonRadialG P ‖w‖ - ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)| ≤
          (π + 1) * V₁ := by
        have := abs_sub (newtonRadialG P ‖w‖) (∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖))
        linarith
      calc |newtonRadialG P ‖w‖ - ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)| /
            (2 * π ^ 2 * ‖w‖ ^ 2)
          ≤ ((π + 1) * V₁) / (2 * π ^ 2 * ‖w‖ ^ 2) :=
            div_le_div_of_nonneg_right htri (by positivity)
        _ = M / ‖w‖ ^ 2 := by dsimp only [M]; ring
    have hden : (1 + ‖w‖) ^ 2 ≤ (2 * ‖w‖) ^ 2 := by nlinarith
    rw [hnorm_eq]
    calc |newtonRadialDeriv P ‖w‖|
        ≤ M / ‖w‖ ^ 2 := hd_bd
      _ = (4 * M) / (2 * ‖w‖) ^ 2 := by ring
      _ ≤ C' / (2 * ‖w‖) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C' / (1 + ‖w‖) ^ 2 := div_le_div_of_nonneg_left hC'_nn (by positivity) hden

/-- **Paper II, Setting 8.1 & Lemma 8.4(ii) (`appB_cited.tex:72`)**:
Hilbert–Schmidt decay `√(∑_{i,j} K_P(w)_{ij}²) ≤ C / (1 + ‖w‖)³` for all `w ∈ ℝ³`. -/
theorem transverseSmoothKernelP_hs_decay (P : RadialBandProfile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Vec3,
      Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2) ≤
        C / (1 + ‖w‖) ^ 3 := by
  have hcont_S' : Continuous (deriv P.S) := P.smooth.continuous_deriv (by simp)
  let u : ℝ → ℝ := fun ρ => ρ * deriv P.S ρ
  have hu_smooth : ContDiff ℝ ∞ u :=
    contDiff_id.mul (contDiff_infty_iff_deriv.1 P.smooth).2
  have hu_pi : u π = 0 := by
    have hev : P.S =ᶠ[𝓝 π] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show π - P.δ₁ < π by linarith [P.δ₁_pos])] with s hs
      exact P.eq_zero_near_pi s hs.le
    simp [u, hev.deriv_eq, deriv_const]
  let V₁ : ℝ := ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ|
  let V₂ : ℝ := ∫ ρ in (0 : ℝ)..π, |deriv u ρ|
  have hV₁_nn : 0 ≤ V₁ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _
  have hV₂_nn : 0 ≤ V₂ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _
  obtain ⟨C_S, hCS_nn, hCS⟩ := schwartzKernelS_superpoly_decay P 3
  -- Uniform entrywise bound `|K_P(w)_{ij}| ≤ π / 6` for all `w`.
  have hglob_entry : ∀ (w : Vec3) (i j : Fin 3), |transverseSmoothKernelP P w i j| ≤ π / 6 := fun w i j => by
    unfold transverseSmoothKernelP
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hbd_mat : ∀ k : Vec3, |transverseProjMat k i j| ≤ 1 := fun k => by
      unfold transverseProjMat
      split_ifs with hk hij
      · norm_num
      · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hki : k i ^ 2 ≤ ‖k‖ ^ 2 := by
          have h1 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
          nlinarith [sq_abs (k i), abs_nonneg (k i)]
        have h0 : 0 ≤ k i * k j / ‖k‖ ^ 2 := by subst hij; exact div_nonneg (by nlinarith) hpos.le
        have h1 : k i * k j / ‖k‖ ^ 2 ≤ 1 := by subst hij; exact (div_le_one hpos).2 (by linarith)
        rw [abs_le]; constructor <;> linarith
      · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        rw [zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
        nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
    have hm_mat : Measurable (fun k : Vec3 => transverseProjMat k i j) := by
      unfold transverseProjMat
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact measurable_const.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable)
    have hint_le : |∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ| ≤
        (volume (Metric.ball (0 : Vec3) π)).toReal := by
      calc |∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ|
          ≤ ∫ k in Metric.ball (0 : Vec3) π, ‖P.S ‖k‖ * transverseProjMat k i j * Real.cos ⟪k, w⟫_ℝ‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _k in Metric.ball (0 : Vec3) π, (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const measure_ball_lt_top.ne)
              measurableSet_ball fun k _ => ?_
            · refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_
                (ae_of_all _ fun k => ?_)
              · exact (((P.measurable.comp continuous_norm.measurable).mul hm_mat).mul
                  (Real.continuous_cos.measurable.comp
                    (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable.norm
              · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (P.bounds ‖k‖).1]
                exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
                  (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
                  (abs_nonneg _) (Real.abs_cos_le_one _)
            · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
              exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
                (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
                (abs_nonneg _) (Real.abs_cos_le_one _)
        _ = (volume (Metric.ball (0 : Vec3) π)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [volume_ball_vec3 Real.pi_pos] at hint_le
    have hcalc : ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3) = π / 6 := by
      field_simp [Real.pi_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq hcalc
  -- Entrywise `O(‖w‖⁻³)` bound for `w ≠ 0`.
  let M_H : ℝ := ((4 * π + 5) * V₁ + V₂) / (2 * π ^ 2)
  have hMH_nn : 0 ≤ M_H := by dsimp only [M_H]; positivity
  let M_entry : ℝ := C_S + M_H
  have hMentry_nn : 0 ≤ M_entry := add_nonneg hCS_nn hMH_nn
  let C : ℝ := max (8 * (π / 2)) (8 * (3 * M_entry))
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC_nn, fun w => ?_⟩
  by_cases hw1 : ‖w‖ ≤ 1
  · have hden : (1 + ‖w‖) ^ 3 ≤ 8 := by
      have h2 : 1 + ‖w‖ ≤ 2 := by linarith
      calc (1 + ‖w‖) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
        _ = 8 := by norm_num
    have hhs_le : Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2) ≤ π / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsum : ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2 ≤
          ∑ _i : Fin 3, ∑ _j : Fin 3, (π / 6) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hglob_entry w i j) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    calc Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2)
        ≤ π / 2 := hhs_le
      _ = (8 * (π / 2)) / 8 := by ring
      _ ≤ C / 8 := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
      _ ≤ C / (1 + ‖w‖) ^ 3 := div_le_div_of_nonneg_left hC_nn (by positivity) hden
  · push Not at hw1
    have hr : 0 < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 hr
    have hG_bd : |newtonRadialG P ‖w‖| ≤ π * V₁ := by
      unfold newtonRadialG
      calc |∫ ρ in (0 : ℝ)..π, deriv P.S ρ * sineIntegral (ρ * ‖w‖)|
          ≤ ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ * sineIntegral (ρ * ‖w‖)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ ρ in (0 : ℝ)..π, π * |deriv P.S ρ| := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_S'.mul (Fourier.continuous_sineIntegral.comp
                (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
              ((continuous_const.mul hcont_S'.abs).intervalIntegrable _ _) fun ρ _ => ?_
            rw [abs_mul, mul_comm π]
            exact mul_le_mul_of_nonneg_left (abs_sineIntegral_le_pi _) (abs_nonneg _)
        _ = π * V₁ := intervalIntegral.integral_const_mul π _
    have hH_bd : |∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)| ≤ V₁ := by
      calc |∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)|
          ≤ ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ * Real.sin (ρ * ‖w‖)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ ρ in (0 : ℝ)..π, |deriv P.S ρ| := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_S'.mul (Real.continuous_sin.comp
                (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
              (hcont_S'.abs.intervalIntegrable _ _) fun ρ _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    -- One 1D IBP on `∫₀^π u(ρ) cos(ρ ‖w‖) dρ` gives `‖w‖ * |∫ u cos| ≤ V₂`.
    have hu_cos_bd : ‖w‖ * |∫ ρ in (0 : ℝ)..π, u ρ * Real.cos (ρ * ‖w‖)| ≤ V₂ := by
      have hibp := integral_mul_cos_ibp (hu_smooth.of_le (by simp)) hu_pi hr
      rw [hibp, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      calc |∫ ρ in (0 : ℝ)..π, deriv u ρ * Real.sin (ρ * ‖w‖)|
          ≤ ∫ ρ in (0 : ℝ)..π, |deriv u ρ * Real.sin (ρ * ‖w‖)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ ρ in (0 : ℝ)..π, |deriv u ρ| := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              (((hu_smooth.continuous_deriv (by simp)).mul
                (Real.continuous_sin.comp (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
              ((hu_smooth.continuous_deriv (by simp)).abs.intervalIntegrable _ _)
              fun ρ _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hd1_bd : |newtonRadialDeriv P ‖w‖ / ‖w‖| ≤ ((π + 1) * V₁) / (2 * π ^ 2 * ‖w‖ ^ 3) := by
      unfold newtonRadialDeriv
      rw [div_div, abs_div, abs_of_pos (by positivity : 0 < 2 * π ^ 2 * ‖w‖ ^ 2 * ‖w‖)]
      have htri : |newtonRadialG P ‖w‖ - ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)| ≤
          (π + 1) * V₁ := by
        have := abs_sub (newtonRadialG P ‖w‖) (∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖))
        linarith
      calc |newtonRadialG P ‖w‖ - ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)| /
            (2 * π ^ 2 * ‖w‖ ^ 2 * ‖w‖)
          ≤ ((π + 1) * V₁) / (2 * π ^ 2 * ‖w‖ ^ 2 * ‖w‖) :=
            div_le_div_of_nonneg_right htri (by positivity)
        _ = ((π + 1) * V₁) / (2 * π ^ 2 * ‖w‖ ^ 3) := by ring
    have hd2_bd : |newtonRadialDeriv2 P ‖w‖| ≤ ((2 * π + 3) * V₁ + V₂) / (2 * π ^ 2 * ‖w‖ ^ 3) := by
      unfold newtonRadialDeriv2
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π ^ 2 * ‖w‖ ^ 3)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      set A := newtonRadialG P ‖w‖
      set B := ∫ ρ in (0 : ℝ)..π, deriv P.S ρ * Real.sin (ρ * ‖w‖)
      set D := ∫ ρ in (0 : ℝ)..π, u ρ * Real.cos (ρ * ‖w‖)
      have h1 : |-2 * A + 3 * B - ‖w‖ * D| ≤ 2 * |A| + 3 * |B| + ‖w‖ * |D| := by
        have ha1 := abs_sub (-2 * A + 3 * B) (‖w‖ * D)
        have ha2 := abs_add_le (-2 * A) (3 * B)
        rw [abs_mul, abs_of_pos hr] at ha1
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ha2
        linarith
      linarith [hG_bd, hH_bd, hu_cos_bd]
    have hentry_bd : ∀ i j : Fin 3, |transverseSmoothKernelP P w i j| ≤ M_entry / ‖w‖ ^ 3 := fun i j => by
      rw [transverseSmoothKernelP_eq_schwartz_add_hess]
      have hS_bd : |(if i = j then schwartzKernelS P.S w else 0)| ≤ C_S / ‖w‖ ^ 3 := by
        have hS1 := hCS w
        have hS2 : C_S / (1 + ‖w‖) ^ 3 ≤ C_S / ‖w‖ ^ 3 :=
          div_le_div_of_nonneg_left hCS_nn (pow_pos hr 3)
            (pow_le_pow_left₀ hr.le (by linarith) 3)
        split_ifs
        · exact hS1.trans hS2
        · rw [abs_zero]; positivity
      have hH_entry : |hessNewtonKernelP P w i j| ≤ M_H / ‖w‖ ^ 3 := by
        rw [hessNewtonKernelP_eq_radial P hw0 i j]
        have hwij : |w i * w j / ‖w‖ ^ 2| ≤ 1 := by
          have hwi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
          have hwj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
          rw [abs_div, abs_mul, abs_of_pos (pow_pos hr 2), div_le_one (pow_pos hr 2)]
          nlinarith [abs_nonneg (w i), abs_nonneg (w j)]
        have hdel : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have htri : |(newtonRadialDeriv P ‖w‖ / ‖w‖) * (if i = j then 1 else 0) +
              (newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖) * (w i * w j / ‖w‖ ^ 2)| ≤
            2 * |newtonRadialDeriv P ‖w‖ / ‖w‖| + |newtonRadialDeriv2 P ‖w‖| := by
          have ha1 := abs_add_le
            ((newtonRadialDeriv P ‖w‖ / ‖w‖) * (if i = j then 1 else 0))
            ((newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖) * (w i * w j / ‖w‖ ^ 2))
          have ha2 := abs_sub (newtonRadialDeriv2 P ‖w‖) (newtonRadialDeriv P ‖w‖ / ‖w‖)
          rw [abs_mul, abs_mul] at ha1
          have hm1 : |newtonRadialDeriv P ‖w‖ / ‖w‖| * |(if i = j then (1 : ℝ) else 0)| ≤
              |newtonRadialDeriv P ‖w‖ / ‖w‖| := mul_le_of_le_one_right (abs_nonneg _) hdel
          have hm2 : |newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖| * |w i * w j / ‖w‖ ^ 2| ≤
              |newtonRadialDeriv2 P ‖w‖ - newtonRadialDeriv P ‖w‖ / ‖w‖| :=
            mul_le_of_le_one_right (abs_nonneg _) hwij
          linarith
        have hMH_eq : 2 * (((π + 1) * V₁) / (2 * π ^ 2 * ‖w‖ ^ 3)) +
            ((2 * π + 3) * V₁ + V₂) / (2 * π ^ 2 * ‖w‖ ^ 3) = M_H / ‖w‖ ^ 3 := by
          dsimp only [M_H]; ring
        linarith
      calc |(if i = j then schwartzKernelS P.S w else 0) + hessNewtonKernelP P w i j|
          ≤ |(if i = j then schwartzKernelS P.S w else 0)| + |hessNewtonKernelP P w i j| :=
            abs_add_le _ _
        _ ≤ C_S / ‖w‖ ^ 3 + M_H / ‖w‖ ^ 3 := add_le_add hS_bd hH_entry
        _ = M_entry / ‖w‖ ^ 3 := by dsimp only [M_entry]; ring
    have hhs_r : Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2) ≤
        (3 * M_entry) / ‖w‖ ^ 3 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsum : ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2 ≤
          ∑ _i : Fin 3, ∑ _j : Fin 3, (M_entry / ‖w‖ ^ 3) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hentry_bd i j) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      calc ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2
          ≤ 3 * (3 * (M_entry / ‖w‖ ^ 3) ^ 2) := hsum
        _ = ((3 * M_entry) / ‖w‖ ^ 3) ^ 2 := by ring
    have hden : (1 + ‖w‖) ^ 3 ≤ (2 * ‖w‖) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2)
        ≤ (3 * M_entry) / ‖w‖ ^ 3 := hhs_r
      _ = (8 * (3 * M_entry)) / (2 * ‖w‖) ^ 3 := by ring
      _ ≤ C / (2 * ‖w‖) ^ 3 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C / (1 + ‖w‖) ^ 3 := div_le_div_of_nonneg_left hC_nn (by positivity) hden

/-! #### 1.3 Cross Product, Curl, and Exact Vector-Potential Identity `K_P(w) e_l = curl(∇𝒩_P × e_l)` -/

/-- 3D real vector cross product `u × v`. -/
def cross3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma cross3_apply_zero (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
lemma cross3_apply_one (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
lemma cross3_apply_two (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma norm_cross3_sq_le (u v : Vec3) : ‖cross3 u v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  have hlagrange : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
      ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2) =
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by ring
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

lemma sum_norm_cross3_stdBasis_sq (u : Vec3) :
    ∑ l : Fin 3, ‖cross3 u (stdBasis l)‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two, stdBasis_apply]
  norm_num; ring

/-- Vector potential column `a_{P, l}(w) := ∇𝒩_P(w) × e_l` (`appB_cited.tex:78`). -/
def vectorPotKernelP (P : RadialBandProfile) (l : Fin 3) (w : Vec3) : Vec3 :=
  cross3 (gradNewtonKernelP P w) (stdBasis l)

/-- Exact curl identity: for every `w : Vec3` and `i, l : Fin 3`,
`(curl a_{P, l})(w)_i = K_P(w)_{il}` (`appB_cited.tex:78`). -/
theorem curl_vectorPotKernelP_eq (P : RadialBandProfile) (w : Vec3) (l : Fin 3) :
    let dp (r j : Fin 3) : ℝ := fderiv ℝ (fun x : Vec3 => vectorPotKernelP P l x r) w (stdBasis j)
    dp 2 1 - dp 1 2 = transverseSmoothKernelP P w 0 l ∧
    dp 0 2 - dp 2 0 = transverseSmoothKernelP P w 1 l ∧
    dp 1 0 - dp 0 1 = transverseSmoothKernelP P w 2 l := by
  intro dp
  have hd_a : ∀ r j : Fin 3,
      dp r j = cross3 (WithLp.toLp 2 fun k => hessNewtonKernelP P w k j) (stdBasis l) r := fun r j => by
    dsimp only [dp, vectorPotKernelP]
    fin_cases r
    · have hfd := ((hasFDerivAt_gradNewtonKernelP_coord P w 1).mul_const (stdBasis l 2)).sub
        ((hasFDerivAt_gradNewtonKernelP_coord P w 2).mul_const (stdBasis l 1))
      have hfun : (fun x : Vec3 => cross3 (gradNewtonKernelP P x) (stdBasis l) 0) =
          (fun x : Vec3 => gradNewtonKernelP P x 1 * stdBasis l 2) -
          (fun x : Vec3 => gradNewtonKernelP P x 2 * stdBasis l 1) := by
        ext x; simp [cross3_apply_zero]
      change fderiv ℝ (fun x : Vec3 => cross3 (gradNewtonKernelP P x) (stdBasis l) 0) w (stdBasis j) =
        cross3 (WithLp.toLp 2 fun k => hessNewtonKernelP P w k j) (stdBasis l) 0
      rw [hfun, hfd.fderiv]
      simp only [cross3_apply_zero, sub_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, stdBasis_apply, smul_eq_mul]
      simp [EuclideanSpace.proj]
    · have hfd := ((hasFDerivAt_gradNewtonKernelP_coord P w 2).mul_const (stdBasis l 0)).sub
        ((hasFDerivAt_gradNewtonKernelP_coord P w 0).mul_const (stdBasis l 2))
      have hfun : (fun x : Vec3 => cross3 (gradNewtonKernelP P x) (stdBasis l) 1) =
          (fun x : Vec3 => gradNewtonKernelP P x 2 * stdBasis l 0) -
          (fun x : Vec3 => gradNewtonKernelP P x 0 * stdBasis l 2) := by
        ext x; simp [cross3_apply_one]
      change fderiv ℝ (fun x : Vec3 => cross3 (gradNewtonKernelP P x) (stdBasis l) 1) w (stdBasis j) =
        cross3 (WithLp.toLp 2 fun k => hessNewtonKernelP P w k j) (stdBasis l) 1
      rw [hfun, hfd.fderiv]
      simp only [cross3_apply_one, sub_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, stdBasis_apply, smul_eq_mul]
      simp [EuclideanSpace.proj]
    · have hfd := ((hasFDerivAt_gradNewtonKernelP_coord P w 0).mul_const (stdBasis l 1)).sub
        ((hasFDerivAt_gradNewtonKernelP_coord P w 1).mul_const (stdBasis l 0))
      have hfun : (fun x : Vec3 => cross3 (gradNewtonKernelP P x) (stdBasis l) 2) =
          (fun x : Vec3 => gradNewtonKernelP P x 0 * stdBasis l 1) -
          (fun x : Vec3 => gradNewtonKernelP P x 1 * stdBasis l 0) := by
        ext x; simp [cross3_apply_two]
      change fderiv ℝ (fun x : Vec3 => cross3 (gradNewtonKernelP P x) (stdBasis l) 2) w (stdBasis j) =
        cross3 (WithLp.toLp 2 fun k => hessNewtonKernelP P w k j) (stdBasis l) 2
      rw [hfun, hfd.fderiv]
      simp only [cross3_apply_two, sub_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, stdBasis_apply, smul_eq_mul]
      simp [EuclideanSpace.proj]
  have hsym : ∀ a b : Fin 3, hessNewtonKernelP P w a b = hessNewtonKernelP P w b a := fun a b => by
    unfold hessNewtonKernelP
    congr 1; refine setIntegral_congr_fun measurableSet_ball fun k _ => by ring
  have hlap := neg_sum_hessNewtonKernelP_diag P w
  rw [Fin.sum_univ_three] at hlap
  have hdecomp := fun i => transverseSmoothKernelP_eq_schwartz_add_hess P w i l
  simp_rw [hd_a, hdecomp]
  fin_cases l <;>
    (refine ⟨?_, ?_, ?_⟩ <;>
      (simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, stdBasis_apply]
       try linarith [hlap, hsym 0 1, hsym 0 2, hsym 1 2]))

/-! ### Section 2: Compact Self-Adjoint Spectral Decomposition of `X = S P_σ S` -/

/-! #### 2.1. Exact identification `PaperII.transverseProjBand = PaperI.bandProjR3` and Countable Hilbert Basis -/

/-- The unitary componentwise Fourier transforms in Paper I and Paper II are identical. -/
lemma vecPhysFourierₗᵢ_eq_vec3PhysFourierₗᵢ (f : FieldL2C) :
    vecPhysFourierₗᵢ f = PaperI.vec3PhysFourierₗᵢ f := by
  have hcomp : ∀ i : Fin 3,
      fieldCompLp i (PaperI.vec3PhysFourierₗᵢ f) = physFourierₗᵢ 3 (fieldCompLp i f) := fun i => by
    have hproj_eq : ∀ g : FieldL2C, fieldCompLp i g = (PaperI.vec3CProjCLM i).compLp g := fun _ => rfl
    have hlp : (PaperI.lpVec3CEquiv (PaperI.vec3PhysFourierₗᵢ f)).ofLp i =
        physFourierₗᵢ 3 (fieldCompLp i f) := by
      simp only [PaperI.vec3PhysFourierₗᵢ, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hcomp_equiv : ∀ h : FieldL2C, (PaperI.lpVec3CEquiv h).ofLp i = fieldCompLp i h := fun _ => rfl
    rw [← hcomp_equiv, hlp]
  apply Lp.ext
  have hall : ∀ᵐ k : Vec3, ∀ i : Fin 3,
      (vecPhysFourierₗᵢ f : Vec3 → Vec3C) k i = (PaperI.vec3PhysFourierₗᵢ f : Vec3 → Vec3C) k i := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [vecPhysFourierₗᵢ_comp_ae f i,
      fieldCompLp_coeFn_ae i (PaperI.vec3PhysFourierₗᵢ f)] with k h1 h2
    rw [h1, ← h2, hcomp i]
  filter_upwards [hall] with k hk
  ext i; exact hk i

lemma vecPhysFourierₗᵢ_symm_eq_vec3PhysFourierₗᵢ_symm (g : FieldL2C) :
    vecPhysFourierₗᵢ.symm g = PaperI.vec3PhysFourierₗᵢ.symm g := by
  apply vecPhysFourierₗᵢ.injective
  rw [vecPhysFourierₗᵢ.apply_symm_apply, vecPhysFourierₗᵢ_eq_vec3PhysFourierₗᵢ,
    PaperI.vec3PhysFourierₗᵢ.apply_symm_apply]

/-- Exact operator equality between Paper II's `transverseProjBand` (`1_{|k| ≤ π} Π_∞`) and
Paper I's `bandProjR3` (`1_{|k| < π} Π_∞`). -/
theorem transverseProjBand_eq_bandProjR3 :
    transverseProjBand = PaperI.bandProjR3 := by
  ext1 f
  simp only [transverseProjBand, PaperI.bandProjR3, transverseProjInf, smoothBandOp,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rw [vecPhysFourierₗᵢ_symm_eq_vec3PhysFourierₗᵢ_symm, vecPhysFourierₗᵢ_eq_vec3PhysFourierₗᵢ]
  congr 1
  apply Lp.ext
  have hsphere : (Metric.sphere (0 : Vec3) π)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact Measure.addHaar_sphere volume (0 : Vec3) π
  filter_upwards [hsphere,
    momRadialMul_coeFn_ae measurable_bandIndicator bandIndicator_bounds _,
    momTransverseProjInf_coeFn_ae (PaperI.vec3PhysFourierₗᵢ f),
    PaperI.momBandProjR3_coeFn_ae (PaperI.vec3PhysFourierₗᵢ f)] with k hk_sph h1 h2 h3
  rw [h1, h2, h3]
  have hne : ‖k‖ ≠ π := fun h => hk_sph (by simpa [Metric.mem_sphere, dist_zero_right] using h)
  by_cases hlt : ‖k‖ < π
  · simp [bandIndicator, hlt, hlt.le]; rfl
  · have hgt : π < ‖k‖ := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    simp [bandIndicator, hlt, not_le.2 hgt]

/-- Exact operator equality between `regionProj ℰ hℰ` and `PaperI.indicatorMulOp ℰ hℰ`. -/
lemma regionProj_eq_indicatorMulOp (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    regionProj ℰ hℰ = PaperI.indicatorMulOp ℰ hℰ := by
  ext1 f
  apply Lp.ext
  filter_upwards [regionProj_coeFn_ae ℰ hℰ f, PaperI.indicatorMulOp_coeFn_ae hℰ f] with x h1 h2
  exact h1.trans h2.symm

lemma regionProj_adjoint (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    (regionProj ℰ hℰ).adjoint = regionProj ℰ hℰ := by
  rw [regionProj_eq_indicatorMulOp, PaperI.indicatorMulOp_adjoint]

lemma transverseProjBand_adjoint :
    transverseProjBand.adjoint = transverseProjBand := by
  rw [transverseProjBand_eq_bandProjR3, PaperI.bandProjR3_adjoint]

lemma transverseProjBand_comp_self :
    transverseProjBand.comp transverseProjBand = transverseProjBand := by
  rw [transverseProjBand_eq_bandProjR3, PaperI.bandProjR3_comp_self]

lemma smoothBandOp_adjoint {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) :
    (smoothBandOp hS_m hS_bd).adjoint = smoothBandOp hS_m hS_bd := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact smoothBandOp_symmetric hS_m hS_bd g f

lemma lerayProj_adjoint (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    (lerayProj ℰ hℰ).adjoint = lerayProj ℰ hℰ := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact projCLM_symmetric (leraySubspace ℰ) g f

lemma externalOp_adjoint {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    (externalOp hS_m hS_bd ℰ hℰ).adjoint = externalOp hS_m hS_bd ℰ hℰ := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact externalOp_symmetric hS_m hS_bd ℰ hℰ g f

section CountableBasis

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus

private lemma inner_stdBasisC_left' (l : Fin 3) (v : Vec3C) :
    ⟪stdBasisC l, v⟫_ℂ = v l := by
  simp [stdBasisC, PiLp.inner_apply]

/-- Half-open unit cube `∏ i, (z i, z i + 1]` in `Vec3` for `z : Fin 3 → ℤ`. -/
private def unitCubeIoc (z : Fin 3 → ℤ) : Set Vec3 :=
  {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)}

private lemma unitCubeIoc_eq_preimage (z : Fin 3 → ℤ) :
    unitCubeIoc z = (vecMeasurableEquivPi 3) ⁻¹'
      Set.univ.pi (fun i : Fin 3 => Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)) := by
  ext x
  simp only [unitCubeIoc, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rfl

private lemma measurableSet_unitCubeIoc (z : Fin 3 → ℤ) :
    MeasurableSet (unitCubeIoc z) := by
  rw [unitCubeIoc_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage
    (vecMeasurableEquivPi 3).measurable

private lemma volume_unitCubeIoc (z : Fin 3 → ℤ) : volume (unitCubeIoc z) = 1 := by
  rw [unitCubeIoc_eq_preimage, (measurePreserving_vecMeasurableEquivPi 3).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioc]

private lemma unitCubeIoc_disjoint {z₁ z₂ : Fin 3 → ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (unitCubeIoc z₁) (unitCubeIoc z₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.2 hlt
    linarith [(hx1 i).2, (hx2 i).1]
  · have hle : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.2 hgt
    linarith [(hx2 i).2, (hx1 i).1]

private lemma iUnion_unitCubeIoc_eq_univ :
    ⋃ z : Fin 3 → ℤ, unitCubeIoc z = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun i => Int.ceil (x i) - 1, fun i => ?_⟩
  simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
  exact ⟨by linarith [Int.ceil_lt_add_one (x i)], Int.le_ceil (x i)⟩

private lemma tileMode_memLp (z n : Fin 3 → ℤ) (l : Fin 3) :
    MemLp ((unitCubeIoc z).indicator (fun x : Vec3 =>
      mFourier n (fun i => (x i : UnitAddCircle)) • stdBasisC l)) 2 volume := by
  have hm : Measurable (fun x : Vec3 =>
      mFourier n (fun i => (x i : UnitAddCircle)) • stdBasisC l) := by
    have hmap : Measurable (fun x : Vec3 => (fun i : Fin 3 => (x i : UnitAddCircle))) :=
      Measurable.of_eval fun i =>
        AddCircle.measurable_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
    exact ((mFourier n).continuous.measurable.comp hmap).smul measurable_const
  have hmeas_ind : AEStronglyMeasurable ((unitCubeIoc z).indicator (fun x : Vec3 =>
      mFourier n (fun i => (x i : UnitAddCircle)) • stdBasisC l)) volume :=
    (hm.indicator (measurableSet_unitCubeIoc z)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas_ind).2 ?_
  have heq : (fun x : Vec3 => ‖(unitCubeIoc z).indicator (fun x : Vec3 =>
        mFourier n (fun i => (x i : UnitAddCircle)) • stdBasisC l) x‖ ^ 2) =
      (unitCubeIoc z).indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ unitCubeIoc z
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_smul]
      have hmf : ‖mFourier n (fun i => (x i : UnitAddCircle))‖ = 1 := by
        simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
          Finset.prod_const_one]
      have hstd : ‖stdBasisC l‖ = 1 := by simp [stdBasisC]
      rw [hmf, hstd, one_mul, one_pow]
    · simp [Set.indicator_of_notMem hx]
  rw [heq, integrable_indicator_iff (measurableSet_unitCubeIoc z)]
  exact integrableOn_const (by rw [volume_unitCubeIoc]; exact ENNReal.one_ne_top)

private def tileMode (p : (Fin 3 → ℤ) × (Fin 3 → ℤ) × Fin 3) : FieldL2C :=
  (tileMode_memLp p.1 p.2.1 p.2.2).toLp _

private lemma tileMode_coeFn_ae (z n : Fin 3 → ℤ) (l : Fin 3) :
    (tileMode (z, n, l) : Vec3 → Vec3C) =ᵐ[volume]
      (unitCubeIoc z).indicator (fun x : Vec3 =>
        mFourier n (fun i => (x i : UnitAddCircle)) • stdBasisC l) :=
  (tileMode_memLp z n l).coeFn_toLp

/-- Existence of an explicit countable orthonormal Hilbert basis of `FieldL2C = L²(ℝ³; ℂ³)` formed by
tiling `ℝ³` into half-open unit cubes `(z_i, z_i + 1]³` with multivariate Fourier modes. -/
theorem exists_countableFieldL2Basis :
    Nonempty (HilbertBasis ((Fin 3 → ℤ) × (Fin 3 → ℤ) × Fin 3) ℂ FieldL2C) := by
  refine ⟨?_⟩
  have horth : Orthonormal ℂ tileMode := by
    rw [orthonormal_iff_ite]
    rintro ⟨z₁, n₁, l₁⟩ ⟨z₂, n₂, l₂⟩
    rw [L2.inner_def]
    by_cases hz : z₁ = z₂
    · subst hz
      by_cases hl : l₁ = l₂
      · subst hl
        have hae : (fun x : Vec3 => ⟪(tileMode (z₁, n₁, l₁) : Vec3 → Vec3C) x,
              (tileMode (z₁, n₂, l₁) : Vec3 → Vec3C) x⟫_ℂ) =ᵐ[volume]
            (unitCubeIoc z₁).indicator (fun x : Vec3 =>
              ⟪mFourier n₁ (fun i => (x i : UnitAddCircle)),
                mFourier n₂ (fun i => (x i : UnitAddCircle))⟫_ℂ) := by
          filter_upwards [tileMode_coeFn_ae z₁ n₁ l₁, tileMode_coeFn_ae z₁ n₂ l₁] with x h1 h2
          rw [h1, h2]
          by_cases hx : x ∈ unitCubeIoc z₁
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
              inner_smul_left, inner_smul_right, inner_stdBasisC_left', stdBasisC_apply]
            simp only [↓reduceIte, mul_one, RCLike.inner_apply]
            ring
          · simp [Set.indicator_of_notMem hx]
        rw [integral_congr_ae hae, integral_indicator (measurableSet_unitCubeIoc z₁)]
        have hpi_eq : ∫ x in unitCubeIoc z₁,
              ⟪mFourier n₁ (fun i => (x i : UnitAddCircle)),
                mFourier n₂ (fun i => (x i : UnitAddCircle))⟫_ℂ =
            ∫ x : Fin 3 → ℝ in {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (z₁ i : ℝ) ((z₁ i : ℝ) + 1)},
              ⟪mFourier n₁ (fun i => (x i : UnitAddCircle)),
                mFourier n₂ (fun i => (x i : UnitAddCircle))⟫_ℂ := by
          have hmp := measurePreserving_vecMeasurableEquivPi 3
          have hs_eq : unitCubeIoc z₁ = (vecMeasurableEquivPi 3) ⁻¹'
              {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (z₁ i : ℝ) ((z₁ i : ℝ) + 1)} := by
            ext x; rfl
          rw [hs_eq]
          exact hmp.setIntegral_preimage_emb (vecMeasurableEquivPi 3).measurableEmbedding
            (fun y : Fin 3 → ℝ => ⟪mFourier n₁ (fun i => (y i : UnitAddCircle)),
              mFourier n₂ (fun i => (y i : UnitAddCircle))⟫_ℂ)
            {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (z₁ i : ℝ) ((z₁ i : ℝ) + 1)}
        rw [hpi_eq, ← integral_preimage (fun t : UnitAddTorus (Fin 3) => ⟪mFourier n₁ t, mFourier n₂ t⟫_ℂ)
          (fun i => (z₁ i : ℝ))]
        have horth_T := orthonormal_iff_ite.1 (orthonormal_mFourier (d := Fin 3)) n₁ n₂
        have hL2_T : ⟪mFourierLp (d := Fin 3) 2 n₁, mFourierLp (d := Fin 3) 2 n₂⟫_ℂ =
            ∫ t : UnitAddTorus (Fin 3), ⟪mFourier n₁ t, mFourier n₂ t⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_mFourierLp (d := Fin 3) 2 n₁,
            coeFn_mFourierLp (d := Fin 3) 2 n₂] with t h1 h2
          rw [h1, h2]
        rw [← hL2_T, horth_T]
        simp
      · have hne : (z₁, n₁, l₁) ≠ (z₁, n₂, l₂) := fun h => hl (by injection h with _ h'; injection h')
        simp only [hne, ↓reduceIte]
        have hae : (fun x : Vec3 => ⟪(tileMode (z₁, n₁, l₁) : Vec3 → Vec3C) x,
              (tileMode (z₁, n₂, l₂) : Vec3 → Vec3C) x⟫_ℂ) =ᵐ[volume] fun _ => 0 := by
          filter_upwards [tileMode_coeFn_ae z₁ n₁ l₁, tileMode_coeFn_ae z₁ n₂ l₂] with x h1 h2
          rw [h1, h2]
          by_cases hx : x ∈ unitCubeIoc z₁
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, inner_smul_left, inner_smul_right,
              inner_stdBasisC_left', stdBasisC_apply]
            simp [hl]
          · simp [Set.indicator_of_notMem hx]
        rw [integral_congr_ae hae, integral_zero]
    · have hne : (z₁, n₁, l₁) ≠ (z₂, n₂, l₂) := fun h => hz (by injection h)
      simp only [hne, ↓reduceIte]
      have hdisj := unitCubeIoc_disjoint hz
      have hae : (fun x : Vec3 => ⟪(tileMode (z₁, n₁, l₁) : Vec3 → Vec3C) x,
            (tileMode (z₂, n₂, l₂) : Vec3 → Vec3C) x⟫_ℂ) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [tileMode_coeFn_ae z₁ n₁ l₁, tileMode_coeFn_ae z₂ n₂ l₂] with x h1 h2
        rw [h1, h2]
        by_cases hx1 : x ∈ unitCubeIoc z₁
        · have hx2 : x ∉ unitCubeIoc z₂ := Set.disjoint_left.1 hdisj hx1
          simp [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2]
        · simp [Set.indicator_of_notMem hx1]
      rw [integral_congr_ae hae, integral_zero]
  refine HilbertBasis.mkOfOrthogonalEqBot horth ?_
  rw [Submodule.eq_bot_iff]
  intro f hf
  -- Show `f = 0` a.e. on every `unitCubeIoc z` and every component `l : Fin 3`.
  have hzero_cube : ∀ (z : Fin 3 → ℤ) (l : Fin 3),
      ∀ᵐ x ∂(volume.restrict (unitCubeIoc z)), f x l = 0 := fun z l => by
    let eIoc := measurableEquivPiIoc (fun i : Fin 3 => (z i : ℝ))
    let g_fn : UnitAddTorus (Fin 3) → ℂ := fun t => f (WithLp.toLp 2 (eIoc t).1) l
    have hset_meas : MeasurableSet {x : Fin 3 → ℝ | ∀ i : Fin 3, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)} := by
      have heq : {x : Fin 3 → ℝ | ∀ i : Fin 3, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)} =
          Set.univ.pi (fun i : Fin 3 => Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)) := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hmp_sub : MeasurePreserving (fun t : UnitAddTorus (Fin 3) => WithLp.toLp 2 (eIoc t).1)
        volume (volume.restrict (unitCubeIoc z)) := by
      have hmp1 := measurePreserving_equivPiIoc (fun i : Fin 3 => (z i : ℝ))
      have hmp2 : MeasurePreserving (Subtype.val : {x : Fin 3 → ℝ // ∀ i, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)} →
            Fin 3 → ℝ)
          (Measure.comap Subtype.val volume)
          (volume.restrict {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)}) :=
        ⟨measurable_subtype_coe, map_comap_subtype_coe hset_meas volume⟩
      have hmp3 : MeasurePreserving (vecMeasurableEquivPi 3).symm
          (volume.restrict {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)})
          (volume.restrict (unitCubeIoc z)) := by
        refine ⟨(vecMeasurableEquivPi 3).symm.measurable, ?_⟩
        have h1 := (measurePreserving_vecMeasurableEquivPi_symm 3).restrict_preimage_emb
          (vecMeasurableEquivPi 3).symm.measurableEmbedding (unitCubeIoc z)
        have hpre : (vecMeasurableEquivPi 3).symm ⁻¹' unitCubeIoc z =
            {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (z i : ℝ) ((z i : ℝ) + 1)} := by
          ext x; rfl
        rw [hpre] at h1
        exact h1.map_eq
      exact (hmp3.comp hmp2).comp hmp1
    have hemb_sub : MeasurableEmbedding (fun t : UnitAddTorus (Fin 3) => WithLp.toLp 2 (eIoc t).1) :=
      ((vecMeasurableEquivPi 3).symm.measurableEmbedding.comp
        (MeasurableEmbedding.subtype_coe hset_meas)).comp eIoc.measurableEmbedding
    have hg_mem : MemLp g_fn 2 (volume : Measure (UnitAddTorus (Fin 3))) := by
      have hf_comp : MemLp (fun x : Vec3 => f x l) 2 (volume.restrict (unitCubeIoc z)) :=
        ((Lp.memLp (fieldCompLp l f)).ae_eq (fieldCompLp_coeFn_ae l f)).restrict (unitCubeIoc z)
      exact hf_comp.comp_measurePreserving hmp_sub
    let g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))) := hg_mem.toLp g_fn
    have hg_orth : ∀ n : Fin 3 → ℤ, ⟪mFourierBasis n, g⟫_ℂ = 0 := fun n => by
      have h0 : ⟪tileMode (z, n, l), f⟫_ℂ = 0 := by
        have hmem : tileMode (z, n, l) ∈ Submodule.span ℂ (Set.range tileMode) :=
          Submodule.subset_span ⟨(z, n, l), rfl⟩
        exact (hf (tileMode (z, n, l)) hmem)
      rw [L2.inner_def] at h0 ⊢
      have hlhs : ∫ t : UnitAddTorus (Fin 3), ⟪(mFourierBasis n : UnitAddTorus (Fin 3) → ℂ) t, (g : UnitAddTorus (Fin 3) → ℂ) t⟫_ℂ =
          ∫ t : UnitAddTorus (Fin 3), ⟪mFourier n t, g_fn t⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mFourierLp (d := Fin 3) 2 n, hg_mem.coeFn_toLp] with t h1 h2
        rw [coe_mFourierBasis, h1, h2]
      rw [hlhs]
      have hrhs : ∫ x : Vec3, ⟪(tileMode (z, n, l) : Vec3 → Vec3C) x, (f : Vec3 → Vec3C) x⟫_ℂ =
          ∫ x in unitCubeIoc z, ⟪mFourier n (fun i => (x i : UnitAddCircle)), f x l⟫_ℂ := by
        have hae : (fun x : Vec3 => ⟪(tileMode (z, n, l) : Vec3 → Vec3C) x, (f : Vec3 → Vec3C) x⟫_ℂ) =ᵐ[volume]
            (unitCubeIoc z).indicator (fun x : Vec3 => ⟪mFourier n (fun i => (x i : UnitAddCircle)), f x l⟫_ℂ) := by
          filter_upwards [tileMode_coeFn_ae z n l] with x hx
          rw [hx]
          by_cases hxz : x ∈ unitCubeIoc z
          · rw [Set.indicator_of_mem hxz, Set.indicator_of_mem hxz, inner_smul_left,
              inner_stdBasisC_left', RCLike.inner_apply]; ring
          · simp [Set.indicator_of_notMem hxz]
        rw [integral_congr_ae hae, integral_indicator (measurableSet_unitCubeIoc z)]
      rw [hrhs] at h0
      have hpull := hmp_sub.integral_comp hemb_sub (fun x : Vec3 =>
        ⟪mFourier n (fun i => (x i : UnitAddCircle)), f x l⟫_ℂ)
      have hfn_eq : (fun t : UnitAddTorus (Fin 3) =>
            ⟪mFourier n (fun i => ((WithLp.toLp 2 (eIoc t).1 : Vec3) i : UnitAddCircle)),
              f (WithLp.toLp 2 (eIoc t).1) l⟫_ℂ) =
          fun t => ⟪mFourier n t, g_fn t⟫_ℂ := by
        funext t
        have hmk : (fun i : Fin 3 => ((WithLp.toLp 2 (eIoc t).1 : Vec3) i : UnitAddCircle)) = t := by
          funext i
          change (AddCircle.equivIoc 1 (z i : ℝ)).symm (AddCircle.equivIoc 1 (z i : ℝ) (t i)) = t i
          exact (AddCircle.equivIoc 1 (z i : ℝ)).symm_apply_apply (t i)
        rw [hmk]
      rw [← hfn_eq, hpull, h0]
    have hg0 : g = 0 := by
      apply (mFourierBasis (d := Fin 3)).repr.injective
      ext n
      rw [map_zero]
      change (mFourierBasis (d := Fin 3)).repr g n = 0
      rw [HilbertBasis.repr_apply_apply, hg_orth n]
    have hg_ae0 : g_fn =ᵐ[volume] fun _ => 0 := by
      have htoe : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[volume] g_fn := hg_mem.coeFn_toLp
      rw [hg0] at htoe
      filter_upwards [htoe, Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))] with t h1 h2
      exact h1.symm.trans h2
    have hpush : (volume.restrict (unitCubeIoc z)) {x : Vec3 | f x l ≠ 0} = 0 := by
      have hm_set : NullMeasurableSet {x : Vec3 | f x l ≠ 0} (volume.restrict (unitCubeIoc z)) := by
        have hm1 : AEMeasurable (fun x : Vec3 => f x l) (volume.restrict (unitCubeIoc z)) :=
          ((Lp.memLp (fieldCompLp l f)).ae_eq (fieldCompLp_coeFn_ae l f)).aestronglyMeasurable.aemeasurable.restrict
        exact hm1.nullMeasurable (measurableSet_singleton (0 : ℂ)).compl
      rw [← hmp_sub.measure_preimage hm_set]
      exact ae_iff.1 hg_ae0
    exact ae_iff.2 hpush
  apply Lp.ext
  filter_upwards [Lp.coeFn_zero Vec3C 2 (volume : Measure Vec3),
    (by
      have hall : ∀ z : Fin 3 → ℤ, ∀ᵐ x ∂(volume.restrict (unitCubeIoc z)), f x = 0 := fun z => by
        have hcomp : ∀ᵐ x ∂(volume.restrict (unitCubeIoc z)), ∀ l : Fin 3, f x l = 0 :=
          ae_all_iff.2 fun l => hzero_cube z l
        filter_upwards [hcomp] with x hx
        ext l; exact hx l
      have hmeas_zero : (volume : Measure Vec3) {x : Vec3 | f x ≠ 0} = 0 := by
        have hsub : {x : Vec3 | f x ≠ 0} ⊆ ⋃ z : Fin 3 → ℤ, (unitCubeIoc z ∩ {x : Vec3 | f x ≠ 0}) := by
          intro x hx
          have hmem : x ∈ ⋃ z : Fin 3 → ℤ, unitCubeIoc z := by
            rw [iUnion_unitCubeIoc_eq_univ]; trivial
          obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hmem
          exact Set.mem_iUnion.2 ⟨z, hz, hx⟩
        refine measure_mono_null hsub (measure_iUnion_null fun z => ?_)
        have hz0 : (volume.restrict (unitCubeIoc z)) {x : Vec3 | f x ≠ 0} = 0 := ae_iff.1 (hall z)
        rwa [Measure.restrict_apply' (measurableSet_unitCubeIoc z), Set.inter_comm] at hz0
      exact ae_iff.2 hmeas_zero : ∀ᵐ x : Vec3, f x = 0)] with x h0 hf0
  rw [hf0, h0, Pi.zero_apply]

end CountableBasis

/-! #### 2.2. Hilbert–Schmidt Implies Compact & Compactness of `X = S P_σ S` -/

/-- Any bounded linear operator `B : H₁ →L[ℂ] H₂` with finite Hilbert–Schmidt norm
`∑_i ‖B (b i)‖² < ∞` in a Hilbert basis `b` is a compact operator. -/
theorem isCompactOperator_of_hilbertSchmidt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ι : Type*} (b : HilbertBasis ι ℂ H₁) (B : H₁ →L[ℂ] H₂)
    (hhs : Summable (fun i : ι => ‖B (b i)‖ ^ 2)) :
    IsCompactOperator B := by
  classical
  let rank1 (i : ι) : H₁ →L[ℂ] H₂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (B (b i))).comp (innerSL ℂ (b i))
  have hrank1_comp : ∀ i : ι, IsCompactOperator (rank1 i) := fun i =>
    (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (B (b i)))
  let F (s : Finset ι) : H₁ →L[ℂ] H₂ := ∑ i ∈ s, rank1 i
  have hF_comp : ∀ s : Finset ι, IsCompactOperator (F s) := fun s => by
    induction s using Finset.induction with
    | empty =>
      dsimp only [F]; rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert a s ha ih =>
      dsimp only [F]; rw [Finset.sum_insert ha]
      exact (hrank1_comp a).add ih
  let tail (s : Finset ι) : ℝ := ∑' i : ι, if i ∈ s then 0 else ‖B (b i)‖ ^ 2
  have htail_sum : ∀ s : Finset ι, Summable (fun i : ι => if i ∈ s then 0 else ‖B (b i)‖ ^ 2) := fun s =>
    hhs.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> first | exact le_rfl | exact sq_nonneg _)
  have htail_nn : ∀ s : Finset ι, 0 ≤ tail s := fun s =>
    tsum_nonneg fun i => by split_ifs <;> positivity
  have htail_eq : ∀ s : Finset ι,
      tail s = (∑' i : ι, ‖B (b i)‖ ^ 2) - ∑ i ∈ s, ‖B (b i)‖ ^ 2 := fun s => by
    have hfin : Summable (fun i : ι => if i ∈ s then ‖B (b i)‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := s) fun i hi => by simp [hi]
    have hadd : (∑' i : ι, if i ∈ s then ‖B (b i)‖ ^ 2 else 0) + tail s =
        ∑' i : ι, ‖B (b i)‖ ^ 2 := by
      rw [← hfin.tsum_add (htail_sum s)]
      refine tsum_congr fun i => by by_cases hi : i ∈ s <;> simp [hi]
    have hfin_eq : (∑' i : ι, if i ∈ s then ‖B (b i)‖ ^ 2 else 0) = ∑ i ∈ s, ‖B (b i)‖ ^ 2 := by
      rw [tsum_eq_sum (s := s) fun i hi => by simp [hi]]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    linarith
  have hnorm_le : ∀ s : Finset ι, ‖F s - B‖ ≤ Real.sqrt (tail s) := fun s => by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hBx : HasSum (fun i : ι => ⟪b i, x⟫_ℂ • B (b i)) (B x) := by
      have h1 := (b.hasSum_repr x).map B.toAddMonoidHom B.continuous
      refine h1.congr_fun fun i => ?_
      change ⟪b i, x⟫_ℂ • B (b i) = B (b.repr x i • b i)
      rw [map_smul, b.repr_apply_apply]
    have hFsx : HasSum (fun i : ι => if i ∈ s then ⟪b i, x⟫_ℂ • B (b i) else 0) (F s x) := by
      have hval : F s x = ∑ i ∈ s, ⟪b i, x⟫_ℂ • B (b i) := by
        simp only [F, FunLike.coe_sum, Finset.sum_apply, rank1,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          innerSL_apply_apply]
      have hhas : HasSum (fun i : ι => if i ∈ s then ⟪b i, x⟫_ℂ • B (b i) else 0)
          (∑ i ∈ s, if i ∈ s then ⟪b i, x⟫_ℂ • B (b i) else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi => by simp [hi]
      have hsum_eq : (∑ i ∈ s, if i ∈ s then ⟪b i, x⟫_ℂ • B (b i) else 0) = F s x := by
        rw [hval]; exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rwa [hsum_eq] at hhas
    have hdiff : HasSum (fun i : ι => if i ∈ s then (0 : H₂) else ⟪b i, x⟫_ℂ • B (b i)) ((B - F s) x) := by
      have hsub := hBx.sub hFsx
      refine hsub.congr_fun fun i => ?_
      by_cases hi : i ∈ s <;> simp [hi]
    have hpx : HasSum (fun i : ι => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
      have h1 := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
      have hpt : (fun i : ι => Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) =
          fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
        funext i
        change (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪b i, x⟫_ℂ‖ ^ 2
        rw [← inner_conj_symm x (b i)]
        have hmul : starRingEnd ℂ ⟪b i, x⟫_ℂ * ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.conj_mul]; norm_cast
        rw [hmul, Complex.ofReal_re]
      have hxx : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) x
      rw [← hpt, ← hxx]
      exact h1
    have hdiff_norm : Tendsto (fun t : Finset ι => ‖∑ i ∈ t, (if i ∈ s then (0 : H₂) else ⟪b i, x⟫_ℂ • B (b i))‖)
        atTop (𝓝 ‖(B - F s) x‖) :=
      (continuous_norm.tendsto _).comp hdiff
    refine le_of_tendsto hdiff_norm (Filter.Eventually.of_forall fun t : Finset ι => ?_)
    have htri : ‖∑ i ∈ t, (if i ∈ s then (0 : H₂) else ⟪b i, x⟫_ℂ • B (b i))‖ ≤
        ∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ * (if i ∈ s then 0 else ‖B (b i)‖) := by
      refine (norm_sum_le t _).trans (Finset.sum_le_sum fun i _ => ?_)
      by_cases hi : i ∈ s
      · simp [hi]
      · simp [hi, norm_smul]
    have hcs_sq : (∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ * (if i ∈ s then 0 else ‖B (b i)‖)) ^ 2 ≤
        (∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ ^ 2) * (∑ i ∈ t, (if i ∈ s then 0 else ‖B (b i)‖) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq t (fun i => ‖⟪b i, x⟫_ℂ‖) (fun i => if i ∈ s then 0 else ‖B (b i)‖)
    have hsum1 : ∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hpx.tsum_eq]
      exact hpx.summable.sum_le_tsum t fun _ _ => sq_nonneg _
    have hsum2 : ∑ i ∈ t, (if i ∈ s then 0 else ‖B (b i)‖) ^ 2 ≤ tail s := by
      have heq : (∑ i ∈ t, (if i ∈ s then 0 else ‖B (b i)‖) ^ 2) =
          ∑ i ∈ t, (if i ∈ s then 0 else ‖B (b i)‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [heq]
      exact (htail_sum s).sum_le_tsum t fun i _ => by split_ifs <;> positivity
    have hprod_le : (∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ * (if i ∈ s then 0 else ‖B (b i)‖)) ^ 2 ≤
        (Real.sqrt (tail s) * ‖x‖) ^ 2 := by
      calc (∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ * (if i ∈ s then 0 else ‖B (b i)‖)) ^ 2
          ≤ (∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ ^ 2) * (∑ i ∈ t, (if i ∈ s then 0 else ‖B (b i)‖) ^ 2) := hcs_sq
        _ ≤ ‖x‖ ^ 2 * tail s := mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (Real.sqrt (tail s) * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (htail_nn s), mul_comm]
    have hcs : ∑ i ∈ t, ‖⟪b i, x⟫_ℂ‖ * (if i ∈ s then 0 else ‖B (b i)‖) ≤ Real.sqrt (tail s) * ‖x‖ := by
      have hsq := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (by split_ifs <;> positivity)),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hsq
    exact htri.trans hcs
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := ∑' i : ι, ‖B (b i)‖ ^ 2) |>.sub hhs.hasSum
    rw [sub_self] at h1
    exact h1.congr fun s => (htail_eq s).symm
  have hsqrt_tend : Tendsto (fun s : Finset ι => Real.sqrt (tail s)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htail_tend
  have hnorm_tend : Tendsto (fun s : Finset ι => ‖F s - B‖) atTop (𝓝 0) :=
    squeeze_zero (fun s => norm_nonneg _) hnorm_le hsqrt_tend
  have hF_tend : Tendsto F atTop (𝓝 B) := tendsto_iff_norm_sub_tendsto_zero.2 hnorm_tend
  exact isCompactOperator_of_tendsto hF_tend (Filter.Eventually.of_forall hF_comp)

private lemma tsum_norm_sq_eq_tsum_norm_adjoint_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    ∑' i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
      ∑' i : ι, ENNReal.ofReal (‖T.adjoint (b i)‖ ^ 2) := by
  have h1 := PaperI.opTrace_adjoint_comp_eq_tsum_norm_sq b T
  have h2 := PaperI.opTrace_adjoint_mul_self_eq b b T
  rw [← h1, h2]
  unfold PaperI.opTrace
  refine tsum_congr fun i => ?_
  congr 1
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left T]
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T.adjoint (b i))

private lemma re_inner_self_nonneg_of_proj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hPadj : P.adjoint = P) (hPid : P.comp P = P) (u : H) :
    0 ≤ (⟪u, P u⟫_ℂ).re := by
  have h1 : ⟪u, P u⟫_ℂ = ⟪P u, P u⟫_ℂ := by
    have hcomp : P (P u) = P u := congrArg (fun T => T u) hPid
    have hadj := ContinuousLinearMap.adjoint_inner_right P u (P u)
    rw [hPadj] at hadj
    calc ⟪u, P u⟫_ℂ = ⟪u, P (P u)⟫_ℂ := by rw [hcomp]
      _ = ⟪P u, P u⟫_ℂ := hadj
  rw [h1]
  have hsq := inner_self_eq_norm_sq (𝕜 := ℂ) (P u)
  rw [RCLike.re_to_complex] at hsq
  rw [hsq]
  exact sq_nonneg _

private lemma tsum_norm_sq_three_comp_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A B C : H →L[ℂ] H)
    (hA : A.adjoint = A) (hB : B.adjoint = B) (hC : C.adjoint = C)
    (hC_norm : ∀ x : H, ‖C x‖ ≤ ‖x‖) :
    ∑' i : ι, ENNReal.ofReal (‖A (B (C (b i)))‖ ^ 2) ≤
      ∑' i : ι, ENNReal.ofReal (‖B (A (b i))‖ ^ 2) := by
  have hT : (A.comp (B.comp C)).adjoint = C.comp (B.comp A) := by
    simp only [ContinuousLinearMap.adjoint_comp, hA, hB, hC, ContinuousLinearMap.comp_assoc]
  have h1 := tsum_norm_sq_eq_tsum_norm_adjoint_sq b (A.comp (B.comp C))
  rw [hT] at h1
  simpa only [ContinuousLinearMap.comp_apply] using h1.le.trans
    (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hC_norm (B (A (b i)))) 2))

private lemma tsum_norm_sq_regionProj_band_smooth_le {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ FieldL2C) :
    ∑' i : ι, ENNReal.ofReal (‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd (b i)))‖ ^ 2) ≤
      ENNReal.ofReal ((π / 3) * (volume ℰ).toReal) := by
  have h1 := tsum_norm_sq_three_comp_le b (regionProj ℰ hℰ) transverseProjBand (smoothBandOp hS_m hS_bd)
    (regionProj_adjoint ℰ hℰ) transverseProjBand_adjoint (smoothBandOp_adjoint hS_m hS_bd)
    (smoothBandOp_norm_le hS_m hS_bd)
  have hw_m : AEStronglyMeasurable (ℰ.indicator (fun _ : Vec3 => (1 : ℝ))) volume :=
    aestronglyMeasurable_const.indicator hℰ
  have hw_bd : ∀ x : Vec3, |ℰ.indicator (fun _ : Vec3 => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ ℰ <;> simp [hx]
  have hw_L2 : MemLp (ℰ.indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hw_m).2 ?_
    have heq : (fun x : Vec3 => ‖ℰ.indicator (fun _ : Vec3 => (1 : ℝ)) x‖ ^ 2) =
        ℰ.indicator (fun _ : Vec3 => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ ℰ <;> simp [hx]
    rw [heq, integrable_indicator_iff hℰ]
    exact integrableOn_const hℰ_fin.ne
  have htr := PaperI.tsum_norm_bandProjR3_mul_weight_orthonormal_le hw_m hw_bd hw_L2 b.orthonormal
  have hmw_eq : PaperI.realWeightMulOp (E := Vec3C) hw_m hw_bd = regionProj ℰ hℰ := by
    ext1 f
    apply Lp.ext
    filter_upwards [PaperI.realWeightMulOp_coeFn_ae (E := Vec3C) hw_m hw_bd f,
      regionProj_coeFn_ae ℰ hℰ f] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hx : x ∈ ℰ <;> simp [hx]
  have hint_eq : ∫ x : Vec3, (ℰ.indicator (fun _ : Vec3 => (1 : ℝ)) x) ^ 2 = (volume ℰ).toReal := by
    have heq : (fun x : Vec3 => (ℰ.indicator (fun _ : Vec3 => (1 : ℝ)) x) ^ 2) =
        ℰ.indicator (fun _ : Vec3 => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ ℰ <;> simp [hx]
    rw [heq, integral_indicator hℰ, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [hmw_eq, ← transverseProjBand_eq_bandProjR3, hint_eq] at htr
  exact h1.trans htr

/-- **Compactness of `X = S P_σ S`**: whenever `S` is supported in `[0, π]` and `volume ℰ < ∞`,
the external operator `externalOp hS_m hS_bd ℰ hℰ` is compact on `FieldL2C`. -/
theorem isCompactOperator_externalOp {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤) :
    IsCompactOperator (externalOp hS_m hS_bd ℰ hℰ) := by
  let B : FieldL2C →L[ℂ] FieldL2C := (lerayProj ℰ hℰ).comp (smoothBandOp hS_m hS_bd)
  obtain ⟨b⟩ := exists_countableFieldL2Basis
  have hB_le : ∀ f : FieldL2C,
      ‖B f‖ ^ 2 ≤ ‖regionProj ℰ hℰ (transverseProjBand (smoothBandOp hS_m hS_bd f))‖ ^ 2 := fun f => by
    let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
    have h1 : ‖B f‖ ^ 2 = (⟪f, externalOp hS_m hS_bd ℰ hℰ f⟫_ℂ).re := by
      have hin : ((‖B f‖ ^ 2 : ℝ) : ℂ) = ⟪f, externalOp hS_m hS_bd ℰ hℰ f⟫_ℂ := by
        dsimp only [B, externalOp, lerayProj, ContinuousLinearMap.comp_apply]
        rw [← projCLM_inner_self (leraySubspace ℰ) (smoothBandOp hS_m hS_bd f),
          smoothBandOp_symmetric]
      exact (congrArg Complex.re hin).trans rfl
    rw [h1]
    exact (externalOp_sandwich hS_m hS_bd hS_supp ℰ hℰ f).2.1
  have hB_enn : ∑' i, ENNReal.ofReal (‖B (b i)‖ ^ 2) ≤
      ENNReal.ofReal ((π / 3) * (volume ℰ).toReal) :=
    (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hB_le (b i))).trans
      (tsum_norm_sq_regionProj_band_smooth_le hS_m hS_bd hℰ hℰ_fin b)
  have hB_hs : Summable (fun i => ‖B (b i)‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := (π / 3) * (volume ℰ).toReal) fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s, ‖B (b i)‖ ^ 2) ≤
        ENNReal.ofReal ((π / 3) * (volume ℰ).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact (ENNReal.sum_le_tsum s).trans hB_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hB_comp : IsCompactOperator B := isCompactOperator_of_hilbertSchmidt b B hB_hs
  exact hB_comp.clm_comp (smoothBandOp hS_m hS_bd)

/-! #### 2.3. Position-Space Complex Conjugation `conjFieldL2` -/

/-- Entrywise complex conjugation on `Vec3C = ℂ³`. -/
def conjVec3C (v : Vec3C) : Vec3C :=
  WithLp.toLp 2 (fun i : Fin 3 => star (v i))

@[simp]
lemma conjVec3C_apply (v : Vec3C) (i : Fin 3) : conjVec3C v i = star (v i) := rfl

lemma conjVec3C_conjVec3C (v : Vec3C) : conjVec3C (conjVec3C v) = v := by
  ext i; simp

lemma conjVec3C_add (u v : Vec3C) : conjVec3C (u + v) = conjVec3C u + conjVec3C v := by
  ext i; simp

lemma conjVec3C_smul (c : ℂ) (v : Vec3C) : conjVec3C (c • v) = star c • conjVec3C v := by
  ext i; simp

lemma norm_conjVec3C (v : Vec3C) : ‖conjVec3C v‖ = ‖v‖ := by
  have hsq : ‖conjVec3C v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [norm_sq_vecC]
  nlinarith [norm_nonneg (conjVec3C v), norm_nonneg v]

lemma inner_conjVec3C (u v : Vec3C) : ⟪conjVec3C u, conjVec3C v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  simp [PiLp.inner_apply]

lemma continuous_conjVec3C : Continuous conjVec3C :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i))

lemma conjVec3C_transverseProjC (k : Vec3) (v : Vec3C) :
    Foundations.Fock.transverseProjC (-k) (conjVec3C v) =
      conjVec3C (Foundations.Fock.transverseProjC k v) := by
  by_cases hk : k = 0
  · subst hk; ext i; simp [Foundations.Fock.transverseProjC, conjVec3C]
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
    ext i
    simp only [Foundations.Fock.transverseProjC, hk, hnk, ↓reduceIte, PiLp.sub_apply,
      PiLp.smul_apply, conjVec3C_apply, smul_eq_mul]
    have hnorm : ‖-k‖ = ‖k‖ := norm_neg k
    have hvec : vecToComplex 3 (-k) = -vecToComplex 3 k := by ext j; simp
    have hinner' : ⟪vecToComplex 3 (-k), conjVec3C v⟫_ℂ = -star ⟪vecToComplex 3 k, v⟫_ℂ := by
      rw [hvec, inner_neg_left]
      congr 1
      simp only [PiLp.inner_apply, conjVec3C_apply, vecToComplex_apply, RCLike.inner_apply,
        Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
    rw [hnorm, hinner', hvec]
    simp only [PiLp.neg_apply, vecToComplex_apply, Complex.star_def, map_sub, map_mul,
      map_div₀, Complex.conj_ofReal]
    ring

private lemma conjFieldL2_memLp (f : FieldL2C) :
    MemLp (fun x : Vec3 => conjVec3C (f x)) 2 volume :=
  (Lp.memLp f).norm.mono' (continuous_conjVec3C.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => le_of_eq (norm_conjVec3C (f x)))

/-- Position-space complex conjugation `f ↦ conj ∘ f` as an anti-unitary involution on `FieldL2C`. -/
def conjFieldL2 : FieldL2C ≃ₗᵢ⋆[ℂ] FieldL2C where
  toLinearEquiv :=
    { toFun := fun f => (conjFieldL2_memLp f).toLp (fun x => conjVec3C (f x))
      invFun := fun f => (conjFieldL2_memLp f).toLp (fun x => conjVec3C (f x))
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(conjFieldL2_memLp (f + g)).coeFn_toLp,
          (conjFieldL2_memLp f).coeFn_toLp, (conjFieldL2_memLp g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((conjFieldL2_memLp f).toLp _) ((conjFieldL2_memLp g).toLp _)]
          with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, conjVec3C_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(conjFieldL2_memLp (c • f)).coeFn_toLp,
          (conjFieldL2_memLp f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul (starRingEnd ℂ c) ((conjFieldL2_memLp f).toLp _)] with x h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply, conjVec3C_smul, h4, Pi.smul_apply, h2]
        rfl
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [(conjFieldL2_memLp ((conjFieldL2_memLp f).toLp _)).coeFn_toLp,
          (conjFieldL2_memLp f).coeFn_toLp] with x h1 h2
        rw [h1, h2, conjVec3C_conjVec3C]
      right_inv := fun f => by
        apply Lp.ext
        filter_upwards [(conjFieldL2_memLp ((conjFieldL2_memLp f).toLp _)).coeFn_toLp,
          (conjFieldL2_memLp f).coeFn_toLp] with x h1 h2
        rw [h1, h2, conjVec3C_conjVec3C] }
  norm_map' := fun f => by
    change ‖(conjFieldL2_memLp f).toLp (fun x => conjVec3C (f x))‖ = ‖f‖
    suffices hsq : ‖(conjFieldL2_memLp f).toLp (fun x => conjVec3C (f x))‖ ^ 2 = ‖f‖ ^ 2 by
      nlinarith [norm_nonneg ((conjFieldL2_memLp f).toLp (fun x => conjVec3C (f x))), norm_nonneg f]
    rw [PaperI.lp_norm_sq_eq_integral', PaperI.lp_norm_sq_eq_integral']
    refine integral_congr_ae ?_
    filter_upwards [(conjFieldL2_memLp f).coeFn_toLp] with x hx
    rw [hx, norm_conjVec3C]

lemma conjFieldL2_coeFn_ae (f : FieldL2C) :
    (conjFieldL2 f : Vec3 → Vec3C) =ᵐ[volume] fun x => conjVec3C (f x) :=
  (conjFieldL2_memLp f).coeFn_toLp

@[simp]
lemma conjFieldL2_conjFieldL2 (f : FieldL2C) : conjFieldL2 (conjFieldL2 f) = f :=
  conjFieldL2.symm_apply_apply f

lemma inner_conjFieldL2 (f g : FieldL2C) :
    ⟪conjFieldL2 f, conjFieldL2 g⟫_ℂ = star ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hcomm := Complex.conjCLE.integral_comp_comm (μ := volume)
    (fun x : Vec3 => ⟪(f : Vec3 → Vec3C) x, (g : Vec3 → Vec3C) x⟫_ℂ)
  change ∫ x : Vec3, ⟪(conjFieldL2 f : Vec3 → Vec3C) x, (conjFieldL2 g : Vec3 → Vec3C) x⟫_ℂ =
    Complex.conjCLE (∫ x : Vec3, ⟪(f : Vec3 → Vec3C) x, (g : Vec3 → Vec3C) x⟫_ℂ)
  rw [← hcomm]
  refine integral_congr_ae ?_
  filter_upwards [conjFieldL2_coeFn_ae f, conjFieldL2_coeFn_ae g] with x hf hg
  rw [hf, hg, inner_conjVec3C]; rfl

private lemma flipConjFieldL2_memLp (g : FieldL2C) :
    MemLp (fun k : Vec3 => conjVec3C (g (-k))) 2 volume := by
  have h1 : MemLp (fun k : Vec3 => g (-k)) 2 volume :=
    (Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact h1.norm.mono' (continuous_conjVec3C.comp_aestronglyMeasurable h1.aestronglyMeasurable)
    (ae_of_all _ fun k => le_of_eq (norm_conjVec3C (g (-k))))

/-- Momentum-space reflection-conjugation `(flipConjFieldL2 g)(k) = conj(g(-k))`. -/
private def flipConjFieldL2 : FieldL2C ≃ₗᵢ⋆[ℂ] FieldL2C where
  toLinearEquiv :=
    { toFun := fun g => (flipConjFieldL2_memLp g).toLp (fun k => conjVec3C (g (-k)))
      invFun := fun g => (flipConjFieldL2_memLp g).toLp (fun k => conjVec3C (g (-k)))
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        have hadd_neg : (fun k : Vec3 => (g₁ + g₂ : FieldL2C) (-k)) =ᵐ[volume]
            fun k => g₁ (-k) + g₂ (-k) :=
          (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
            (Lp.coeFn_add g₁ g₂)
        filter_upwards [(flipConjFieldL2_memLp (g₁ + g₂)).coeFn_toLp,
          (flipConjFieldL2_memLp g₁).coeFn_toLp, (flipConjFieldL2_memLp g₂).coeFn_toLp,
          hadd_neg,
          Lp.coeFn_add ((flipConjFieldL2_memLp g₁).toLp _) ((flipConjFieldL2_memLp g₂).toLp _)]
          with k h1 h2 h3 h4 h5
        rw [h1, h4, conjVec3C_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c g => by
        apply Lp.ext
        have hsm_neg : (fun k : Vec3 => (c • g : FieldL2C) (-k)) =ᵐ[volume]
            fun k => c • g (-k) :=
          (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
            (Lp.coeFn_smul c g)
        filter_upwards [(flipConjFieldL2_memLp (c • g)).coeFn_toLp,
          (flipConjFieldL2_memLp g).coeFn_toLp, hsm_neg,
          Lp.coeFn_smul (starRingEnd ℂ c) ((flipConjFieldL2_memLp g).toLp _)] with k h1 h2 h3 h4
        rw [h1, h3, conjVec3C_smul, h4, Pi.smul_apply, h2]
        rfl
      left_inv := fun g => by
        apply Lp.ext
        have hneg : (fun k : Vec3 => ((flipConjFieldL2_memLp g).toLp (fun y => conjVec3C (g (-y))) : Vec3 → Vec3C) (-k))
            =ᵐ[volume] fun k => conjVec3C (g (-(-k))) :=
          (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
            (flipConjFieldL2_memLp g).coeFn_toLp
        filter_upwards [(flipConjFieldL2_memLp _).coeFn_toLp, hneg] with k h1 h2
        rw [h1, h2, neg_neg, conjVec3C_conjVec3C]
      right_inv := fun g => by
        apply Lp.ext
        have hneg : (fun k : Vec3 => ((flipConjFieldL2_memLp g).toLp (fun y => conjVec3C (g (-y))) : Vec3 → Vec3C) (-k))
            =ᵐ[volume] fun k => conjVec3C (g (-(-k))) :=
          (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
            (flipConjFieldL2_memLp g).coeFn_toLp
        filter_upwards [(flipConjFieldL2_memLp _).coeFn_toLp, hneg] with k h1 h2
        rw [h1, h2, neg_neg, conjVec3C_conjVec3C] }
  norm_map' := fun g => by
    change ‖(flipConjFieldL2_memLp g).toLp (fun k => conjVec3C (g (-k)))‖ = ‖g‖
    suffices hsq : ‖(flipConjFieldL2_memLp g).toLp (fun k => conjVec3C (g (-k)))‖ ^ 2 = ‖g‖ ^ 2 by
      nlinarith [norm_nonneg ((flipConjFieldL2_memLp g).toLp (fun k => conjVec3C (g (-k)))), norm_nonneg g]
    rw [PaperI.lp_norm_sq_eq_integral', PaperI.lp_norm_sq_eq_integral']
    have h1 : ∫ k : Vec3, ‖((flipConjFieldL2_memLp g).toLp (fun k => conjVec3C (g (-k))) : Vec3 → Vec3C) k‖ ^ 2 =
        ∫ k : Vec3, ‖g (-k)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(flipConjFieldL2_memLp g).coeFn_toLp] with k hk
      rw [hk, norm_conjVec3C]
    rw [h1]
    exact integral_neg_eq_self (fun k : Vec3 => ‖g k‖ ^ 2) volume

private lemma flipConjFieldL2_coeFn_ae (g : FieldL2C) :
    (flipConjFieldL2 g : Vec3 → Vec3C) =ᵐ[volume] fun k => conjVec3C (g (-k)) :=
  (flipConjFieldL2_memLp g).coeFn_toLp

/-- Fourier intertwining of position-space complex conjugation:
`𝓕(conj f)(k) = conj((𝓕 f)(-k))` for all `f ∈ FieldL2C`. -/
lemma vecPhysFourierₗᵢ_conjFieldL2 (f : FieldL2C) :
    vecPhysFourierₗᵢ (conjFieldL2 f) = flipConjFieldL2 (vecPhysFourierₗᵢ f) := by
  -- First prove on `L¹ ∩ L²` fields, then approximate arbitrary `f` by `1_{B(0, n+1)} f`.
  have hL1 : ∀ h : FieldL2C, Integrable (fun x : Vec3 => h x) volume →
      vecPhysFourierₗᵢ (conjFieldL2 h) = flipConjFieldL2 (vecPhysFourierₗᵢ h) := fun h hh1 => by
    have hch1 : Integrable (fun x : Vec3 => (conjFieldL2 h) x) volume := by
      refine hh1.norm.mono' (Lp.aestronglyMeasurable _) ?_
      filter_upwards [conjFieldL2_coeFn_ae h] with x hx
      rw [hx, norm_conjVec3C]
    apply Lp.ext
    have hall : ∀ᵐ k : Vec3, ∀ i : Fin 3,
        (vecPhysFourierₗᵢ (conjFieldL2 h) : Vec3 → Vec3C) k i =
        (flipConjFieldL2 (vecPhysFourierₗᵢ h) : Vec3 → Vec3C) k i := by
      refine ae_all_iff.2 fun i => ?_
      have hneg : (fun k : Vec3 => (vecPhysFourierₗᵢ h : Vec3 → Vec3C) (-k) i) =ᵐ[volume]
          fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (fun x => h x i) (-k)) :=
        (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
          (vecPhysFourierₗᵢ_eq_physFourierInt_ae hh1 i)
      filter_upwards [vecPhysFourierₗᵢ_eq_physFourierInt_ae hch1 i,
        flipConjFieldL2_coeFn_ae (vecPhysFourierₗᵢ h), hneg] with k hk1 hk2 hk3
      rw [hk1, hk2, conjVec3C_apply, hk3, Complex.star_def, map_mul, Complex.conj_ofReal]
      congr 1
      unfold physFourierInt
      have hcomm := Complex.conjCLE.integral_comp_comm (μ := volume)
        (fun x : Vec3 => Complex.exp (-Complex.I * (⟪-k, x⟫_ℝ : ℂ)) * h x i)
      change ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (conjFieldL2 h) x i =
        Complex.conjCLE (∫ x : Vec3, Complex.exp (-Complex.I * (⟪-k, x⟫_ℝ : ℂ)) * h x i)
      rw [← hcomm]
      refine integral_congr_ae ?_
      filter_upwards [conjFieldL2_coeFn_ae h] with x hx
      rw [hx, conjVec3C_apply]
      change Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * starRingEnd ℂ (h x i) =
        starRingEnd ℂ (Complex.exp (-Complex.I * (⟪-k, x⟫_ℝ : ℂ)) * h x i)
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        inner_neg_left, Complex.ofReal_neg]
      simp
    filter_upwards [hall] with k hk
    ext i; exact hk i
  let fn (n : ℕ) : FieldL2C := regionProj (Metric.ball (0 : Vec3) (n + 1 : ℝ)) measurableSet_ball f
  have hfn_L1 : ∀ n : ℕ, Integrable (fun x : Vec3 => fn n x) volume := fun n => by
    have h1 : MemLp ((Metric.ball (0 : Vec3) (n + 1 : ℝ)).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_const.indicator measurableSet_ball)).2 ?_
      have heq : (fun x : Vec3 => ‖(Metric.ball (0 : Vec3) (n + 1 : ℝ)).indicator (fun _ : Vec3 => (1 : ℝ)) x‖ ^ 2) =
          (Metric.ball (0 : Vec3) (n + 1 : ℝ)).indicator (fun _ : Vec3 => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ Metric.ball (0 : Vec3) (n + 1 : ℝ) <;> simp [hx]
      rw [heq, integrable_indicator_iff measurableSet_ball]
      exact integrableOn_const measure_ball_lt_top.ne
    refine (h1.integrable_mul (Lp.memLp f).norm).mono' (Lp.aestronglyMeasurable _) ?_
    filter_upwards [regionProj_coeFn_ae (Metric.ball (0 : Vec3) (n + 1 : ℝ)) measurableSet_ball f] with x hx
    rw [hx]
    by_cases hxm : x ∈ Metric.ball (0 : Vec3) (n + 1 : ℝ)
    · simp [Set.indicator_of_mem hxm]
    · simp [Set.indicator_of_notMem hxm]
  have hfn_tend : Tendsto fn atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n : ℕ => ‖fn n - f‖ ^ 2) atTop (𝓝 0) := by
      have hval : ∀ n : ℕ, ‖fn n - f‖ ^ 2 =
          ∫ x : Vec3, (Metric.ball (0 : Vec3) (n + 1 : ℝ))ᶜ.indicator (fun y => ‖f y‖ ^ 2) x := fun n => by
        rw [PaperI.lp_norm_sq_eq_integral']
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (fn n) f,
          regionProj_coeFn_ae (Metric.ball (0 : Vec3) (n + 1 : ℝ)) measurableSet_ball f] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
        by_cases hxm : x ∈ Metric.ball (0 : Vec3) (n + 1 : ℝ)
        · rw [Set.indicator_of_mem hxm, Set.indicator_of_notMem (not_not.2 hxm), sub_self, norm_zero, zero_pow two_ne_zero]
        · rw [Set.indicator_of_notMem hxm, Set.indicator_of_mem hxm, zero_sub, norm_neg]
      simp_rw [hval]
      have h0 : (0 : ℝ) = ∫ _x : Vec3, (0 : ℝ) := (integral_zero Vec3 ℝ).symm
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x : Vec3 => ‖f x‖ ^ 2)
        (fun n => (Lp.memLp f).norm.integrable_sq.aestronglyMeasurable.indicator measurableSet_ball.compl)
        (Lp.memLp f).norm.integrable_sq
        (fun n => ae_of_all _ fun x => by
          by_cases hx : x ∈ Metric.ball (0 : Vec3) (n + 1 : ℝ)
          · rw [Set.indicator_of_notMem (not_not.2 hx), norm_zero]; positivity
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)])
        (ae_of_all _ fun x => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hx_in : x ∈ Metric.ball (0 : Vec3) (n + 1 : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith
      exact Set.indicator_of_notMem (not_not.2 hx_in) _
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hL : Tendsto (fun n => vecPhysFourierₗᵢ (conjFieldL2 (fn n))) atTop
      (𝓝 (vecPhysFourierₗᵢ (conjFieldL2 f))) :=
    (vecPhysFourierₗᵢ.continuous.comp conjFieldL2.continuous).tendsto f |>.comp hfn_tend
  have hR : Tendsto (fun n => flipConjFieldL2 (vecPhysFourierₗᵢ (fn n))) atTop
      (𝓝 (flipConjFieldL2 (vecPhysFourierₗᵢ f))) :=
    (flipConjFieldL2.continuous.comp vecPhysFourierₗᵢ.continuous).tendsto f |>.comp hfn_tend
  have heq_n : (fun n => vecPhysFourierₗᵢ (conjFieldL2 (fn n))) =
      fun n => flipConjFieldL2 (vecPhysFourierₗᵢ (fn n)) :=
    funext fun n => hL1 (fn n) (hfn_L1 n)
  rw [heq_n] at hL
  exact tendsto_nhds_unique hL hR

lemma conjFieldL2_regionProj (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    conjFieldL2 (regionProj ℰ hℰ f) = regionProj ℰ hℰ (conjFieldL2 f) := by
  apply Lp.ext
  filter_upwards [conjFieldL2_coeFn_ae (regionProj ℰ hℰ f),
    regionProj_coeFn_ae ℰ hℰ f, regionProj_coeFn_ae ℰ hℰ (conjFieldL2 f),
    conjFieldL2_coeFn_ae f] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hx : x ∈ ℰ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ext i; simp [conjVec3C]

lemma conjFieldL2_transverseProjInf (f : FieldL2C) :
    conjFieldL2 (transverseProjInf f) = transverseProjInf (conjFieldL2 f) := by
  apply vecPhysFourierₗᵢ.injective
  rw [vecPhysFourierₗᵢ_conjFieldL2]
  simp only [transverseProjInf, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rw [vecPhysFourierₗᵢ_conjFieldL2]
  apply Lp.ext
  have hneg : (fun k : Vec3 => (momTransverseProjInf (vecPhysFourierₗᵢ f) : Vec3 → Vec3C) (-k)) =ᵐ[volume]
      fun k => Foundations.Fock.transverseProjC (-k) ((vecPhysFourierₗᵢ f) (-k)) :=
    (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
      (momTransverseProjInf_coeFn_ae (vecPhysFourierₗᵢ f))
  filter_upwards [flipConjFieldL2_coeFn_ae (momTransverseProjInf (vecPhysFourierₗᵢ f)),
    hneg, momTransverseProjInf_coeFn_ae (flipConjFieldL2 (vecPhysFourierₗᵢ f)),
    flipConjFieldL2_coeFn_ae (vecPhysFourierₗᵢ f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  have hsym := conjVec3C_transverseProjC (-k) ((vecPhysFourierₗᵢ f) (-k))
  rw [neg_neg] at hsym
  exact hsym.symm

lemma conjFieldL2_smoothBandOp {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (f : FieldL2C) :
    conjFieldL2 (smoothBandOp hS_m hS_bd f) = smoothBandOp hS_m hS_bd (conjFieldL2 f) := by
  apply vecPhysFourierₗᵢ.injective
  rw [vecPhysFourierₗᵢ_conjFieldL2]
  simp only [smoothBandOp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rw [vecPhysFourierₗᵢ_conjFieldL2]
  apply Lp.ext
  have hneg : (fun k : Vec3 => (momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f) : Vec3 → Vec3C) (-k)) =ᵐ[volume]
      fun k => ((S ‖-k‖ : ℝ) : ℂ) • (vecPhysFourierₗᵢ f) (-k) :=
    (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae
      (momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ f))
  filter_upwards [flipConjFieldL2_coeFn_ae (momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f)),
    hneg, momRadialMul_coeFn_ae hS_m hS_bd (flipConjFieldL2 (vecPhysFourierₗᵢ f)),
    flipConjFieldL2_coeFn_ae (vecPhysFourierₗᵢ f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, norm_neg, conjVec3C_smul, Complex.star_def, Complex.conj_ofReal]

lemma conjFieldL2_lerayProj (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    conjFieldL2 (lerayProj ℰ hℰ f) = lerayProj ℰ hℰ (conjFieldL2 f) := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  have hinv : ∀ u : FieldL2C, u ∈ leraySubspace ℰ → conjFieldL2 u ∈ leraySubspace ℰ := fun u hu => by
    refine ⟨?_, ?_⟩
    · change conjFieldL2 u ∈ transverseSubspaceInf
      rw [mem_transverseSubspaceInf_iff, ← conjFieldL2_transverseProjInf,
        mem_transverseSubspaceInf_iff.1 hu.1]
    · change conjFieldL2 u ∈ regionSubspace ℰ
      rw [mem_regionSubspace_iff ℰ hℰ, ← conjFieldL2_regionProj ℰ hℰ,
        (mem_regionSubspace_iff ℰ hℰ).1 hu.2]
  have hmem : conjFieldL2 (lerayProj ℰ hℰ f) ∈ leraySubspace ℰ :=
    hinv _ (projCLM_mem (leraySubspace ℰ) f)
  have horth : conjFieldL2 f - conjFieldL2 (lerayProj ℰ hℰ f) ∈ (leraySubspace ℰ)ᗮ := by
    intro u hu
    rw [← map_sub]
    have h1 := inner_conjFieldL2 (conjFieldL2 u) (f - lerayProj ℰ hℰ f)
    rw [conjFieldL2_conjFieldL2] at h1
    rw [h1]
    change star ⟪conjFieldL2 u, f - projCLM (leraySubspace ℰ) f⟫_ℂ = 0
    rw [(projCLM_sub_mem_orthogonal (leraySubspace ℰ) f) (conjFieldL2 u) (hinv u hu), star_zero]
  exact (projCLM_eq_of_mem_of_sub_mem_orthogonal hmem horth).symm

/-- Position-space complex conjugation commutes with `X = S P_σ S`. -/
theorem conjFieldL2_externalOp {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    conjFieldL2 (externalOp hS_m hS_bd ℰ hℰ f) = externalOp hS_m hS_bd ℰ hℰ (conjFieldL2 f) := by
  simp only [externalOp, ContinuousLinearMap.comp_apply]
  rw [conjFieldL2_smoothBandOp, conjFieldL2_lerayProj, conjFieldL2_smoothBandOp]

/-! #### 2.4. Finite Real Orthonormal Eigenbasis of `W_ext = 1_{[t₀, 1]}(X)` -/

/-- **Paper II, Setting 8.1 (`set:box`)**: external spectral subspace `W_ext := 1_{[t₀, 1]}(X)`
defined as the supremum of eigenspaces of `X = S P_σ S` with real eigenvalue `μ ≥ t₀`. -/
def externalSubspace {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (t₀ : ℝ) : Submodule ℂ FieldL2C :=
  ⨆ (μ : ℝ) (_ : t₀ ≤ μ), Module.End.eigenspace
    ((externalOp hS_m hS_bd ℰ hℰ : FieldL2C →L[ℂ] FieldL2C) : Module.End ℂ FieldL2C) (μ : ℂ)

/-- Any finite-dimensional complex subspace `E ⊆ FieldL2C` invariant under `conjFieldL2`
admits a finite `conjFieldL2`-invariant orthonormal basis spanning `E`. -/
private lemma exists_real_orthonormal_basis_of_conj_invariant
    (E : Submodule ℂ FieldL2C) [FiniteDimensional ℂ E]
    (hconj : ∀ u ∈ E, conjFieldL2 u ∈ E) :
    ∃ (d : ℕ) (w : Fin d → FieldL2C),
      Orthonormal ℂ w ∧
      (∀ i, w i ∈ E) ∧
      (∀ i, conjFieldL2 (w i) = w i) ∧
      Submodule.span ℂ (Set.range w) = E := by
  let P (k : ℕ) : Prop := ∃ w : Fin k → FieldL2C,
    Orthonormal ℂ w ∧ (∀ i, w i ∈ E) ∧ (∀ i, conjFieldL2 (w i) = w i)
  have hP0 : P 0 := ⟨Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩
  have hP_bd : ∀ k, P k → k ≤ Module.finrank ℂ E := fun k ⟨w, hw, hwE, _⟩ => by
    let wE : Fin k → E := fun i => ⟨w i, hwE i⟩
    have hli : LinearIndependent ℂ wE := by
      have hli0 : LinearIndependent ℂ w := hw.linearIndependent
      refine LinearIndependent.of_comp E.subtype ?_
      exact hli0
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  -- Pick the maximal `d` satisfying `P d`.
  let S_nat : Set ℕ := {k | P k}
  have hS_ne : S_nat.Nonempty := ⟨0, hP0⟩
  have hS_bdd : BddAbove S_nat := ⟨Module.finrank ℂ E, hP_bd⟩
  let d : ℕ := sSup S_nat
  have hd_mem : P d := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨w, hw_orth, hw_E, hw_real⟩ := hd_mem
  refine ⟨d, w, hw_orth, hw_E, hw_real, ?_⟩
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hw_E)) ?_
  intro z hz
  let u : FieldL2C := ∑ i : Fin d, ⟪w i, z⟫_ℂ • w i
  have hu_mem : u ∈ Submodule.span ℂ (Set.range w) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr_E : z - u ∈ E := E.sub_mem hz (Submodule.span_le.2 (Set.range_subset_iff.2 hw_E) hu_mem)
  have hr_orth : ∀ i : Fin d, ⟪w i, z - u⟫_ℂ = 0 := fun i => by
    rw [inner_sub_right]
    have hsum : ⟪w i, u⟫_ℂ = ⟪w i, z⟫_ℂ := by
      dsimp only [u]
      rw [inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.1 hw_orth i]
      simp
    rw [hsum, sub_self]
  -- If `r := z - u ≠ 0`, its real or imaginary part yields a `(d+1)`-th real orthonormal vector.
  have hr0 : z - u = 0 := by
    by_contra hr_ne
    let r : FieldL2C := z - u
    let rx : FieldL2C := ((1 / 2 : ℝ) : ℂ) • (r + conjFieldL2 r)
    let ry : FieldL2C := (-(Complex.I / 2)) • (r - conjFieldL2 r)
    have hrx_E : rx ∈ E := E.smul_mem _ (E.add_mem hr_E (hconj r hr_E))
    have hry_E : ry ∈ E := E.smul_mem _ (E.sub_mem hr_E (hconj r hr_E))
    have hrx_real : conjFieldL2 rx = rx := by
      dsimp only [rx]
      rw [map_smulₛₗ, map_add, conjFieldL2_conjFieldL2, Complex.conj_ofReal, add_comm]
    have hry_real : conjFieldL2 ry = ry := by
      dsimp only [ry]
      rw [map_smulₛₗ, map_sub, conjFieldL2_conjFieldL2]
      have hsc : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
        rw [map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
      rw [hsc, ← neg_sub r (conjFieldL2 r), smul_neg, ← neg_smul]
    have hr_conj_orth : ∀ i : Fin d, ⟪w i, conjFieldL2 r⟫_ℂ = 0 := fun i => by
      have h1 := inner_conjFieldL2 (w i) r
      rw [hw_real i, hr_orth i, star_zero] at h1
      exact h1
    have hrx_orth : ∀ i : Fin d, ⟪w i, rx⟫_ℂ = 0 := fun i => by
      dsimp only [rx]; rw [inner_smul_right, inner_add_right, hr_orth i, hr_conj_orth i, add_zero, mul_zero]
    have hry_orth : ∀ i : Fin d, ⟪w i, ry⟫_ℂ = 0 := fun i => by
      dsimp only [ry]; rw [inner_smul_right, inner_sub_right, hr_orth i, hr_conj_orth i, sub_zero, mul_zero]
    have hdecomp : r = rx + Complex.I • ry := by
      dsimp only [rx, ry]
      rw [smul_smul, smul_add, smul_sub]
      have hI : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hI]
      have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
      rw [hhalf]
      module
    have hpick : ∃ v0 : FieldL2C, v0 ≠ 0 ∧ v0 ∈ E ∧ conjFieldL2 v0 = v0 ∧ ∀ i : Fin d, ⟪w i, v0⟫_ℂ = 0 := by
      by_cases hrx0 : rx = 0
      · refine ⟨ry, fun hry0 => hr_ne ?_, hry_E, hry_real, hry_orth⟩
        change r = 0
        rw [hdecomp, hrx0, hry0, smul_zero, add_zero]
      · exact ⟨rx, hrx0, hrx_E, hrx_real, hrx_orth⟩
    obtain ⟨v0, hv0_ne, hv0_E, hv0_real, hv0_orth⟩ := hpick
    let v1 : FieldL2C := ((‖v0‖⁻¹ : ℝ) : ℂ) • v0
    have hv1_norm : ‖v1‖ = 1 := by
      dsimp only [v1]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0_ne)]
    have hv1_E : v1 ∈ E := E.smul_mem _ hv0_E
    have hv1_real : conjFieldL2 v1 = v1 := by
      dsimp only [v1]; rw [map_smulₛₗ, Complex.conj_ofReal, hv0_real]
    have hv1_orth : ∀ i : Fin d, ⟪w i, v1⟫_ℂ = 0 := fun i => by
      dsimp only [v1]; rw [inner_smul_right, hv0_orth i, mul_zero]
    let w' : Fin (d + 1) → FieldL2C := Fin.snoc w v1
    have hPd1 : P (d + 1) := by
      refine ⟨w', ?_, ?_, ?_⟩
      · rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · refine Fin.lastCases ?_ (fun j0 => ?_) j
          · simp only [w', Fin.snoc_last, ↓reduceIte]
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv1_norm]; simp
          · simp only [w', Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j0).ne', ↓reduceIte]
            rw [← inner_conj_symm, hv1_orth j0, map_zero]
        · refine Fin.lastCases ?_ (fun j0 => ?_) j
          · simp only [w', Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last i0).ne, ↓reduceIte]
            exact hv1_orth i0
          · simp only [w', Fin.snoc_castSucc, Fin.castSucc_inj]
            exact orthonormal_iff_ite.1 hw_orth i0 j0
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · simpa [w'] using hv1_E
        · simpa [w'] using hw_E i0
      · intro i
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · simpa [w'] using hv1_real
        · simpa [w'] using hw_real i0
    have hle : d + 1 ≤ d := le_csSup hS_bdd hPd1
    omega
  have hzu : z = u := sub_eq_zero.1 hr0
  rwa [hzu]

/-- **Spectral finiteness and finite-dimensionality of `W_ext = 1_{[t₀, 1]}(X)`**:
the set of eigenvalues `μ ≥ t₀` of `X = S P_σ S` is finite, and `W_ext` is finite-dimensional
(hence closed and complete). -/
theorem externalSubspace_finiteDimensional {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let X := externalOp hS_m hS_bd ℰ hℰ
    Set.Finite {μ : ℝ | t₀ ≤ μ ∧ Module.End.HasEigenvalue (X : Module.End ℂ FieldL2C) (μ : ℂ)} ∧
    FiniteDimensional ℂ (externalSubspace hS_m hS_bd ℰ hℰ t₀) := by
  intro X
  have hX_symm : (X : FieldL2C →ₗ[ℂ] FieldL2C).IsSymmetric := externalOp_symmetric hS_m hS_bd ℰ hℰ
  have hX_comp : IsCompactOperator X := isCompactOperator_externalOp hS_m hS_bd hS_supp hℰ hℰ_fin
  let Λ : Set ℝ := {μ : ℝ | t₀ ≤ μ ∧ Module.End.HasEigenvalue (X : Module.End ℂ FieldL2C) (μ : ℂ)}
  have hΛ_fin : Λ.Finite := by
    by_contra hinf
    let N : ℕ := Nat.floor ((π / (3 * t₀)) * (volume ℰ).toReal) + 1
    obtain ⟨s, hs_sub, hs_card⟩ := (Set.Infinite.exists_subset_card_eq hinf N)
    -- Pick a unit eigenvector for each `μ ∈ s`.
    have hpick : ∀ μ : s, ∃ u : FieldL2C, ‖u‖ = 1 ∧ X u = ((μ : ℝ) : ℂ) • u := fun μ => by
      have hμ : (μ : ℝ) ∈ Λ := hs_sub μ.2
      obtain ⟨v, hv_mem, hv_ne⟩ := hμ.2.exists_hasEigenvector
      refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
      · rw [map_smul]
        have hXv : X v = ((μ : ℝ) : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv_mem
        rw [hXv, smul_comm]
    choose u hu_norm hu_eig using hpick
    let e := s.equivFin.symm
    let v : Fin N → FieldL2C := fun m => u (e (Fin.cast hs_card.symm m))
    have hv_orth : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro m n
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), v, hu_norm]
        norm_num
      · simp only [hmn, ↓reduceIte]
        have hne_μ : ((e (Fin.cast hs_card.symm m) : ℝ) : ℂ) ≠
            ((e (Fin.cast hs_card.symm n) : ℝ) : ℂ) := by
          intro heq
          apply hmn
          have hsub : (e (Fin.cast hs_card.symm m) : ℝ) = (e (Fin.cast hs_card.symm n) : ℝ) :=
            Complex.ofReal_injective heq
          have he2 : e (Fin.cast hs_card.symm m) = e (Fin.cast hs_card.symm n) := Subtype.ext hsub
          have he3 := e.injective he2
          exact Fin.cast_injective _ he3
        exact hX_symm.orthogonalFamily_eigenspaces hne_μ
          ⟨v m, Module.End.mem_eigenspace_iff.2 (hu_eig _)⟩
          ⟨v n, Module.End.mem_eigenspace_iff.2 (hu_eig _)⟩
    have hv_ge : ∀ m : Fin N, t₀ ≤ (⟪v m, X (v m)⟫_ℂ).re := fun m => by
      dsimp only [v]
      rw [hu_eig, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu_norm]
      simpa using (hs_sub (e (Fin.cast hs_card.symm m)).2).1
    have hbd := lemma_trace_dim_bound hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ hv_orth hv_ge
    have hlt : (π / (3 * t₀)) * (volume ℰ).toReal < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hsup_eq : externalSubspace hS_m hS_bd ℰ hℰ t₀ =
      ⨆ μ ∈ hΛ_fin.toFinset, Module.End.eigenspace (X : Module.End ℂ FieldL2C) (μ : ℂ) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ => ?_
      by_cases hev : Module.End.HasEigenvalue (X : Module.End ℂ FieldL2C) (μ : ℂ)
      · exact le_biSup (fun ν : ℝ => Module.End.eigenspace (X : Module.End ℂ FieldL2C) (ν : ℂ))
          (hΛ_fin.mem_toFinset.2 ⟨hμ, hev⟩)
      · have hbot : Module.End.eigenspace (X : Module.End ℂ FieldL2C) (μ : ℂ) = ⊥ :=
          Module.End.hasEigenvalue_iff.not_left.1 hev
        rw [hbot]; exact bot_le
    · refine iSup₂_le fun μ hμ => ?_
      exact le_biSup (fun ν : ℝ => Module.End.eigenspace (X : Module.End ℂ FieldL2C) (ν : ℂ))
        (hΛ_fin.mem_toFinset.1 hμ).1
  have hfd_finset : ∀ s : Finset ℝ, (∀ μ ∈ s, 0 < μ) →
      FiniteDimensional ℂ
        ((⨆ μ ∈ s, Module.End.eigenspace (X : Module.End ℂ FieldL2C) (μ : ℂ) : Submodule ℂ FieldL2C)) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      have hbot : (⨆ μ ∈ (∅ : Finset ℝ), Module.End.eigenspace (X : Module.End ℂ FieldL2C) (μ : ℂ)) = ⊥ :=
        le_antisymm (iSup₂_le fun _ h => absurd h (Finset.notMem_empty _)) bot_le
      rw [hbot]; infer_instance
    | insert a s ha ih =>
      intro hpos
      rw [Finset.iSup_insert]
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos a (Finset.mem_insert_self a s)).ne'
      have : FiniteDimensional ℂ (Module.End.eigenspace (X : Module.End ℂ FieldL2C) (a : ℂ)) :=
        ContinuousLinearMap.finite_dimensional_eigenspace hX_comp (a : ℂ) ha_ne
      have : FiniteDimensional ℂ
          ((⨆ μ ∈ s, Module.End.eigenspace (X : Module.End ℂ FieldL2C) (μ : ℂ) : Submodule ℂ FieldL2C)) :=
        ih fun μ hμ => hpos μ (Finset.mem_insert_of_mem hμ)
      exact Submodule.finiteDimensional_sup _ _
  refine ⟨hΛ_fin, ?_⟩
  rw [hsup_eq]
  exact hfd_finset hΛ_fin.toFinset fun μ hμ => lt_of_lt_of_le ht₀ (hΛ_fin.mem_toFinset.1 hμ).1

/-- **Complete spectral eigenbasis of `W_ext = 1_{[t₀, 1]}(X)`**:
for any measurable `S : ℝ → [0, 1]` supported in `[0, π]`, finite-volume measurable `ℰ`,
and threshold `t₀ > 0`, there exist `M : ℕ`, a real (`conjFieldL2`-invariant) orthonormal
eigenbasis `v : Fin M → FieldL2C`, and eigenvalues `μ : Fin M → ℝ` in `[t₀, 1]` such that:
1. `X (v m) = μ m • v m` and `conjFieldL2 (v m) = v m` for all `m`,
2. `M ≤ (π / (3 t₀)) vol(ℰ)`,
3. `W_ext = span_ℂ {v_m}`, and the orthogonal projection onto `W_ext` is
   `P_{W_ext} f = ∑ m, ⟪v m, f⟫_ℂ • v m`. -/
theorem externalOp_real_orthonormal_eigenbasis {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let X := externalOp hS_m hS_bd ℰ hℰ
    let W := externalSubspace hS_m hS_bd ℰ hℰ t₀
    haveI : CompleteSpace W :=
      letI := (externalSubspace_finiteDimensional hS_m hS_bd hS_supp hℰ hℰ_fin ht₀).2
      FiniteDimensional.complete ℂ W
    ∃ (M : ℕ) (v : Fin M → FieldL2C) (μ : Fin M → ℝ),
      Orthonormal ℂ v ∧
      (∀ m, conjFieldL2 (v m) = v m) ∧
      (∀ m, t₀ ≤ μ m ∧ μ m ≤ 1) ∧
      (∀ m, X (v m) = (μ m : ℂ) • v m) ∧
      (M : ℝ) ≤ (π / (3 * t₀)) * (volume ℰ).toReal ∧
      Submodule.span ℂ (Set.range v) = W ∧
      (∀ f : FieldL2C, projCLM W f = ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m) := by
  intro X W
  have : FiniteDimensional ℂ W :=
    (externalSubspace_finiteDimensional hS_m hS_bd hS_supp hℰ hℰ_fin ht₀).2
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hX_symm : (X : FieldL2C →ₗ[ℂ] FieldL2C).IsSymmetric := externalOp_symmetric hS_m hS_bd ℰ hℰ
  have hX_comp : IsCompactOperator X := isCompactOperator_externalOp hS_m hS_bd hS_supp hℰ hℰ_fin
  obtain ⟨hΛ_fin, _⟩ := externalSubspace_finiteDimensional hS_m hS_bd hS_supp hℰ hℰ_fin ht₀
  -- For each eigenvalue `ev ∈ hΛ_fin.toFinset`, extract a real orthonormal basis of `eigenspace X ev`.
  let s : Finset ℝ := hΛ_fin.toFinset
  have hbasis_eig : ∀ ev : s, ∃ (d : ℕ) (w : Fin d → FieldL2C),
      Orthonormal ℂ w ∧
      (∀ i, w i ∈ Module.End.eigenspace (X : Module.End ℂ FieldL2C) ((ev : ℝ) : ℂ)) ∧
      (∀ i, conjFieldL2 (w i) = w i) ∧
      Submodule.span ℂ (Set.range w) = Module.End.eigenspace (X : Module.End ℂ FieldL2C) ((ev : ℝ) : ℂ) := by
    intro ev
    have hev_pos : 0 < (ev : ℝ) := lt_of_lt_of_le ht₀ (hΛ_fin.mem_toFinset.1 ev.2).1
    have : FiniteDimensional ℂ (Module.End.eigenspace (X : Module.End ℂ FieldL2C) ((ev : ℝ) : ℂ)) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hX_comp ((ev : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.2 hev_pos.ne')
    refine exists_real_orthonormal_basis_of_conj_invariant _ fun u hu => ?_
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    change X (conjFieldL2 u) = ((ev : ℝ) : ℂ) • conjFieldL2 u
    have hXu : X u = ((ev : ℝ) : ℂ) • u := hu
    rw [← conjFieldL2_externalOp, hXu, map_smulₛₗ, Complex.conj_ofReal]
  choose d w hw_orth hw_mem hw_real hw_span using hbasis_eig
  -- Take the finite disjoint union `Σ ev : s, Fin (d ev)` and reindex by `Fin M`.
  let idx := Σ ev : s, Fin (d ev)
  let M : ℕ := Fintype.card idx
  let e : Fin M ≃ idx := (Fintype.equivFin idx).symm
  let v : Fin M → FieldL2C := fun m => w (e m).1 (e m).2
  let μ : Fin M → ℝ := fun m => ((e m).1 : ℝ)
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hev : (e m).1 = (e n).1
    · rcases hm : e m with ⟨ev₁, i₁⟩
      rcases hn : e n with ⟨ev₂, i₂⟩
      rw [hm, hn] at hev
      dsimp only at hev
      subst hev
      have hiff : m = n ↔ i₁ = i₂ := by
        constructor
        · intro h; subst h; rw [hm] at hn; exact eq_of_heq (Sigma.mk.inj hn).2
        · intro h; subst h; exact e.injective (hm.trans hn.symm)
      dsimp only [v]
      rw [hm, hn]
      simp only [hiff]
      exact orthonormal_iff_ite.1 (hw_orth ev₁) i₁ i₂
    · have hne_mn : m ≠ n := fun h => hev (by rw [h])
      simp only [hne_mn, ↓reduceIte]
      have hne_c : (((e m).1 : ℝ) : ℂ) ≠ (((e n).1 : ℝ) : ℂ) := by
        intro hc; exact hev (Subtype.ext (Complex.ofReal_injective hc))
      exact hX_symm.orthogonalFamily_eigenspaces hne_c
        ⟨v m, hw_mem (e m).1 (e m).2⟩ ⟨v n, hw_mem (e n).1 (e n).2⟩
  have hv_real : ∀ m, conjFieldL2 (v m) = v m := fun m => hw_real (e m).1 (e m).2
  have hv_eig : ∀ m, X (v m) = (μ m : ℂ) • v m := fun m =>
    Module.End.mem_eigenspace_iff.1 (hw_mem (e m).1 (e m).2)
  have hμ_bd : ∀ m, t₀ ≤ μ m ∧ μ m ≤ 1 := fun m => by
    refine ⟨(hΛ_fin.mem_toFinset.1 (e m).1.2).1, ?_⟩
    have hsand := externalOp_sandwich hS_m hS_bd hS_supp ℰ hℰ (v m)
    have hinner : (⟪v m, X (v m)⟫_ℂ).re = μ m := by
      rw [hv_eig m, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv_orth.1 m]
      simp
    have hv1 : ‖v m‖ ^ 2 = 1 := by rw [hv_orth.1 m, one_pow]
    linarith [hsand.2.1, hsand.2.2]
  have hM_bd : (M : ℝ) ≤ (π / (3 * t₀)) * (volume ℰ).toReal :=
    lemma_trace_dim_bound hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ hv_orth fun m => by
      rw [hv_eig m, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv_orth.1 m]
      simpa using (hμ_bd m).1
  have hspan : Submodule.span ℂ (Set.range v) = W := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.2 (Set.range_subset_iff.2 fun m => ?_)
      have hmem : v m ∈ Module.End.eigenspace (X : Module.End ℂ FieldL2C) (μ m : ℂ) :=
        hw_mem (e m).1 (e m).2
      exact le_biSup (fun ν : ℝ => Module.End.eigenspace (X : Module.End ℂ FieldL2C) (ν : ℂ))
        (hμ_bd m).1 hmem
    · refine iSup₂_le fun ν hν => ?_
      by_cases hev : Module.End.HasEigenvalue (X : Module.End ℂ FieldL2C) (ν : ℂ)
      · let ev : s := ⟨ν, hΛ_fin.mem_toFinset.2 ⟨hν, hev⟩⟩
        rw [← hw_span ev]
        refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
        refine Submodule.subset_span ⟨e.symm ⟨ev, i⟩, ?_⟩
        dsimp only [v]
        rw [e.apply_symm_apply]
      · rw [Module.End.hasEigenvalue_iff.not_left.1 hev]; exact bot_le
  have hproj : ∀ f : FieldL2C, projCLM W f = ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m := fun f => by
    let u : FieldL2C := ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m
    have hu_mem : u ∈ W := by
      rw [← hspan]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    have horth_sub : f - u ∈ Wᗮ := by
      rw [← hspan]
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ⟪y, f - u⟫_ℂ = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        rw [inner_sub_right]
        have hsum : ⟪v k, u⟫_ℂ = ⟪v k, f⟫_ℂ := by
          dsimp only [u]
          rw [inner_sum]
          simp_rw [inner_smul_right, orthonormal_iff_ite.1 hv_orth k]
          simp
        rw [hsum, sub_self]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    exact projCLM_eq_of_mem_of_sub_mem_orthogonal hu_mem horth_sub
  exact ⟨M, v, μ, hv_orth, hv_real, hμ_bd, hv_eig, hM_bd, hspan, hproj⟩

/-! #### 2.5. Spectral Polynomial Operator `polyOnBand` and Projection Bound `p_Π(X) ≤ P_{W_ext}` -/

/-- Band-restricted polynomial operator `p_Π(X) := p(0) Π + ∑_{j=1}^{\deg p} c_j X^j` on `FieldL2C`.
When `p(0) = 0`, this is simply `∑_{j=1}^{\deg p} c_j X^j`. -/
def polyOnBand (p : ℝ[X]) (X : FieldL2C →L[ℂ] FieldL2C) : FieldL2C →L[ℂ] FieldL2C :=
  (p.coeff 0 : ℂ) • transverseProjBand +
    ∑ j ∈ Finset.Icc 1 p.natDegree, (p.coeff j : ℂ) • (X ^ j)

lemma smoothBandOp_comm_transverseProjInf {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (f : FieldL2C) :
    smoothBandOp hS_m hS_bd (transverseProjInf f) =
      transverseProjInf (smoothBandOp hS_m hS_bd f) := by
  simp only [smoothBandOp, transverseProjInf, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply Lp.ext
  filter_upwards [momRadialMul_coeFn_ae hS_m hS_bd (momTransverseProjInf (vecPhysFourierₗᵢ f)),
    momTransverseProjInf_coeFn_ae (vecPhysFourierₗᵢ f),
    momTransverseProjInf_coeFn_ae (momRadialMul hS_m hS_bd (vecPhysFourierₗᵢ f)),
    momRadialMul_coeFn_ae hS_m hS_bd (vecPhysFourierₗᵢ f)] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, Foundations.Fock.transverseProjC_smul]

lemma transverseProjBand_externalOp {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    transverseProjBand (externalOp hS_m hS_bd ℰ hℰ f) = externalOp hS_m hS_bd ℰ hℰ f := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  simp only [externalOp, ContinuousLinearMap.comp_apply]
  rw [← transverseProjInf_smoothBandOp_eq_band hS_m hS_bd hS_supp,
    ← smoothBandOp_comm_transverseProjInf]
  have hmem : lerayProj ℰ hℰ (smoothBandOp hS_m hS_bd f) ∈ transverseSubspaceInf :=
    (projCLM_mem (leraySubspace ℰ) (smoothBandOp hS_m hS_bd f)).1
  rw [mem_transverseSubspaceInf_iff.1 hmem]

lemma externalOp_transverseProjBand {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    externalOp hS_m hS_bd ℰ hℰ (transverseProjBand f) = externalOp hS_m hS_bd ℰ hℰ f := by
  apply ext_inner_left ℂ
  intro g
  rw [← externalOp_symmetric, ← ContinuousLinearMap.adjoint_inner_left,
    transverseProjBand_adjoint, transverseProjBand_externalOp hS_m hS_bd hS_supp,
    externalOp_symmetric]

/-- Completeness of the finite-dimensional external subspace `W_ext`. -/
lemma completeSpace_externalSubspace {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    CompleteSpace (externalSubspace hS_m hS_bd ℰ hℰ t₀) := by
  have := (externalSubspace_finiteDimensional hS_m hS_bd hS_supp hℰ hℰ_fin ht₀).2
  exact FiniteDimensional.complete ℂ _

/-- Orthogonal projection `P_{W_ext}` onto the finite-dimensional external subspace `W_ext`. -/
def externalProj {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : FieldL2C →L[ℂ] FieldL2C :=
  letI := completeSpace_externalSubspace hS_m hS_bd hS_supp hℰ hℰ_fin ht₀
  projCLM (externalSubspace hS_m hS_bd ℰ hℰ t₀)

private def polyOnBandGen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : ℝ[X]) (P_band X : H →L[ℂ] H) : H →L[ℂ] H :=
  (p.coeff 0 : ℂ) • P_band + ∑ j ∈ Finset.Icc 1 p.natDegree, (p.coeff j : ℂ) • (X ^ j)

private theorem polyOnBand_le_projCLM_abstract {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X P_band : H →L[ℂ] H)
    (hX_comp : IsCompactOperator X)
    (hX_symm : (X : H →ₗ[ℂ] H).IsSymmetric)
    (hX_sand : ∀ u : H, 0 ≤ (⟪u, X u⟫_ℂ).re ∧ (⟪u, X u⟫_ℂ).re ≤ ‖u‖ ^ 2)
    (hP_adj : P_band.adjoint = P_band) (hP_id : P_band.comp P_band = P_band)
    (hPX : ∀ u : H, P_band (X u) = X u) (hXP : ∀ u : H, X (P_band u) = X u)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (W : Submodule ℂ H) [CompleteSpace W]
    (hW_eq : W = ⨆ (μ : ℝ) (_ : t₀ ≤ μ), Module.End.eigenspace (X : Module.End ℂ H) (μ : ℂ))
    {p : ℝ[X]} (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.eval t ≤ if t₀ ≤ t then 1 else 0) :
    ∀ f : H, (⟪f, polyOnBandGen p P_band X f⟫_ℂ).re ≤ (⟪f, projCLM W f⟫_ℂ).re := by
  let D : H →L[ℂ] H := projCLM W - polyOnBandGen p P_band X
  suffices hD_nn : ∀ f : H, 0 ≤ (⟪f, D f⟫_ℂ).re by
    intro f
    have h1 := hD_nn f
    rw [show D f = projCLM W f - polyOnBandGen p P_band X f from
      sub_apply _ _ _, inner_sub_right, Complex.sub_re] at h1
    linarith
  have hpow_eig : ∀ (ev : ℂ) (u : H), X u = ev • u → ∀ j : ℕ, (X ^ j) u = (ev ^ j) • u := by
    intro ev u hu j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      change (X ^ k) (X u) = (ev ^ k * ev) • u
      rw [hu, map_smul, ih, smul_smul, mul_comm]
  have hu_orth_of_lt : ∀ {ev : ℂ} {u : H},
      u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev →
      ¬ (t₀ ≤ ev.re) → u ∈ Wᗮ := by
    intro ev u hu hlt
    have hsub : W ≤ (Submodule.span ℂ ({u} : Set H))ᗮ := by
      rw [hW_eq]
      refine iSup₂_le fun μ hμ y hy => ?_
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      have hne : (μ : ℂ) ≠ ev := by
        intro heq
        have hre : μ = ev.re := by simpa using congrArg Complex.re heq
        exact hlt (hre ▸ hμ)
      have h0 : ⟪u, y⟫_ℂ = 0 :=
        hX_symm.orthogonalFamily_eigenspaces hne.symm ⟨u, hu⟩ ⟨y, hy⟩
      rw [inner_smul_left, h0, mul_zero]
    rw [Submodule.mem_orthogonal]
    intro y hy
    have h0 : ⟪u, y⟫_ℂ = 0 := hsub hy u (Submodule.subset_span rfl)
    rw [← inner_conj_symm, h0, map_zero]
  have hD_inv : ∀ (ev : ℂ) {u : H},
      u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev →
      D u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev := by
    intro ev u hu
    have hu_eq : X u = ev • u := Module.End.mem_eigenspace_iff.1 hu
    have hPi_inv : P_band u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev := by
      rw [Module.End.mem_eigenspace_iff]
      change X (P_band u) = ev • P_band u
      symm
      rw [← map_smul, ← hu_eq, hPX, hXP]
    have hpoly_inv : polyOnBandGen p P_band X u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev := by
      dsimp only [polyOnBandGen]
      simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hPi_inv)
        (Submodule.sum_mem _ fun j _ => ?_)
      rw [hpow_eig ev u hu_eq j]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hu)
    have hP_inv : projCLM W u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev := by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hev : Module.End.HasEigenvalue (X : Module.End ℂ H) ev :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, hu0⟩
        have hreal : starRingEnd ℂ ev = ev := hX_symm.conj_eigenvalue_eq_self hev
        have hev_eq : (ev.re : ℂ) = ev := Complex.conj_eq_iff_re.1 hreal
        by_cases hge : t₀ ≤ ev.re
        · have huW : u ∈ W := by
            rw [hW_eq]
            have hu' : u ∈ Module.End.eigenspace (X : Module.End ℂ H) (ev.re : ℂ) := by
              rwa [hev_eq]
            exact le_biSup (fun ν : ℝ => Module.End.eigenspace (X : Module.End ℂ H) (ν : ℂ)) hge hu'
          rw [projCLM_eq_self_of_mem huW]; exact hu
        · have h0 : projCLM W u = 0 :=
            projCLM_eq_of_mem_of_sub_mem_orthogonal W.zero_mem (by simpa using hu_orth_of_lt hu hge)
          rw [h0]; exact Submodule.zero_mem _
    exact Submodule.sub_mem _ hP_inv hpoly_inv
  have hD_eig_nn : ∀ (ev : ℂ) {u : H},
      u ∈ Module.End.eigenspace (X : Module.End ℂ H) ev →
      0 ≤ (⟪u, D u⟫_ℂ).re := by
    intro ev u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    have hu_eq : X u = ev • u := Module.End.mem_eigenspace_iff.1 hu
    have hev : Module.End.HasEigenvalue (X : Module.End ℂ H) ev :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, hu0⟩
    have hreal : starRingEnd ℂ ev = ev := hX_symm.conj_eigenvalue_eq_self hev
    have hev_eq : (ev.re : ℂ) = ev := Complex.conj_eq_iff_re.1 hreal
    set r : ℝ := ev.re
    have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu0)
    have hsand := hX_sand u
    have hinner_X : (⟪u, X u⟫_ℂ).re = r * ‖u‖ ^ 2 := by
      rw [hu_eq, ← hev_eq, inner_smul_right, Complex.re_ofReal_mul]
      simpa [RCLike.re_to_complex] using congrArg (r * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) u)
    have hr0 : 0 ≤ r := (mul_nonneg_iff_of_pos_right hu_norm_pos).1 (hinner_X ▸ hsand.1)
    have hr1 : r ≤ 1 := by
      have hle : r * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 := by linarith [hinner_X, hsand.2]
      exact le_of_mul_le_mul_right hle hu_norm_pos
    have hp_r := hp r ⟨hr0, hr1⟩
    by_cases hr_zero : r = 0
    · have hev0 : ev = 0 := by rw [← hev_eq, hr_zero]; simp
      have hP0 : projCLM W u = 0 :=
        projCLM_eq_of_mem_of_sub_mem_orthogonal W.zero_mem
          (by simpa using hu_orth_of_lt hu (by change ¬ t₀ ≤ r; linarith))
      have hpoly0 : polyOnBandGen p P_band X u = (p.coeff 0 : ℂ) • P_band u := by
        dsimp only [polyOnBandGen]
        simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply]
        have hsum0 : ∑ j ∈ Finset.Icc 1 p.natDegree, (p.coeff j : ℂ) • (X ^ j) u = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
          rw [hpow_eig ev u hu_eq j, hev0, zero_pow (by omega), zero_smul, smul_zero]
        rw [hsum0, add_zero]
      have hPi_nn : 0 ≤ (⟪u, P_band u⟫_ℂ).re :=
        re_inner_self_nonneg_of_proj P_band hP_adj hP_id u
      have hp0_le : p.coeff 0 ≤ 0 := by
        have h0 := hp 0 ⟨le_rfl, zero_le_one⟩
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
        simpa [not_le.2 ht₀] using h0
      have hDu : D u = -((p.coeff 0 : ℂ) • P_band u) := by
        rw [show D u = projCLM W u - polyOnBandGen p P_band X u from
          sub_apply _ _ _, hP0, hpoly0, zero_sub]
      rw [hDu, inner_neg_right, inner_smul_right, Complex.neg_re, Complex.re_ofReal_mul]
      nlinarith
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hPi_u : P_band u = u := by
        have h1 : P_band (X u) = X u := hPX u
        rw [hu_eq, ← hev_eq, map_smul] at h1
        have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
        exact smul_right_injective H hne h1
      have hpoly_u : polyOnBandGen p P_band X u = ((p.eval r : ℝ) : ℂ) • u := by
        dsimp only [polyOnBandGen]
        simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, hPi_u]
        have hpow_r : ∀ j : ℕ, (X ^ j) u = ((r ^ j : ℝ) : ℂ) • u := fun j => by
          rw [hpow_eig ev u hu_eq j, ← hev_eq, Complex.ofReal_pow]
        simp_rw [hpow_r, smul_smul, ← Complex.ofReal_mul, ← Finset.sum_smul, ← add_smul]
        congr 1
        have heval : p.eval r = p.coeff 0 + ∑ j ∈ Finset.Icc 1 p.natDegree, p.coeff j * r ^ j := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
          simp only [pow_zero, mul_one]
          congr 1
        rw [heval, Complex.ofReal_add, Complex.ofReal_sum]
      by_cases hge : t₀ ≤ r
      · have huW : u ∈ W := by
          rw [hW_eq]
          have hu' : u ∈ Module.End.eigenspace (X : Module.End ℂ H) (r : ℂ) := by
            rwa [hev_eq]
          exact le_biSup (fun ν : ℝ => Module.End.eigenspace (X : Module.End ℂ H) (ν : ℂ)) hge hu'
        simp only [hge, ↓reduceIte] at hp_r
        have hDu : D u = u - ((p.eval r : ℝ) : ℂ) • u := by
          rw [show D u = projCLM W u - polyOnBandGen p P_band X u from
            sub_apply _ _ _, projCLM_eq_self_of_mem huW, hpoly_u]
        rw [hDu, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
        have huu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
          simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) u
        rw [huu]
        nlinarith
      · have hP0 : projCLM W u = 0 :=
          projCLM_eq_of_mem_of_sub_mem_orthogonal W.zero_mem (by simpa using hu_orth_of_lt hu hge)
        simp only [hge, ↓reduceIte] at hp_r
        have hDu : D u = -(((p.eval r : ℝ) : ℂ) • u) := by
          rw [show D u = projCLM W u - polyOnBandGen p P_band X u from
            sub_apply _ _ _, hP0, hpoly_u, zero_sub]
        rw [hDu, inner_neg_right, inner_smul_right, Complex.neg_re, Complex.re_ofReal_mul]
        have huu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
          simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) u
        rw [huu]
        nlinarith
  let E_all : Submodule ℂ H :=
    ⨆ ev : ℂ, Module.End.eigenspace (X : Module.End ℂ H) ev
  have hE_nn : ∀ g ∈ E_all, 0 ≤ (⟪g, D g⟫_ℂ).re := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hg
    have hg_eq : f.sum (fun _ v => v) = ∑ ev ∈ f.support, f ev := rfl
    rw [hg_eq, map_sum, sum_inner]
    simp_rw [inner_sum]
    have hdiag : ∀ ev ∈ f.support, ∑ μ ∈ f.support, ⟪f ev, D (f μ)⟫_ℂ = ⟪f ev, D (f ev)⟫_ℂ := fun ev hev => by
      refine Finset.sum_eq_single ev (fun μ _ hne => ?_) (fun hnot => absurd hev hnot)
      exact hX_symm.orthogonalFamily_eigenspaces hne.symm
        ⟨f ev, hf ev⟩ ⟨D (f μ), hD_inv μ (hf μ)⟩
    rw [Finset.sum_congr rfl hdiag, Complex.re_sum]
    exact Finset.sum_nonneg fun ev _ => hD_eig_nn ev (hf ev)
  have horth_bot : E_allᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hX_comp hX_symm
  have hclos_top : E_all.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth_bot, Submodule.bot_orthogonal_eq_top]
  have hclosed_nn : IsClosed {f : H | 0 ≤ (⟪f, D f⟫_ℂ).re} :=
    isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.inner D.continuous))
  have hsub : (E_all : Set H) ⊆ {f : H | 0 ≤ (⟪f, D f⟫_ℂ).re} := fun g hg => hE_nn g hg
  intro f
  have hf_clos : f ∈ closure (E_all : Set H) := by
    change f ∈ (E_all.topologicalClosure : Set H)
    rw [hclos_top]; trivial
  exact hclosed_nn.closure_subset_iff.2 hsub hf_clos

/-- **Spectral projection inequality `p_Π(X) ≤ P_{W_ext}`** (`appB_cited.tex:66`):
for any real polynomial `p` satisfying `p(t) ≤ 1_{[t₀, 1]}(t)` for all `t ∈ [0, 1]`,
`(⟪f, polyOnBand p X f⟫_ℂ).re ≤ (⟪f, P_{W_ext} f⟫_ℂ).re` for every `f ∈ FieldL2C`. -/
theorem polyOnBand_le_projCLM_externalSubspace {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {p : ℝ[X]}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.eval t ≤ if t₀ ≤ t then 1 else 0)
    (f : FieldL2C) :
    (⟪f, polyOnBand p (externalOp hS_m hS_bd ℰ hℰ) f⟫_ℂ).re ≤
      (⟪f, externalProj hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ f⟫_ℂ).re := by
  let _ : CompleteSpace (externalSubspace hS_m hS_bd ℰ hℰ t₀) :=
    completeSpace_externalSubspace hS_m hS_bd hS_supp hℰ hℰ_fin ht₀
  exact polyOnBand_le_projCLM_abstract (externalOp hS_m hS_bd ℰ hℰ) transverseProjBand
    (isCompactOperator_externalOp hS_m hS_bd hS_supp hℰ hℰ_fin)
    (externalOp_symmetric hS_m hS_bd ℰ hℰ)
    (fun u => ⟨(externalOp_sandwich hS_m hS_bd hS_supp ℰ hℰ u).1,
      (externalOp_sandwich hS_m hS_bd hS_supp ℰ hℰ u).2.1.trans
        (externalOp_sandwich hS_m hS_bd hS_supp ℰ hℰ u).2.2⟩)
    transverseProjBand_adjoint transverseProjBand_comp_self
    (transverseProjBand_externalOp hS_m hS_bd hS_supp ℰ hℰ)
    (externalOp_transverseProjBand hS_m hS_bd hS_supp ℰ hℰ)
    ht₀ (externalSubspace hS_m hS_bd ℰ hℰ t₀) rfl hp f

/-! ### Section 3: Hilbert–Schmidt Kernel Trace, Far-Cut & Curl-Cutoff Layer Bounds, and Telescoping -/

open PauliFierzUV.Foundations.Fock (transverseProjC transverseProjC_smul
  transverseProjC_ortho transverseProjC_eq_self_of_ortho norm_transverseProjC_le
  measurable_transverseProjC)

private lemma transverseProjC_idem (k : Vec3) (v : Vec3C) :
    transverseProjC k (transverseProjC k v) = transverseProjC k v := by
  by_cases hk : k = 0
  · simp [hk]
  · exact transverseProjC_eq_self_of_ortho hk (transverseProjC_ortho k v)

private lemma inner_transverseProjC_self (k : Vec3) (u v : Vec3C) :
    ⟪transverseProjC k u, v⟫_ℂ = ⟪u, transverseProjC k v⟫_ℂ := by
  unfold transverseProjC
  split_ifs
  · simp
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      map_div₀, Complex.conj_ofReal]
    rw [inner_conj_symm u (vecToComplex 3 k)]
    ring

/-! #### 3.1. Powers of `smoothBandOp`, Kernel Columns `kernelColP`, and Universal HS Trace Formula -/

private lemma rpow_neg_three_halves_sq' : ((2 * π) ^ (-(3 : ℝ) / 2)) ^ 2 = ((2 * π) ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul Real.two_pi_pos.le]
  have hexp : (-(3 : ℝ) / 2) * (2 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast]

lemma smoothBandOp_comp {S₁ S₂ : ℝ → ℝ}
    (hS₁_m : Measurable S₁) (hS₁_bd : ∀ r, 0 ≤ S₁ r ∧ S₁ r ≤ 1)
    (hS₂_m : Measurable S₂) (hS₂_bd : ∀ r, 0 ≤ S₂ r ∧ S₂ r ≤ 1) :
    (smoothBandOp hS₁_m hS₁_bd).comp (smoothBandOp hS₂_m hS₂_bd) =
      smoothBandOp (hS₁_m.mul hS₂_m)
        (fun r => ⟨mul_nonneg (hS₁_bd r).1 (hS₂_bd r).1,
          mul_le_one_of_le_one (hS₁_bd r).1 (hS₁_bd r).2 (hS₂_bd r).1 (hS₂_bd r).2⟩) := by
  ext1 f
  simp only [smoothBandOp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply Lp.ext
  filter_upwards [momRadialMul_coeFn_ae hS₁_m hS₁_bd _, momRadialMul_coeFn_ae hS₂_m hS₂_bd _,
    momRadialMul_coeFn_ae (hS₁_m.mul hS₂_m)
      (fun r => ⟨mul_nonneg (hS₁_bd r).1 (hS₂_bd r).1,
        mul_le_one_of_le_one (hS₁_bd r).1 (hS₁_bd r).2 (hS₂_bd r).1 (hS₂_bd r).2⟩) _]
    with k h1 h2 h3
  rw [h1, h2, h3, smul_smul, ← Complex.ofReal_mul]
  rfl

lemma smoothBandOp_pow (P : RadialBandProfile) {m : ℕ} (hm : 1 ≤ m) :
    (smoothBandOp P.measurable P.bounds) ^ m =
      smoothBandOp (P.pow hm).measurable (P.pow hm).bounds := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  induction n with
  | zero =>
    rw [pow_one]
    ext1 f
    simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    congr 1; apply Lp.ext
    filter_upwards [momRadialMul_coeFn_ae P.measurable P.bounds _,
      momRadialMul_coeFn_ae (P.pow (by omega : 1 ≤ 0 + 1)).measurable
        (P.pow (by omega : 1 ≤ 0 + 1)).bounds _] with k h1 h2
    rw [h1, h2]; simp [RadialBandProfile.pow]
  | succ k ih =>
    rw [pow_succ]
    change ((smoothBandOp P.measurable P.bounds) ^ (k + 1)).comp
      (smoothBandOp P.measurable P.bounds) = _
    rw [ih (by omega), smoothBandOp_comp]
    ext1 f
    simp only [smoothBandOp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    congr 1

lemma smoothBandOp_comm_transverseProjBand {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) :
    (smoothBandOp hS_m hS_bd).comp transverseProjBand =
      transverseProjBand.comp (smoothBandOp hS_m hS_bd) := by
  ext1 f
  simp only [transverseProjBand, transverseProjInf, smoothBandOp,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  congr 1; apply Lp.ext
  filter_upwards [momRadialMul_coeFn_ae hS_m hS_bd _,
    momRadialMul_coeFn_ae measurable_bandIndicator bandIndicator_bounds _,
    momTransverseProjInf_coeFn_ae _,
    momRadialMul_coeFn_ae measurable_bandIndicator bandIndicator_bounds _,
    momTransverseProjInf_coeFn_ae _,
    momRadialMul_coeFn_ae hS_m hS_bd _] with k h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, transverseProjC_smul, smul_smul, smul_smul, mul_comm]

lemma smoothBandOp_comp_transverseProjInf_eq_band {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0) :
    (smoothBandOp hS_m hS_bd).comp transverseProjInf =
      (smoothBandOp hS_m hS_bd).comp transverseProjBand := by
  ext1 f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    smoothBandOp_comm_transverseProjInf,
    transverseProjInf_smoothBandOp_eq_band hS_m hS_bd hS_supp]
  exact (congrArg (fun T => T f) (smoothBandOp_comm_transverseProjBand hS_m hS_bd)).symm

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
      ring
    rw [hre, him]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h1

private lemma kernelColHatP_memLp (P : RadialBandProfile) (y : Vec3) (l : Fin 3) :
    MemLp (fun k : Vec3 =>
      (Metric.ball (0 : Vec3) π).indicator
        (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (P.S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)) k) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 =>
      (Metric.ball (0 : Vec3) π).indicator
        (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (P.S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)) k) volume := by
    refine (Measurable.indicator ?_ measurableSet_ball).aestronglyMeasurable
    have hm1 : Measurable (fun k : Vec3 =>
        ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (P.S ‖k‖ : ℂ))) :=
      (measurable_const.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (continuous_id.inner continuous_const).measurable)))).mul
        (Complex.continuous_ofReal.measurable.comp (P.measurable.comp continuous_norm.measurable))
    exact hm1.smul ((Foundations.Fock.measurable_transverseProjC 3).comp
      (measurable_id.prodMk measurable_const))
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hdom : Integrable ((Metric.ball (0 : Vec3) π).indicator
      (fun _ : Vec3 => ((2 * π) ^ 3)⁻¹)) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hk : k ∈ Metric.ball (0 : Vec3) π
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, norm_smul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
      Real.norm_of_nonneg (P.bounds ‖k‖).1]
    have hexp : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = (((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, mul_pow, mul_pow, rpow_neg_three_halves_sq']
    have hS2 : P.S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(P.bounds ‖k‖).1, (P.bounds ‖k‖).2]
    have hstd : ‖stdBasisC l‖ = 1 := by simp [stdBasisC]
    have hp : ‖transverseProjC k (stdBasisC l)‖ ^ 2 ≤ 1 := by
      have := (Foundations.Fock.norm_transverseProjC_le k (stdBasisC l)).trans_eq hstd
      nlinarith [norm_nonneg (transverseProjC k (stdBasisC l))]
    calc ((2 * π) ^ 3)⁻¹ * P.S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2
        ≤ ((2 * π) ^ 3)⁻¹ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by positivity)) hp (sq_nonneg _) (by positivity)
      _ = ((2 * π) ^ 3)⁻¹ := by ring
  · simp [Set.indicator_of_notMem hk]

/-- Momentum-space representation of the kernel column `φ_{y, l} = K_P(· - y) e_l`. -/
def kernelColHatP (P : RadialBandProfile) (y : Vec3) (l : Fin 3) : FieldL2C :=
  (kernelColHatP_memLp P y l).toLp _

/-- Position-space kernel column `φ_{y, l} := K_P(· - y) e_l ∈ FieldL2C` (`appB_cited.tex:74`). -/
def kernelColP (P : RadialBandProfile) (y : Vec3) (l : Fin 3) : FieldL2C :=
  vecPhysFourierₗᵢ.symm (kernelColHatP P y l)

lemma kernelColHatP_coeFn_ae (P : RadialBandProfile) (y : Vec3) (l : Fin 3) :
    (kernelColHatP P y l : Vec3 → Vec3C) =ᵐ[volume] fun k =>
      (Metric.ball (0 : Vec3) π).indicator
        (fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (P.S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)) k :=
  (kernelColHatP_memLp P y l).coeFn_toLp

lemma kernelColP_mem_transverseSubspaceInf (P : RadialBandProfile) (y : Vec3) (l : Fin 3) :
    kernelColP P y l ∈ transverseSubspaceInf := by
  rw [mem_transverseSubspaceInf_iff]
  simp only [kernelColP, transverseProjInf, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  congr 1; apply Lp.ext
  filter_upwards [momTransverseProjInf_coeFn_ae (kernelColHatP P y l),
    kernelColHatP_coeFn_ae P y l] with k h1 h2
  rw [h1, h2]
  by_cases hk : k ∈ Metric.ball (0 : Vec3) π
  · rw [Set.indicator_of_mem hk, Foundations.Fock.transverseProjC_smul,
      transverseProjC_idem]
  · simp [Set.indicator_of_notMem hk]

lemma continuous_kernelColP (P : RadialBandProfile) (l : Fin 3) :
    Continuous (fun y : Vec3 => kernelColP P y l) := by
  have hlip : ∀ y₁ y₂ : Vec3,
      ‖kernelColP P y₁ l - kernelColP P y₂ l‖ ^ 2 ≤
        (π ^ 2 * ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3)) * ‖y₁ - y₂‖ ^ 2 := fun y₁ y₂ => by
    have hn : ‖kernelColP P y₁ l - kernelColP P y₂ l‖ =
        ‖kernelColHatP P y₁ l - kernelColHatP P y₂ l‖ := by
      dsimp only [kernelColP]; rw [← map_sub, vecPhysFourierₗᵢ.symm.norm_map]
    rw [hn, PaperI.lp_norm_sq_eq_integral']
    have hae : (fun k : Vec3 => ‖((kernelColHatP P y₁ l - kernelColHatP P y₂ l : FieldL2C) : Vec3 → Vec3C) k‖ ^ 2)
        =ᵐ[volume] (Metric.ball (0 : Vec3) π).indicator (fun k =>
          ‖((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
              Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))) * (P.S ‖k‖ : ℂ)) •
            transverseProjC k (stdBasisC l)‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (kernelColHatP P y₁ l) (kernelColHatP P y₂ l),
        kernelColHatP_coeFn_ae P y₁ l, kernelColHatP_coeFn_ae P y₂ l] with k hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      by_cases hk : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Set.indicator_of_mem hk, ← sub_smul]
        congr 3; ring
      · simp [Set.indicator_of_notMem hk]
    rw [integral_congr_ae hae, integral_indicator measurableSet_ball]
    have hpt : ∀ k ∈ Metric.ball (0 : Vec3) π,
        ‖((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
            Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))) * (P.S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)‖ ^ 2 ≤
        π ^ 2 * ((2 * π) ^ 3)⁻¹ * ‖y₁ - y₂‖ ^ 2 := fun k hk => by
      have hklt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
      have hdiff_exp : ‖Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
            Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))‖ ≤ π * ‖y₁ - y₂‖ := by
        have hfac : Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
              Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ)) =
            Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ)) *
              (Complex.exp (Complex.I * ((-⟪k, y₁ - y₂⟫_ℝ : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
          push_cast; congr 2; ring
        rw [hfac, norm_mul]
        have hunit : ‖Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (⟪k, y₂⟫_ℝ : ℂ) = (((-⟪k, y₂⟫_ℝ : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hunit, one_mul]
        calc ‖Complex.exp (Complex.I * ((-⟪k, y₁ - y₂⟫_ℝ : ℝ) : ℂ)) - 1‖
            ≤ |-⟪k, y₁ - y₂⟫_ℝ| := norm_exp_I_mul_sub_one_le _
          _ = |⟪k, y₁ - y₂⟫_ℝ| := abs_neg _
          _ ≤ ‖k‖ * ‖y₁ - y₂‖ := abs_real_inner_le_norm k (y₁ - y₂)
          _ ≤ π * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hklt.le (norm_nonneg _)
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
        Real.norm_of_nonneg (P.bounds ‖k‖).1, mul_pow, mul_pow, mul_pow, rpow_neg_three_halves_sq']
      have hS2 : P.S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(P.bounds ‖k‖).1, (P.bounds ‖k‖).2]
      have hstd : ‖stdBasisC l‖ = 1 := by simp [stdBasisC]
      have hp : ‖transverseProjC k (stdBasisC l)‖ ^ 2 ≤ 1 := by
        have := (Foundations.Fock.norm_transverseProjC_le k (stdBasisC l)).trans_eq hstd
        nlinarith [norm_nonneg (transverseProjC k (stdBasisC l))]
      have hexp2 : ‖Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
            Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))‖ ^ 2 ≤ π ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hdiff_exp 2
      calc ((2 * π) ^ 3)⁻¹ *
            ‖Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
              Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))‖ ^ 2 * P.S ‖k‖ ^ 2 *
            ‖transverseProjC k (stdBasisC l)‖ ^ 2
          ≤ ((2 * π) ^ 3)⁻¹ * (π ^ 2 * ‖y₁ - y₂‖ ^ 2) * 1 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (by positivity))
              hS2 (sq_nonneg _) (by positivity)) hp (sq_nonneg _) (by positivity)
        _ = π ^ 2 * ((2 * π) ^ 3)⁻¹ * ‖y₁ - y₂‖ ^ 2 := by ring
    have hint_lhs : IntegrableOn (fun k : Vec3 =>
        ‖((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (⟪k, y₁⟫_ℝ : ℂ)) -
            Complex.exp (-Complex.I * (⟪k, y₂⟫_ℝ : ℂ))) * (P.S ‖k‖ : ℂ)) •
          transverseProjC k (stdBasisC l)‖ ^ 2) (Metric.ball 0 π) volume := by
      refine ((Lp.memLp (kernelColHatP P y₁ l - kernelColHatP P y₂ l)).norm.integrable_sq).integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with k hk hkb
      rw [hk, Set.indicator_of_mem hkb]
    calc ∫ k in Metric.ball (0 : Vec3) π, _
        ≤ ∫ _k in Metric.ball (0 : Vec3) π, (π ^ 2 * ((2 * π) ^ 3)⁻¹ * ‖y₁ - y₂‖ ^ 2) :=
          setIntegral_mono_on hint_lhs (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hpt
      _ = (volume (Metric.ball (0 : Vec3) π)).toReal * (π ^ 2 * ((2 * π) ^ 3)⁻¹ * ‖y₁ - y₂‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (π ^ 2 * ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3)) * ‖y₁ - y₂‖ ^ 2 := by
          rw [volume_ball_vec3 Real.pi_pos]; ring
  set C : ℝ := Real.sqrt (π ^ 2 * ((2 * π) ^ 3)⁻¹ * (4 / 3 * π * π ^ 3))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hlip' : LipschitzWith ⟨C, hC_nn⟩ (fun y : Vec3 => kernelColP P y l) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖kernelColP P y₁ l - kernelColP P y₂ l‖ ^ 2 ≤ (C * ‖y₁ - y₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hlip y₁ y₂
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hC_nn (norm_nonneg _))] at hsqrt
  exact hlip'.continuous

lemma transverseProjBand_smoothBandOp_eval_ae (P : RadialBandProfile) (w : FieldL2C) (l : Fin 3) :
    ∀ᵐ y : Vec3, (transverseProjBand (smoothBandOp P.measurable P.bounds w)) y l =
      ⟪kernelColP P y l, w⟫_ℂ := by
  let ψ : FieldL2C := transverseProjBand (smoothBandOp P.measurable P.bounds w)
  have hψ_hat : ∀ᵐ k : Vec3, (vecPhysFourierₗᵢ ψ) k =
      (Metric.ball (0 : Vec3) π).indicator
        (fun k => (P.S ‖k‖ : ℂ) • transverseProjC k ((vecPhysFourierₗᵢ w) k)) k := by
    have hψ_eq : vecPhysFourierₗᵢ ψ =
        momRadialMul measurable_bandIndicator bandIndicator_bounds
          (momTransverseProjInf (momRadialMul P.measurable P.bounds (vecPhysFourierₗᵢ w))) := by
      simp only [ψ, transverseProjBand, transverseProjInf, smoothBandOp,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    have hsphere : (Metric.sphere (0 : Vec3) π)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact Measure.addHaar_sphere volume (0 : Vec3) π
    filter_upwards [hsphere,
      momRadialMul_coeFn_ae measurable_bandIndicator bandIndicator_bounds _,
      momTransverseProjInf_coeFn_ae _,
      momRadialMul_coeFn_ae P.measurable P.bounds (vecPhysFourierₗᵢ w)] with k hk_sph h1 h2 h3
    rw [hψ_eq, h1, h2, h3, Foundations.Fock.transverseProjC_smul]
    by_cases hlt : ‖k‖ < π
    · have hm : k ∈ Metric.ball (0 : Vec3) π := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      rw [Set.indicator_of_mem hm]; simp [bandIndicator, hlt.le]
    · have hne : ‖k‖ ≠ π := fun h => hk_sph (by simpa [Metric.mem_sphere, dist_zero_right] using h)
      have hgt : π < ‖k‖ := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      have hm : k ∉ Metric.ball (0 : Vec3) π := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      rw [Set.indicator_of_notMem hm, P.supp_le_pi ‖k‖ hgt]; simp [bandIndicator, not_le.2 hgt]
  have hcomp_int : Integrable (fun k : Vec3 => (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) k) volume := by
    have hae_l : (fieldCompLp l (vecPhysFourierₗᵢ ψ) : Vec3 → ℂ) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator (fun k => (vecPhysFourierₗᵢ ψ) k l) := by
      filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ), hψ_hat] with k h1 h2
      rw [h1]
      by_cases hm : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, h2, Set.indicator_of_notMem hm]; rfl
    have h1_ball : MemLp ((Metric.ball (0 : Vec3) π).indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume := by
      have hm : AEStronglyMeasurable ((Metric.ball (0 : Vec3) π).indicator (fun _ : Vec3 => (1 : ℝ))) volume :=
        aestronglyMeasurable_const.indicator measurableSet_ball
      refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
      have heq : (fun x : Vec3 => ‖(Metric.ball (0 : Vec3) π).indicator (fun _ : Vec3 => (1 : ℝ)) x‖ ^ 2) =
          (Metric.ball (0 : Vec3) π).indicator (fun _ : Vec3 => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ Metric.ball (0 : Vec3) π <;> simp [hx]
      rw [heq, integrable_indicator_iff measurableSet_ball]
      exact integrableOn_const measure_ball_lt_top.ne
    have hprod := h1_ball.integrable_mul (Lp.memLp (fieldCompLp l (vecPhysFourierₗᵢ ψ))).norm
    refine hprod.mono' (Lp.memLp _).aestronglyMeasurable ?_
    filter_upwards [hae_l, fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ)] with k h1 _
    by_cases hm : k ∈ Metric.ball (0 : Vec3) π
    · simp [Set.indicator_of_mem hm]
    · simp [h1, Set.indicator_of_notMem hm]
  have hinv := physFourierₗᵢ_symm_eq_ae (d := 3) hcomp_int
  have hψ_comp : (fun y : Vec3 => ψ y l) =ᵐ[volume]
      (((physFourierₗᵢ 3).symm (fieldCompLp l (vecPhysFourierₗᵢ ψ)) : Lp ℂ 2 volume) : Vec3 → ℂ) := by
    have heq : (physFourierₗᵢ 3).symm (fieldCompLp l (vecPhysFourierₗᵢ ψ)) = fieldCompLp l ψ := by
      have hc : fieldCompLp l (vecPhysFourierₗᵢ ψ) = physFourierₗᵢ 3 (fieldCompLp l ψ) := by
        apply Lp.ext
        filter_upwards [fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ),
          vecPhysFourierₗᵢ_comp_ae ψ l] with k h1 h2
        exact h1.trans h2
      rw [hc, (physFourierₗᵢ 3).symm_apply_apply]
    rw [heq]; exact (fieldCompLp_coeFn_ae l ψ).symm
  filter_upwards [hψ_comp, hinv] with y h1 h2
  rw [h1, h2]
  have hinner : ⟪kernelColP P y l, w⟫_ℂ = ⟪kernelColHatP P y l, vecPhysFourierₗᵢ w⟫_ℂ := by
    dsimp only [kernelColP]
    have h := vecPhysFourierₗᵢ.inner_map_map (vecPhysFourierₗᵢ.symm (kernelColHatP P y l)) w
    rw [vecPhysFourierₗᵢ.apply_symm_apply] at h
    exact h.symm
  rw [hinner, L2.inner_def, ← integral_const_mul]
  refine (integral_congr_ae ?_).symm
  filter_upwards [kernelColHatP_coeFn_ae P y l,
    fieldCompLp_coeFn_ae l (vecPhysFourierₗᵢ ψ), hψ_hat] with k hk1 hk2 hk3
  rw [hk1, hk2, hk3]
  by_cases hm : k ∈ Metric.ball (0 : Vec3) π
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_smul_left,
      inner_transverseProjC_self]
    have hstd : ⟪stdBasisC l, transverseProjC k ((vecPhysFourierₗᵢ w) k)⟫_ℂ =
        (transverseProjC k ((vecPhysFourierₗᵢ w) k)) l := by
      simp [stdBasisC, PiLp.inner_apply]
    rw [hstd, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    simp only [neg_neg, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    ring
  · simp [Set.indicator_of_notMem hm]

lemma kernelColP_coeFn_ae (P : RadialBandProfile) (y : Vec3) (l : Fin 3) :
    (kernelColP P y l : Vec3 → Vec3C) =ᵐ[volume] fun x =>
      WithLp.toLp 2 (fun i : Fin 3 => (transverseSmoothKernelP P (x - y) i l : ℂ)) := by
  have hcoord : ∀ i : Fin 3,
      (fun x : Vec3 => (kernelColP P y l : Vec3 → Vec3C) x i) =ᵐ[volume]
        fun x => (transverseSmoothKernelP P (x - y) i l : ℂ) := fun i => by
    have hcomp_ae : (fieldCompLp i (kernelColHatP P y l) : Vec3 → ℂ) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator (fun k =>
          ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (P.S ‖k‖ : ℂ)) *
            (transverseProjC k (stdBasisC l) i)) := by
      filter_upwards [fieldCompLp_coeFn_ae i (kernelColHatP P y l),
        kernelColHatP_coeFn_ae P y l] with k h1 h2
      rw [h1, h2]
      by_cases hk : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]; rfl
      · simp [Set.indicator_of_notMem hk]
    have hcomp_int : Integrable (fun k : Vec3 => (fieldCompLp i (kernelColHatP P y l) : Vec3 → ℂ) k) volume := by
      have hdom : Integrable ((Metric.ball (0 : Vec3) π).indicator
          (fun _ : Vec3 => (2 * π) ^ (-(3 : ℝ) / 2))) volume := by
        rw [integrable_indicator_iff measurableSet_ball]
        exact integrableOn_const measure_ball_lt_top.ne
      refine hdom.mono' (Lp.memLp _).aestronglyMeasurable ?_
      filter_upwards [hcomp_ae] with k hk
      rw [hk]
      by_cases hkb : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hkb, Set.indicator_of_mem hkb, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
          Real.norm_of_nonneg (P.bounds ‖k‖).1]
        have hexp : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = (((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hcomp_le : ‖transverseProjC k (stdBasisC l) i‖ ≤ 1 := by
          have h1 : ‖transverseProjC k (stdBasisC l) i‖ ≤ ‖transverseProjC k (stdBasisC l)‖ :=
            PiLp.norm_apply_le _ i
          have h2 : ‖transverseProjC k (stdBasisC l)‖ ≤ 1 :=
            (Foundations.Fock.norm_transverseProjC_le k (stdBasisC l)).trans_eq (by simp [stdBasisC])
          exact h1.trans h2
        rw [hexp, mul_one]
        calc (2 * π) ^ (-(3 : ℝ) / 2) * P.S ‖k‖ * ‖transverseProjC k (stdBasisC l) i‖
            ≤ (2 * π) ^ (-(3 : ℝ) / 2) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (P.bounds ‖k‖).2 (by positivity))
                hcomp_le (norm_nonneg _) (by positivity)
          _ = (2 * π) ^ (-(3 : ℝ) / 2) := by ring
      · simp [Set.indicator_of_notMem hkb]
    have hinv := physFourierₗᵢ_symm_eq_ae (d := 3) hcomp_int
    have hcomp_pos : (fun x : Vec3 => (kernelColP P y l : Vec3 → Vec3C) x i) =ᵐ[volume]
        (((physFourierₗᵢ 3).symm (fieldCompLp i (kernelColHatP P y l)) : Lp ℂ 2 volume) : Vec3 → ℂ) := by
      have heq : (physFourierₗᵢ 3).symm (fieldCompLp i (kernelColHatP P y l)) =
          fieldCompLp i (kernelColP P y l) := by
        change (physFourierₗᵢ 3).symm (fieldCompLp i (kernelColHatP P y l)) =
          fieldCompLp i (ofFieldCompLp fun r => (physFourierₗᵢ 3).symm (fieldCompLp r (kernelColHatP P y l)))
        rw [fieldCompLp_ofFieldCompLp]
      rw [heq]; exact (fieldCompLp_coeFn_ae i (kernelColP P y l)).symm
    filter_upwards [hcomp_pos, hinv] with x h1 h2
    rw [h1, h2]
    have hae0 : ∀ᵐ k : Vec3, k ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton 0
    have hmat_eq : ∀ k : Vec3, k ≠ 0 →
        transverseProjC k (stdBasisC l) i = (transverseProjMat k i l : ℂ) := fun k hk => by
      unfold transverseProjC transverseProjMat
      simp only [hk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        stdBasisC_apply, vecToComplex_apply]
      have hin : ⟪vecToComplex 3 k, stdBasisC l⟫_ℂ = (k l : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        fin_cases l <;> simp [stdBasisC]
      rw [hin]
      split_ifs <;> push_cast <;> ring
    have hint_eq : (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ k : Vec3, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          (fieldCompLp i (kernelColHatP P y l) : Vec3 → ℂ) k =
        (((2 * π) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ k in Metric.ball (0 : Vec3) π,
          ((P.S ‖k‖ * transverseProjMat k i l : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) := by
      have hcongr : (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            (fieldCompLp i (kernelColHatP P y l) : Vec3 → ℂ) k) =ᵐ[volume]
          (Metric.ball (0 : Vec3) π).indicator (fun k =>
            (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
              (((P.S ‖k‖ * transverseProjMat k i l : ℝ) : ℂ) *
                Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)))) := by
        filter_upwards [hcomp_ae, hae0] with k hk hk0
        rw [hk]
        by_cases hkb : k ∈ Metric.ball (0 : Vec3) π
        · rw [Set.indicator_of_mem hkb, Set.indicator_of_mem hkb, hmat_eq k hk0,
            inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
            show Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) / Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) =
              Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) by
              rw [div_eq_mul_inv, ← Complex.exp_neg]; ring_nf]
          push_cast; ring
        · simp [Set.indicator_of_notMem hkb]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_ball, integral_const_mul,
        ← mul_assoc, ← Complex.ofReal_mul, ← sq, rpow_neg_three_halves_sq', Complex.ofReal_inv]
    simp only [Nat.cast_ofNat]
    rw [hint_eq]
    -- Split `exp(i ⟪k, x - y⟫) = cos + i sin`; the odd `sin` part integrates to `0`.
    have hbd_mat : ∀ k : Vec3, |transverseProjMat k i l| ≤ 1 := fun k => by
      unfold transverseProjMat
      split_ifs with hk hil
      · norm_num
      · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hki : k i ^ 2 ≤ ‖k‖ ^ 2 := by
          have := PiLp.norm_apply_le k i; rw [Real.norm_eq_abs] at this
          nlinarith [sq_abs (k i), abs_nonneg (k i)]
        subst hil
        rw [abs_le]; constructor
        · have : k i * k i / ‖k‖ ^ 2 ≤ 1 := (div_le_one hpos).2 (by nlinarith)
          linarith
        · have : 0 ≤ k i * k i / ‖k‖ ^ 2 := div_nonneg (by nlinarith) hpos.le
          linarith
      · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkl : |k l| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k l
        rw [zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
        nlinarith [abs_nonneg (k i), abs_nonneg (k l)]
    have hm_mat : Measurable (fun k : Vec3 => transverseProjMat k i l) := by
      unfold transverseProjMat
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable).div (continuous_norm.pow 2).measurable)
    have hint_cos : IntegrableOn (fun k : Vec3 => P.S ‖k‖ * transverseProjMat k i l * Real.cos ⟪k, x - y⟫_ℝ)
        (Metric.ball 0 π) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
      · exact (((P.measurable.comp continuous_norm.measurable).mul hm_mat).mul
          (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
        exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
          (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
          (abs_nonneg _) (Real.abs_cos_le_one _)
    have hint_sin : IntegrableOn (fun k : Vec3 => P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ)
        (Metric.ball 0 π) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
      · exact (((P.measurable.comp continuous_norm.measurable).mul hm_mat).mul
          (Real.continuous_sin.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
        exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
          (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
          (abs_nonneg _) (Real.abs_sin_le_one _)
    have hsin_zero : ∫ k in Metric.ball (0 : Vec3) π,
        P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ = 0 := by
      have hmp := Measure.measurePreserving_neg (volume : Measure Vec3)
      have hset := hmp.setIntegral_image_emb (Homeomorph.neg Vec3).measurableEmbedding
        (fun k : Vec3 => P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ)
        (Metric.ball (0 : Vec3) π)
      have himg : Neg.neg '' Metric.ball (0 : Vec3) π = Metric.ball (0 : Vec3) π := by
        ext k; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
        exact ⟨fun ⟨z, hz, hzk⟩ => by rw [← hzk, norm_neg]; exact hz,
          fun hk => ⟨-k, by rwa [norm_neg], neg_neg k⟩⟩
      rw [himg] at hset
      have hneg_eq : ∫ k in Metric.ball (0 : Vec3) π,
            P.S ‖-k‖ * transverseProjMat (-k) i l * Real.sin ⟪-k, x - y⟫_ℝ =
          -(∫ k in Metric.ball (0 : Vec3) π,
            P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
        have hmat_even : transverseProjMat (-k) i l = transverseProjMat k i l := by
          unfold transverseProjMat
          by_cases hk : k = 0
          · simp [hk]
          · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
            simp [hk, hnk]
        rw [norm_neg, hmat_even, inner_neg_left, Real.sin_neg, mul_neg]
      rw [hneg_eq] at hset
      linarith
    have hsplit : (fun k : Vec3 => ((P.S ‖k‖ * transverseProjMat k i l : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ))) =
        fun k => ((P.S ‖k‖ * transverseProjMat k i l * Real.cos ⟪k, x - y⟫_ℝ : ℝ) : ℂ) +
          Complex.I * ((P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ : ℝ) : ℂ) := by
      ext k
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hof1 : ∫ k in Metric.ball (0 : Vec3) π,
          ((P.S ‖k‖ * transverseProjMat k i l * Real.cos ⟪k, x - y⟫_ℝ : ℝ) : ℂ) =
        ((∫ k in Metric.ball (0 : Vec3) π,
          P.S ‖k‖ * transverseProjMat k i l * Real.cos ⟪k, x - y⟫_ℝ : ℝ) : ℂ) := integral_ofReal
    have hof2 : ∫ k in Metric.ball (0 : Vec3) π,
          ((P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ : ℝ) : ℂ) =
        ((∫ k in Metric.ball (0 : Vec3) π,
          P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ : ℝ) : ℂ) := integral_ofReal
    have hint_cos_c : IntegrableOn
        (fun k : Vec3 => ((P.S ‖k‖ * transverseProjMat k i l * Real.cos ⟪k, x - y⟫_ℝ : ℝ) : ℂ))
        (Metric.ball (0 : Vec3) π) volume :=
      Complex.ofRealCLM.integrable_comp hint_cos
    have hint_sin_c : IntegrableOn
        (fun k : Vec3 => Complex.I * ((P.S ‖k‖ * transverseProjMat k i l * Real.sin ⟪k, x - y⟫_ℝ : ℝ) : ℂ))
        (Metric.ball (0 : Vec3) π) volume :=
      (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
    rw [hsplit, integral_add hint_cos_c hint_sin_c,
      hof1, integral_const_mul, hof2, hsin_zero, Complex.ofReal_zero, mul_zero, add_zero,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rfl
  filter_upwards [hcoord 0, hcoord 1, hcoord 2] with x h0 h1 h2
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma tsum_norm_sq_eq_tsum_norm_adjoint_sq_two {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H) (b₂ : HilbertBasis ι₂ ℂ H) (T : H →L[ℂ] H) :
    ∑' i : ι₁, ENNReal.ofReal (‖T (b₁ i)‖ ^ 2) =
      ∑' j : ι₂, ENNReal.ofReal (‖T.adjoint (b₂ j)‖ ^ 2) := by
  have h1 := PaperI.opTrace_adjoint_comp_eq_tsum_norm_sq b₁ T
  have h2 := PaperI.opTrace_adjoint_mul_self_eq b₁ b₂ T
  rw [← h1, h2]
  unfold PaperI.opTrace
  refine tsum_congr fun j => ?_
  congr 1
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left T]
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T.adjoint (b₂ j))

private lemma adjoint_comp_four {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B C D : H →L[ℂ] H)
    (hB : B.adjoint = B) (hC : C.adjoint = C) (hD : D.adjoint = D) :
    (A.comp (B.comp (C.comp D))).adjoint = D.comp (C.comp (B.comp A.adjoint)) := by
  simp only [ContinuousLinearMap.adjoint_comp, hB, hC, hD, ContinuousLinearMap.comp_assoc]

private lemma norm_inner_adjoint_right' {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (u v : H) :
    ‖⟪u, A.adjoint v⟫_ℂ‖ = ‖⟪v, A u⟫_ℂ‖ := by
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.norm_conj]

/-- **Universal Hilbert–Schmidt kernel trace formula (`appB_cited.tex:72,76`)**:
for any bounded operator `A : FieldL2C →L[ℂ] FieldL2C`, radial profile `P`, measurable set `Q`,
and arbitrary Hilbert basis `b` of `FieldL2C`:
`∑' i, ‖A (S_P (Π (1_Q (b i))))‖² = ∫⁻ y in Q, ∑ l, ‖A (φ_{y, l})‖² dy`. -/
theorem tsum_norm_comp_smoothBand_proj_eq (A : FieldL2C →L[ℂ] FieldL2C)
    (P : RadialBandProfile) {Q : Set Vec3} (hQ : MeasurableSet Q)
    {ι : Type*} (b : HilbertBasis ι ℂ FieldL2C) :
    ∑' i : ι, ENNReal.ofReal
        (‖A (smoothBandOp P.measurable P.bounds (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) =
      ∫⁻ y in Q, ENNReal.ofReal (∑ l : Fin 3, ‖A (kernelColP P y l)‖ ^ 2) := by
  obtain ⟨b_c⟩ := exists_countableFieldL2Basis
  let T : FieldL2C →L[ℂ] FieldL2C :=
    A.comp ((smoothBandOp P.measurable P.bounds).comp (transverseProjBand.comp (regionProj Q hQ)))
  have hT_adj : T.adjoint =
      (regionProj Q hQ).comp (transverseProjBand.comp
        ((smoothBandOp P.measurable P.bounds).comp A.adjoint)) :=
    adjoint_comp_four A (smoothBandOp P.measurable P.bounds) transverseProjBand (regionProj Q hQ)
      (smoothBandOp_adjoint P.measurable P.bounds) transverseProjBand_adjoint (regionProj_adjoint Q hQ)
  have hstep1 : ∑' i : ι, ENNReal.ofReal
      (‖A (smoothBandOp P.measurable P.bounds (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖T.adjoint (b_c j)‖ ^ 2) :=
    tsum_norm_sq_eq_tsum_norm_adjoint_sq_two b b_c T
  rw [hstep1]
  have hterm : ∀ j, ENNReal.ofReal (‖T.adjoint (b_c j)‖ ^ 2) =
      ∫⁻ y in Q, ENNReal.ofReal (∑ l : Fin 3, ‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2) := fun j => by
    let w : FieldL2C := A.adjoint (b_c j)
    let ψ : FieldL2C := transverseProjBand (smoothBandOp P.measurable P.bounds w)
    have hTj : T.adjoint (b_c j) = regionProj Q hQ ψ := by
      rw [hT_adj]; rfl
    rw [hTj, PaperI.lp_norm_sq_eq_integral']
    have hae_Q : (fun y : Vec3 => ‖(regionProj Q hQ ψ : Vec3 → Vec3C) y‖ ^ 2) =ᵐ[volume]
        Q.indicator (fun y => ∑ l : Fin 3, ‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2) := by
      filter_upwards [regionProj_coeFn_ae Q hQ ψ,
        transverseProjBand_smoothBandOp_eval_ae P w 0,
        transverseProjBand_smoothBandOp_eval_ae P w 1,
        transverseProjBand_smoothBandOp_eval_ae P w 2] with y hy h0 h1 h2
      rw [hy]
      by_cases hyQ : y ∈ Q
      · rw [Set.indicator_of_mem hyQ, Set.indicator_of_mem hyQ, norm_sq_vecC,
          Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
        simp only [w, norm_inner_adjoint_right']
      · simp [Set.indicator_of_notMem hyQ]
    have hint_Q : IntegrableOn (fun y : Vec3 => ∑ l : Fin 3, ‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2)
        Q volume := by
      refine ((Lp.memLp (regionProj Q hQ ψ)).norm.integrable_sq).integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae hae_Q, ae_restrict_mem hQ] with y hy hyQ
      rw [hy, Set.indicator_of_mem hyQ]
    rw [integral_congr_ae hae_Q, integral_indicator hQ,
      ofReal_integral_eq_lintegral_ofReal hint_Q
        (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [hterm]
  have hmeas_j : ∀ j, AEMeasurable
      (fun y : Vec3 => ENNReal.ofReal (∑ l : Fin 3, ‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2))
      (volume.restrict Q) := fun j => by
    have hcont : Continuous (fun y : Vec3 => ∑ l : Fin 3, ‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2) :=
      continuous_finsetSum Finset.univ fun l _ =>
        ((continuous_const.inner (A.continuous.comp (continuous_kernelColP P l))).norm.pow 2)
    exact hcont.measurable.ennreal_ofReal.aemeasurable
  rw [← lintegral_tsum hmeas_j]
  refine lintegral_congr fun y => ?_
  have hsplit : ∀ j, ENNReal.ofReal (∑ l : Fin 3, ‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2) =
      ∑ l : Fin 3, ENNReal.ofReal (‖⟪b_c j, A (kernelColP P y l)⟫_ℂ‖ ^ 2) := fun j =>
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp_rw [hsplit, Fin.sum_univ_three, ENNReal.tsum_add, PaperI.parseval_ennreal b_c]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]

/-! #### 3.2. Ball Average `ballAvg` and Exact Main Term `tr(1_Q S^{2j} Π 1_Q) = ρ_m |Q| ⟨S^{2j}⟩` -/

/-- Ball average `⟨g⟩ := (vol B(0, π))⁻¹ ∫_{|k| < π} g(‖k‖) dk` (`appB_cited.tex:82`). -/
def ballAvg (g : ℝ → ℝ) : ℝ :=
  (∫ k in Metric.ball (0 : Vec3) π, g ‖k‖) / (4 / 3 * π * π ^ 3)

lemma ballAvg_const (c : ℝ) : ballAvg (fun _ => c) = c := by
  unfold ballAvg
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_vec3 Real.pi_pos]
  have hpos : 0 < 4 / 3 * π * π ^ 3 := by positivity
  field_simp [hpos.ne']

lemma ballAvg_nonneg {g : ℝ → ℝ} (hg : ∀ r, 0 ≤ g r) : 0 ≤ ballAvg g :=
  div_nonneg (integral_nonneg fun k => hg ‖k‖) (by positivity)

lemma ballAvg_add {g₁ g₂ : ℝ → ℝ}
    (h₁ : IntegrableOn (fun k : Vec3 => g₁ ‖k‖) (Metric.ball 0 π) volume)
    (h₂ : IntegrableOn (fun k : Vec3 => g₂ ‖k‖) (Metric.ball 0 π) volume) :
    ballAvg (fun r => g₁ r + g₂ r) = ballAvg g₁ + ballAvg g₂ := by
  unfold ballAvg
  rw [integral_add h₁ h₂, add_div]

lemma ballAvg_const_mul (c : ℝ) (g : ℝ → ℝ) :
    ballAvg (fun r => c * g r) = c * ballAvg g := by
  unfold ballAvg
  rw [integral_const_mul, mul_div_assoc]

lemma ballAvg_mono {g₁ g₂ : ℝ → ℝ}
    (h₁ : IntegrableOn (fun k : Vec3 => g₁ ‖k‖) (Metric.ball 0 π) volume)
    (h₂ : IntegrableOn (fun k : Vec3 => g₂ ‖k‖) (Metric.ball 0 π) volume)
    (hle : ∀ r, r < π → g₁ r ≤ g₂ r) :
    ballAvg g₁ ≤ ballAvg g₂ := by
  unfold ballAvg
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine setIntegral_mono_on h₁ h₂ measurableSet_ball fun k hk => ?_
  exact hle ‖k‖ (by simpa [Metric.mem_ball, dist_zero_right] using hk)

/-- Exact squared norm sum of the kernel columns:
`∑ l, ‖φ_{y, l}‖² = (π / 3) * ballAvg (fun r => P.S r ^ 2)` (`appB_cited.tex:82`). -/
theorem sum_norm_sq_kernelColP (P : RadialBandProfile) (y : Vec3) :
    ∑ l : Fin 3, ‖kernelColP P y l‖ ^ 2 = (π / 3) * ballAvg (fun r => P.S r ^ 2) := by
  have hnorm_l : ∀ l : Fin 3, ‖kernelColP P y l‖ ^ 2 =
      ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π,
        P.S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2 := fun l => by
    have hn : ‖kernelColP P y l‖ = ‖kernelColHatP P y l‖ := by
      dsimp only [kernelColP]; exact vecPhysFourierₗᵢ.symm.norm_map _
    rw [hn, PaperI.lp_norm_sq_eq_integral']
    have hae : (fun k : Vec3 => ‖(kernelColHatP P y l : Vec3 → Vec3C) k‖ ^ 2) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator (fun k =>
          ((2 * π) ^ 3)⁻¹ * (P.S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)) := by
      filter_upwards [kernelColHatP_coeFn_ae P y l] with k hk
      rw [hk]
      by_cases hkb : k ∈ Metric.ball (0 : Vec3) π
      · rw [Set.indicator_of_mem hkb, Set.indicator_of_mem hkb, norm_smul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
          Real.norm_of_nonneg (P.bounds ‖k‖).1]
        have hexp : ‖Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (⟪k, y⟫_ℝ : ℂ) = (((-⟪k, y⟫_ℝ : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one, mul_pow, mul_pow, rpow_neg_three_halves_sq']; ring
      · simp [Set.indicator_of_notMem hkb]
    rw [integral_congr_ae hae, integral_indicator measurableSet_ball, integral_const_mul]
  have hint_l : ∀ l : Fin 3, IntegrableOn
      (fun k : Vec3 => P.S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2)
      (Metric.ball 0 π) volume := fun l => by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (((P.measurable.comp continuous_norm.measurable).pow_const 2).mul
        (((Foundations.Fock.measurable_transverseProjC 3).comp
          (measurable_id.prodMk measurable_const)).norm.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hS2 : P.S ‖k‖ ^ 2 ≤ 1 := by nlinarith [(P.bounds ‖k‖).1, (P.bounds ‖k‖).2]
      have hstd : ‖stdBasisC l‖ = 1 := by simp [stdBasisC]
      have hp : ‖transverseProjC k (stdBasisC l)‖ ^ 2 ≤ 1 := by
        have := (Foundations.Fock.norm_transverseProjC_le k (stdBasisC l)).trans_eq hstd
        nlinarith [norm_nonneg (transverseProjC k (stdBasisC l))]
      exact mul_le_one_of_le_one (sq_nonneg _) hS2 (sq_nonneg _) hp
  simp_rw [hnorm_l, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun l _ => hint_l l]
  have htr2 : ∀ k : Vec3, k ≠ 0 → ∑ l : Fin 3, ‖transverseProjC k (stdBasisC l)‖ ^ 2 = 2 := fun k hk => by
    have hcomp : ∀ l : Fin 3, ‖transverseProjC k (stdBasisC l)‖ ^ 2 = 1 - k l ^ 2 / ‖k‖ ^ 2 := fun l => by
      have hin : ⟪vecToComplex 3 k, stdBasisC l⟫_ℂ = (k l : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        fin_cases l <;> simp [stdBasisC]
      have hre : (⟪stdBasisC l, transverseProjC k (stdBasisC l)⟫_ℂ).re = 1 - k l ^ 2 / ‖k‖ ^ 2 := by
        unfold transverseProjC
        simp only [hk, ↓reduceIte, inner_sub_right, inner_smul_right, hin]
        have h1 : ⟪stdBasisC l, stdBasisC l⟫_ℂ = 1 := by simp [stdBasisC]
        have h2 : ⟪stdBasisC l, vecToComplex 3 k⟫_ℂ = (k l : ℂ) := by simp [stdBasisC, PiLp.inner_apply]
        rw [h1, h2]
        have hsq : ((k l : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k l : ℂ) = (((k l) ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsq, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      calc ‖transverseProjC k (stdBasisC l)‖ ^ 2
          = (⟪transverseProjC k (stdBasisC l), transverseProjC k (stdBasisC l)⟫_ℂ).re :=
            (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        _ = (⟪stdBasisC l, transverseProjC k (transverseProjC k (stdBasisC l))⟫_ℂ).re := by
            rw [inner_transverseProjC_self]
        _ = (⟪stdBasisC l, transverseProjC k (stdBasisC l)⟫_ℂ).re := by
            rw [transverseProjC_idem]
        _ = 1 - k l ^ 2 / ‖k‖ ^ 2 := hre
    simp_rw [hcomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div, ← norm_sq_vec]
    rw [div_self (pow_pos (norm_pos_iff.2 hk) 2).ne']; norm_num
  have hae0 : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp only [not_not]; exact measure_singleton 0)
  have hint_eq : ∫ k in Metric.ball (0 : Vec3) π,
        ∑ l : Fin 3, P.S ‖k‖ ^ 2 * ‖transverseProjC k (stdBasisC l)‖ ^ 2 =
      2 * ∫ k in Metric.ball (0 : Vec3) π, P.S ‖k‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae0] with k hk
    rw [← Finset.mul_sum, htr2 k hk, mul_comm]
  rw [hint_eq]
  unfold ballAvg
  have hpi := Real.pi_pos
  field_simp [hpi.ne']
  ring

/-- **Exact main-term Hilbert–Schmidt trace (`appB_cited.tex:82`)**:
for any radial profile `P`, measurable finite-volume `Q`, and Hilbert basis `b`:
`∑' i, ‖S_P (Π (1_Q (b i)))‖² = (π / 3) |Q| ⟨S_P²⟩`. -/
theorem tsum_norm_sq_smoothBand_proj_eq (P : RadialBandProfile)
    {Q : Set Vec3} (hQ : MeasurableSet Q) (hQ_fin : volume Q < ⊤)
    {ι : Type*} (b : HilbertBasis ι ℂ FieldL2C) :
    Summable (fun i : ι => ‖smoothBandOp P.measurable P.bounds (transverseProjBand (regionProj Q hQ (b i)))‖ ^ 2) ∧
    (∑' i : ι, ‖smoothBandOp P.measurable P.bounds (transverseProjBand (regionProj Q hQ (b i)))‖ ^ 2) =
      (π / 3) * (volume Q).toReal * ballAvg (fun r => P.S r ^ 2) := by
  have henn := tsum_norm_comp_smoothBand_proj_eq (ContinuousLinearMap.id ℂ FieldL2C) P hQ b
  simp only [ContinuousLinearMap.id_apply, sum_norm_sq_kernelColP] at henn
  rw [setLIntegral_const, ← ENNReal.ofReal_toReal hQ_fin.ne,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (ballAvg_nonneg fun _ => sq_nonneg _))] at henn
  have hval_nn : 0 ≤ (π / 3) * (volume Q).toReal * ballAvg (fun r => P.S r ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (ballAvg_nonneg fun _ => sq_nonneg _)
  have hval_eq : (π / 3) * ballAvg (fun r => P.S r ^ 2) * (volume Q).toReal =
      (π / 3) * (volume Q).toReal * ballAvg (fun r => P.S r ^ 2) := by ring
  rw [hval_eq] at henn
  have hsum : Summable (fun i : ι =>
      ‖smoothBandOp P.measurable P.bounds (transverseProjBand (regionProj Q hQ (b i)))‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _)
      (c := (π / 3) * (volume Q).toReal * ballAvg (fun r => P.S r ^ 2)) fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s,
        ‖smoothBandOp P.measurable P.bounds (transverseProjBand (regionProj Q hQ (b i)))‖ ^ 2) ≤
        ENNReal.ofReal ((π / 3) * (volume Q).toReal * ballAvg (fun r => P.S r ^ 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← henn]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff hval_nn).1 h1
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) hval_nn).1 henn

/-! #### 3.3. Exterior 3D Radial Integral and Far-Cut Hilbert–Schmidt Bound -/

/-- Exact 3D exterior integral `∫_{‖w‖ ≥ R} ‖w‖⁻⁶ dw = (4 π / 3) / R³` for `R > 0`. -/
lemma integral_compl_ball_inv_norm_six {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun w : Vec3 => (‖w‖ ^ 6)⁻¹) (Metric.ball (0 : Vec3) R)ᶜ volume ∧
    ∫ w in (Metric.ball (0 : Vec3) R)ᶜ, (‖w‖ ^ 6)⁻¹ = (4 * π / 3) / R ^ 3 := by
  let f : ℝ → ℝ := fun r => if R ≤ r then (r ^ 6)⁻¹ else 0
  have hind : (Metric.ball (0 : Vec3) R)ᶜ.indicator (fun w : Vec3 => (‖w‖ ^ 6)⁻¹) =
      fun w => f ‖w‖ := by
    ext w
    by_cases hw : w ∈ (Metric.ball (0 : Vec3) R)ᶜ
    · have hge : R ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      simp [hw, f, hge]
    · have hlt : ¬ R ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      simp [hw, f, hlt]
  have hvol : (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * π / 3 := by
    rw [Measure.real, volume_ball_vec3 one_pos]; ring
  have hrad : ∫ w : Vec3, f ‖w‖ = (4 * π / 3) / R ^ 3 := by
    rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3)) f]
    have hdim : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
    rw [hdim, hvol]
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    have hIoi : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r = ∫ r in Set.Ioi R, (r ^ 4)⁻¹ := by
      have heq1 : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r =
          ∫ r : ℝ, (Set.Ici R).indicator (fun t => (t ^ 4)⁻¹) r := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        by_cases hrR : R ≤ r
        · have hr0 : 0 < r := lt_of_lt_of_le hR hrR
          have hmem1 : r ∈ Set.Ioi (0 : ℝ) := hr0
          have hmem2 : r ∈ Set.Ici R := hrR
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
          dsimp only [f]; simp only [hrR, ↓reduceIte]
          field_simp [hr0.ne']
        · have hnot2 : r ∉ Set.Ici R := hrR
          rw [Set.indicator_of_notMem hnot2]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0]; simp [f, hrR]
          · rw [Set.indicator_of_notMem hr0]
      rw [heq1, integral_indicator measurableSet_Ici,
        setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    rw [hIoi]
    let F : ℝ → ℝ := fun r => -(3 * r ^ 3)⁻¹
    have hderiv : ∀ r ∈ Set.Ici R, HasDerivAt F ((r ^ 4)⁻¹) r := fun r hr => by
      have hr_pos : 0 < r := lt_of_lt_of_le hR hr
      have hd : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (9 * r ^ 2) r := by
        convert (hasDerivAt_pow 3 r).const_mul (3 : ℝ) using 1; ring
      have hinv := (hd.inv (by positivity : 3 * r ^ 3 ≠ 0)).neg
      convert hinv using 1
      field_simp [hr_pos.ne']; ring
    have hFinf : Tendsto F atTop (𝓝 0) := by
      have hpow : Tendsto (fun r : ℝ => 3 * r ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
      simpa [F] using (tendsto_inv_atTop_zero.comp hpow).neg
    have h1d : ∫ r in Set.Ioi R, (r ^ 4)⁻¹ = (3 * R ^ 3)⁻¹ := by
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
        (fun r hr => by have : 0 < r := lt_of_lt_of_le hR (le_of_lt hr); positivity) hFinf
      simpa [F] using h
    rw [h1d]; ring
  have hval : ∫ w in (Metric.ball (0 : Vec3) R)ᶜ, (‖w‖ ^ 6)⁻¹ = (4 * π / 3) / R ^ 3 := by
    rw [← integral_indicator measurableSet_ball.compl, hind, hrad]
  have hint : IntegrableOn (fun w : Vec3 => (‖w‖ ^ 6)⁻¹) (Metric.ball (0 : Vec3) R)ᶜ volume := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [h0] at hval
    have hpos : 0 < (4 * π / 3) / R ^ 3 := by positivity
    linarith
  exact ⟨hint, hval⟩

/-- **Far-cut Hilbert–Schmidt bound (`appB_cited.tex:72`)**:
for any `P : RadialBandProfile` with HS kernel bound `C_P`, measurable `ℰ, Q` (`volume Q < ∞`),
and `D_Q > 0` with `dist(Q, ℰᶜ) ≥ D_Q`:
`∑' i, ‖1_{ℰᶜ} S_P Π 1_Q (b i)‖² ≤ (4 π / 3) C_P² |Q| D_Q⁻³`. -/
theorem farCut_hs_bound (P : RadialBandProfile) {C_P : ℝ} (_hCP_nn : 0 ≤ C_P)
    (hCP : ∀ w : Vec3, Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2) ≤
      C_P / (1 + ‖w‖) ^ 3)
    {ℰ Q : Set Vec3} (hℰ : MeasurableSet ℰ) (hQ : MeasurableSet Q) (hQ_fin : volume Q < ⊤)
    {D_Q : ℝ} (hDQ : 0 < D_Q) (hdist : ∀ y ∈ Q, ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖)
    {ι : Type*} (b : HilbertBasis ι ℂ FieldL2C) :
    Summable (fun i : ι =>
      ‖regionProj ℰᶜ hℰ.compl (smoothBandOp P.measurable P.bounds
        (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ∧
    (∑' i : ι, ‖regionProj ℰᶜ hℰ.compl (smoothBandOp P.measurable P.bounds
        (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
      (4 * π / 3) * C_P ^ 2 * (volume Q).toReal / D_Q ^ 3 := by
  have henn := tsum_norm_comp_smoothBand_proj_eq (regionProj ℰᶜ hℰ.compl) P hQ b
  have hpt : ∀ y ∈ Q, ∑ l : Fin 3, ‖regionProj ℰᶜ hℰ.compl (kernelColP P y l)‖ ^ 2 ≤
      (4 * π / 3) * C_P ^ 2 / D_Q ^ 3 := fun y hy => by
    have hnorm_l : ∀ l : Fin 3, ‖regionProj ℰᶜ hℰ.compl (kernelColP P y l)‖ ^ 2 =
        ∫ x in ℰᶜ, ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2 := fun l => by
      rw [PaperI.lp_norm_sq_eq_integral']
      have hae : (fun x : Vec3 => ‖(regionProj ℰᶜ hℰ.compl (kernelColP P y l) : Vec3 → Vec3C) x‖ ^ 2)
          =ᵐ[volume] ℰᶜ.indicator (fun x => ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) := by
        filter_upwards [regionProj_coeFn_ae ℰᶜ hℰ.compl (kernelColP P y l),
          kernelColP_coeFn_ae P y l] with x h1 h2
        rw [h1]
        by_cases hx : x ∈ ℰᶜ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, norm_sq_vecC]
          refine Finset.sum_congr rfl fun i _ => ?_
          change ‖(transverseSmoothKernelP P (x - y) i l : ℂ)‖ ^ 2 = _
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp [Set.indicator_of_notMem hx]
      rw [integral_congr_ae hae, integral_indicator hℰ.compl]
    have hint_l : ∀ l : Fin 3, IntegrableOn
        (fun x : Vec3 => ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) ℰᶜ volume := fun l => by
      refine ((Lp.memLp (regionProj ℰᶜ hℰ.compl (kernelColP P y l))).norm.integrable_sq).integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae (regionProj_coeFn_ae ℰᶜ hℰ.compl (kernelColP P y l)),
        ae_restrict_of_ae (kernelColP_coeFn_ae P y l), ae_restrict_mem hℰ.compl] with x h1 h2 hx
      rw [h1, Set.indicator_of_mem hx, h2, norm_sq_vecC]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(transverseSmoothKernelP P (x - y) i l : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_l, ← integral_finsetSum Finset.univ fun l _ => hint_l l]
    have hsub : ℰᶜ ⊆ (Metric.ball y D_Q)ᶜ := fun x hx => by
      simpa [Metric.mem_ball, dist_eq_norm] using hdist y hy x hx
    have hdom_shift : IntegrableOn (fun x : Vec3 => C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹)
        (Metric.ball y D_Q)ᶜ volume := by
      have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
      have hpre : (fun x : Vec3 => x - y) ⁻¹' (Metric.ball (0 : Vec3) D_Q)ᶜ =
          (Metric.ball y D_Q)ᶜ := by
        ext x; simp [Metric.mem_ball, dist_eq_norm]
      have hint0 := ((integral_compl_ball_inv_norm_six hDQ).1).const_mul (C_P ^ 2)
      rw [← hpre]
      exact (hmp.restrict_preimage measurableSet_ball.compl).integrable_comp_emb
        (Homeomorph.subRight y).measurableEmbedding |>.2 hint0
    have hpt_x : ∀ x ∈ ℰᶜ,
        ∑ l : Fin 3, ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2 ≤
          C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ := fun x hx => by
      have hd_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hDQ (hdist y hy x hx)
      have hsq : ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P (x - y) i j ^ 2 ≤
          C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hCP (x - y)) 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          div_pow, ← pow_mul] at h1
        exact h1
      rw [Finset.sum_comm]
      calc ∑ i : Fin 3, ∑ l : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2
          ≤ C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := hsq
        _ ≤ C_P ^ 2 / ‖x - y‖ ^ 6 :=
            div_le_div_of_nonneg_left (sq_nonneg C_P) (pow_pos hd_pos 6)
              (pow_le_pow_left₀ hd_pos.le (by linarith) 6)
        _ = C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ := div_eq_mul_inv _ _
    calc ∫ x in ℰᶜ, ∑ l : Fin 3, ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2
        ≤ ∫ x in ℰᶜ, C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ :=
          setIntegral_mono_on (integrable_finsetSum Finset.univ fun l _ => hint_l l)
            (hdom_shift.mono_set hsub) hℰ.compl hpt_x
      _ ≤ ∫ x in (Metric.ball y D_Q)ᶜ, C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ :=
          setIntegral_mono_set hdom_shift (ae_of_all _ fun _ => by positivity)
            (Eventually.of_forall hsub)
      _ = C_P ^ 2 * ∫ w in (Metric.ball (0 : Vec3) D_Q)ᶜ, (‖w‖ ^ 6)⁻¹ := by
          rw [integral_const_mul]
          congr 1
          have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
          have hpre : (fun x : Vec3 => x - y) ⁻¹' (Metric.ball (0 : Vec3) D_Q)ᶜ =
              (Metric.ball y D_Q)ᶜ := by
            ext x; simp [Metric.mem_ball, dist_eq_norm]
          rw [← hpre]
          exact hmp.setIntegral_preimage_emb (Homeomorph.subRight y).measurableEmbedding
            (fun w : Vec3 => (‖w‖ ^ 6)⁻¹) (Metric.ball (0 : Vec3) D_Q)ᶜ
      _ = (4 * π / 3) * C_P ^ 2 / D_Q ^ 3 := by
          rw [(integral_compl_ball_inv_norm_six hDQ).2]; ring
  have hbound_enn : ∑' i : ι, ENNReal.ofReal
      (‖regionProj ℰᶜ hℰ.compl (smoothBandOp P.measurable P.bounds
        (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
      ENNReal.ofReal ((4 * π / 3) * C_P ^ 2 * (volume Q).toReal / D_Q ^ 3) := by
    rw [henn]
    calc ∫⁻ y in Q, ENNReal.ofReal (∑ l : Fin 3, ‖regionProj ℰᶜ hℰ.compl (kernelColP P y l)‖ ^ 2)
        ≤ ∫⁻ _y in Q, ENNReal.ofReal ((4 * π / 3) * C_P ^ 2 / D_Q ^ 3) := by
          refine setLIntegral_mono' hQ fun y hy => ENNReal.ofReal_le_ofReal (hpt y hy)
      _ = ENNReal.ofReal ((4 * π / 3) * C_P ^ 2 / D_Q ^ 3) * volume Q := setLIntegral_const Q _
      _ = ENNReal.ofReal ((4 * π / 3) * C_P ^ 2 * (volume Q).toReal / D_Q ^ 3) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hQ_fin.ne]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hR_nn : 0 ≤ (4 * π / 3) * C_P ^ 2 * (volume Q).toReal / D_Q ^ 3 := by positivity
  have hsum : Summable (fun i : ι =>
      ‖regionProj ℰᶜ hℰ.compl (smoothBandOp P.measurable P.bounds
        (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _)
      (c := (4 * π / 3) * C_P ^ 2 * (volume Q).toReal / D_Q ^ 3) fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s,
        ‖regionProj ℰᶜ hℰ.compl (smoothBandOp P.measurable P.bounds
          (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
        ENNReal.ofReal ((4 * π / 3) * C_P ^ 2 * (volume Q).toReal / D_Q ^ 3) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact (ENNReal.sum_le_tsum s).trans hbound_enn
    exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 h1
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum] at hbound_enn
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 hbound_enn

/-! #### 3.4. Leray Remainder `R'`, Smooth Radial Curl Cutoff, and Boundary-Layer Bound -/

/-- Leray remainder operator `R' := Π_∞ 1_ℰ Π_∞ - P_σ` (`appB_cited.tex:66`). -/
def lerayRemainderOp (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) : FieldL2C →L[ℂ] FieldL2C :=
  transverseProjInf.comp ((regionProj ℰ hℰ).comp transverseProjInf) - lerayProj ℰ hℰ

lemma lerayRemainderOp_symmetric (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f g : FieldL2C) :
    ⟪lerayRemainderOp ℰ hℰ f, g⟫_ℂ = ⟪f, lerayRemainderOp ℰ hℰ g⟫_ℂ := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  have h1 : ⟪transverseProjInf (regionProj ℰ hℰ (transverseProjInf f)), g⟫_ℂ =
      ⟪f, transverseProjInf (regionProj ℰ hℰ (transverseProjInf g))⟫_ℂ := by
    rw [transverseProjInf_symmetric]
    have hreg : ⟪regionProj ℰ hℰ (transverseProjInf f), transverseProjInf g⟫_ℂ =
        ⟪transverseProjInf f, regionProj ℰ hℰ (transverseProjInf g)⟫_ℂ := by
      have ha := ContinuousLinearMap.adjoint_inner_right (regionProj ℰ hℰ)
        (transverseProjInf f) (transverseProjInf g)
      rw [regionProj_adjoint] at ha
      exact ha.symm
    rw [hreg, transverseProjInf_symmetric]
  simp only [lerayRemainderOp, sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, inner_sub_right, h1, lerayProj, projCLM_symmetric]

lemma lerayRemainderOp_isPositive (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    (lerayRemainderOp ℰ hℰ).IsPositive := by
  let _ : CompleteSpace (regionSubspace ℰ) := completeSpace_regionSubspace ℰ hℰ
  let _ : CompleteSpace (transverseSubspaceInf ⊓ regionSubspace ℰ : Submodule ℂ FieldL2C) :=
    completeSpace_leraySubspace ℰ hℰ
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨lerayRemainderOp_symmetric ℰ hℰ, fun f => ?_⟩
  have hsym := lerayRemainderOp_symmetric ℰ hℰ f f
  have him : (⟪lerayRemainderOp ℰ hℰ f, f⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪lerayRemainderOp ℰ hℰ f, f⟫_ℂ = ⟪lerayRemainderOp ℰ hℰ f, f⟫_ℂ := by
      rw [inner_conj_symm, hsym]
    exact Complex.conj_eq_iff_im.1 hconj
  have hre : 0 ≤ (⟪lerayRemainderOp ℰ hℰ f, f⟫_ℂ).re := by
    rw [hsym]
    have hs := proj_inf_le_sandwich transverseSubspaceInf (regionSubspace ℰ) f
    simp_rw [projCLM_transverseSubspaceInf_eq, projCLM_regionSubspace_eq ℰ hℰ] at hs
    have hsub : (⟪f, lerayRemainderOp ℰ hℰ f⟫_ℂ).re =
        (⟪f, transverseProjInf (regionProj ℰ hℰ (transverseProjInf f))⟫_ℂ).re -
          (⟪f, projCLM (transverseSubspaceInf ⊓ regionSubspace ℰ) f⟫_ℂ).re := by
      simp only [lerayRemainderOp, lerayProj, leraySubspace, sub_apply, ContinuousLinearMap.comp_apply,
        inner_sub_right, Complex.sub_re]
    rw [hsub]; linarith [hs.2.1]
  rw [RCLike.nonneg_iff, RCLike.re_to_complex, RCLike.im_to_complex]
  exact ⟨hre, him⟩

lemma norm_opSqrt_lerayRemainderOp_le (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) f‖ ≤ ‖f‖ := by
  let _ : CompleteSpace (regionSubspace ℰ) := completeSpace_regionSubspace ℰ hℰ
  let _ : CompleteSpace (transverseSubspaceInf ⊓ regionSubspace ℰ : Submodule ℂ FieldL2C) :=
    completeSpace_leraySubspace ℰ hℰ
  have hsq : ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [PaperI.norm_opSqrt_apply_sq (lerayRemainderOp_isPositive ℰ hℰ)]
    have hs := proj_inf_le_sandwich transverseSubspaceInf (regionSubspace ℰ) f
    simp_rw [projCLM_transverseSubspaceInf_eq, projCLM_regionSubspace_eq ℰ hℰ] at hs
    have hsub : (⟪f, lerayRemainderOp ℰ hℰ f⟫_ℂ).re =
        (⟪f, transverseProjInf (regionProj ℰ hℰ (transverseProjInf f))⟫_ℂ).re -
          (⟪f, projCLM (transverseSubspaceInf ⊓ regionSubspace ℰ) f⟫_ℂ).re := by
      simp only [lerayRemainderOp, lerayProj, leraySubspace, sub_apply, ContinuousLinearMap.comp_apply,
        inner_sub_right, Complex.sub_re]
    rw [hsub]; linarith [hs.1, hs.2.2.1, hs.2.2.2]
  nlinarith [norm_nonneg (PaperI.opSqrt (lerayRemainderOp ℰ hℰ) f), norm_nonneg f]

lemma opSqrt_lerayRemainderOp_transverseProjInf (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (transverseProjInf f) =
      PaperI.opSqrt (lerayRemainderOp ℰ hℰ) f := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  set u : FieldL2C := f - transverseProjInf f
  have hu_pi : transverseProjInf u = 0 := by
    dsimp only [u]; rw [map_sub, transverseProjInf_idempotent, sub_self]
  have hu_orth : u ∈ (leraySubspace ℰ)ᗮ := by
    intro y hy
    have hy_pi : transverseProjInf y = y := mem_transverseSubspaceInf_iff.1 hy.1
    rw [← hy_pi, transverseProjInf_symmetric, hu_pi, inner_zero_right]
  have hu_leray : lerayProj ℰ hℰ u = 0 :=
    projCLM_eq_of_mem_of_sub_mem_orthogonal (leraySubspace ℰ).zero_mem (by simpa using hu_orth)
  have hRu : lerayRemainderOp ℰ hℰ u = 0 := by
    simp only [lerayRemainderOp, sub_apply, ContinuousLinearMap.comp_apply, hu_pi, map_zero,
      hu_leray, sub_self]
  have hsq : ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) u‖ ^ 2 = 0 := by
    rw [PaperI.norm_opSqrt_apply_sq (lerayRemainderOp_isPositive ℰ hℰ), hRu, inner_zero_right,
      Complex.zero_re]
  have hzero : PaperI.opSqrt (lerayRemainderOp ℰ hℰ) u = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  dsimp only [u] at hzero
  rw [map_sub] at hzero
  exact (sub_eq_zero.1 hzero).symm

/-- Distance upper bound for the Leray remainder (`appB_cited.tex:74`):
for every `φ ∈ transverseSubspaceInf` and `ψ ∈ leraySubspace ℰ`,
`‖R'^{1/2} φ‖² ≤ ‖1_ℰ φ - ψ‖²`. -/
lemma norm_sq_opSqrt_lerayRemainderOp_le_dist {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ)
    {φ ψ : FieldL2C} (hφ : φ ∈ transverseSubspaceInf) (hψ : ψ ∈ leraySubspace ℰ) :
    ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) φ‖ ^ 2 ≤ ‖regionProj ℰ hℰ φ - ψ‖ ^ 2 := by
  let _ : CompleteSpace (regionSubspace ℰ) := completeSpace_regionSubspace ℰ hℰ
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  have hφ_pi : transverseProjInf φ = φ := mem_transverseSubspaceInf_iff.1 hφ
  have hP_reg : projCLM (leraySubspace ℰ) (regionProj ℰ hℰ φ) = projCLM (leraySubspace ℰ) φ := by
    have hdiff : φ - regionProj ℰ hℰ φ ∈ (leraySubspace ℰ)ᗮ := by
      have hsub := projCLM_sub_mem_orthogonal (regionSubspace ℰ) φ
      rw [projCLM_regionSubspace_eq ℰ hℰ] at hsub
      intro y hy; exact hsub y hy.2
    have hzero : projCLM (leraySubspace ℰ) (φ - regionProj ℰ hℰ φ) = 0 :=
      projCLM_eq_of_mem_of_sub_mem_orthogonal (leraySubspace ℰ).zero_mem (by simpa using hdiff)
    rw [map_sub] at hzero
    exact (sub_eq_zero.1 hzero).symm
  have h1 : (⟪φ, transverseProjInf (regionProj ℰ hℰ (transverseProjInf φ))⟫_ℂ).re =
      ‖regionProj ℰ hℰ φ‖ ^ 2 := by
    rw [hφ_pi, ← transverseProjInf_symmetric, hφ_pi, ← projCLM_regionSubspace_eq ℰ hℰ,
      projCLM_inner_self, Complex.ofReal_re]
  have h2 : (⟪φ, lerayProj ℰ hℰ φ⟫_ℂ).re = ‖projCLM (leraySubspace ℰ) (regionProj ℰ hℰ φ)‖ ^ 2 := by
    change (⟪φ, projCLM (leraySubspace ℰ) φ⟫_ℂ).re = _
    rw [projCLM_inner_self, Complex.ofReal_re, hP_reg]
  set u : FieldL2C := regionProj ℰ hℰ φ
  set Pu : FieldL2C := projCLM (leraySubspace ℰ) u
  have hpyth1 : ‖u‖ ^ 2 - ‖Pu‖ ^ 2 = ‖u - Pu‖ ^ 2 := by
    have horth : ⟪Pu, u - Pu⟫_ℂ = 0 :=
      projCLM_sub_mem_orthogonal (leraySubspace ℰ) u Pu (projCLM_mem (leraySubspace ℰ) u)
    have hsplit : u = Pu + (u - Pu) := by abel
    have hnorm : ‖u‖ ^ 2 = ‖Pu‖ ^ 2 + ‖u - Pu‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq (𝕜 := ℂ), horth]; simp
    linarith
  have hpyth2 : ‖u - ψ‖ ^ 2 = ‖u - Pu‖ ^ 2 + ‖Pu - ψ‖ ^ 2 := by
    have hmem : Pu - ψ ∈ leraySubspace ℰ :=
      (leraySubspace ℰ).sub_mem (projCLM_mem (leraySubspace ℰ) u) hψ
    have horth : ⟪u - Pu, Pu - ψ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, projCLM_sub_mem_orthogonal (leraySubspace ℰ) u (Pu - ψ) hmem, map_zero]
    have hsplit : u - ψ = (u - Pu) + (Pu - ψ) := by abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth]; simp
  rw [PaperI.norm_opSqrt_apply_sq (lerayRemainderOp_isPositive ℰ hℰ)]
  have hR_eq : (⟪φ, lerayRemainderOp ℰ hℰ φ⟫_ℂ).re =
      (⟪φ, transverseProjInf (regionProj ℰ hℰ (transverseProjInf φ))⟫_ℂ).re -
        (⟪φ, lerayProj ℰ hℰ φ⟫_ℂ).re := by
    simp only [lerayRemainderOp, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
      Complex.sub_re]
  rw [hR_eq, h1, h2]
  change ‖u‖ ^ 2 - ‖Pu‖ ^ 2 ≤ ‖u - ψ‖ ^ 2
  rw [hpyth1, hpyth2]
  nlinarith [sq_nonneg ‖Pu - ψ‖]

/-- Smooth radial bump cutoff `χ₀(t) := 1 - smoothTransition (2 t - 1)` (`1` on `(-∞, 1/2]`,
`0` on `[1, ∞)`). -/
private def cutoffChi0 (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * t - 1)

private lemma contDiff_cutoffChi0 : ContDiff ℝ ∞ cutoffChi0 := by
  unfold cutoffChi0
  exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma cutoffChi0_bounds (t : ℝ) : 0 ≤ cutoffChi0 t ∧ cutoffChi0 t ≤ 1 := by
  unfold cutoffChi0
  exact ⟨by linarith [Real.smoothTransition.le_one (2 * t - 1)],
    by linarith [Real.smoothTransition.nonneg (2 * t - 1)]⟩

private lemma cutoffChi0_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : cutoffChi0 t = 1 := by
  unfold cutoffChi0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma cutoffChi0_eq_zero {t : ℝ} (ht : 1 ≤ t) : cutoffChi0 t = 0 := by
  unfold cutoffChi0
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma deriv_cutoffChi0_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    deriv cutoffChi0 t = 0 := by
  have hlt_zero : ∀ s < 1 / 2, deriv cutoffChi0 s = 0 := fun s hs => by
    have hev : cutoffChi0 =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
      exact cutoffChi0_eq_one hu.le
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact hlt_zero t hlt
  · have hcont : Continuous (deriv cutoffChi0) := contDiff_cutoffChi0.continuous_deriv (by simp)
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1
    have hval : Tendsto (fun n : ℕ => deriv cutoffChi0 ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (deriv cutoffChi0 (1 / 2))) := (hcont.tendsto _).comp htend
    have h0 : ∀ n : ℕ, deriv cutoffChi0 ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹) = 0 := fun n =>
      hlt_zero _ (by have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos n)); linarith)
    exact tendsto_nhds_unique hval (by simp_rw [h0]; exact tendsto_const_nhds)

private lemma deriv_cutoffChi0_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) :
    deriv cutoffChi0 t = 0 := by
  have hgt_zero : ∀ s > 1, deriv cutoffChi0 s = 0 := fun s hs => by
    have hev : cutoffChi0 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
      exact cutoffChi0_eq_zero hu.le
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le ht with hgt | rfl
  · exact hgt_zero t hgt
  · have hcont : Continuous (deriv cutoffChi0) := contDiff_cutoffChi0.continuous_deriv (by simp)
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    have hval : Tendsto (fun n : ℕ => deriv cutoffChi0 ((1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (deriv cutoffChi0 1)) := (hcont.tendsto _).comp htend
    have h0 : ∀ n : ℕ, deriv cutoffChi0 ((1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹) = 0 := fun n =>
      hgt_zero _ (by have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos n)); linarith)
    exact tendsto_nhds_unique hval (by simp_rw [h0]; exact tendsto_const_nhds)

private lemma exists_deriv_cutoffChi0_bound :
    ∃ M_chi : ℝ, 0 ≤ M_chi ∧ ∀ t : ℝ, |deriv cutoffChi0 t| ≤ M_chi := by
  have hcont : Continuous (fun t : ℝ => |deriv cutoffChi0 t|) :=
    (contDiff_cutoffChi0.continuous_deriv (by simp)).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : (Set.Icc (1 / 2 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨|deriv cutoffChi0 t_max|, abs_nonneg _, fun t => ?_⟩
  by_cases h1 : t ≤ 1 / 2
  · rw [deriv_cutoffChi0_eq_zero_of_le h1, abs_zero]; exact abs_nonneg _
  · by_cases h2 : 1 ≤ t
    · rw [deriv_cutoffChi0_eq_zero_of_ge h2, abs_zero]; exact abs_nonneg _
    · exact ht_max ⟨le_of_not_ge h1, le_of_not_ge h2⟩

/-- Smooth radial spatial cutoff `χ(x) := χ₀(‖x - y‖ / d)` (`appB_cited.tex:78`). -/
private def radialCutoff (y : Vec3) (d : ℝ) (x : Vec3) : ℝ :=
  cutoffChi0 (‖x - y‖ / d)

/-- Exact gradient `∇χ(x)` of the smooth radial cutoff `radialCutoff y d`. -/
private def gradRadialCutoff (y : Vec3) (d : ℝ) (x : Vec3) : Vec3 :=
  if x = y then 0 else (deriv cutoffChi0 (‖x - y‖ / d) / (d * ‖x - y‖)) • (x - y)

private lemma hasFDerivAt_radialCutoff (y : Vec3) {d : ℝ} (hd : 0 < d) (x : Vec3) :
    HasFDerivAt (radialCutoff y d) (innerSL ℝ (gradRadialCutoff y d x)) x := by
  by_cases hball : ‖x - y‖ < d / 2
  · have hopen : IsOpen {z : Vec3 | ‖z - y‖ < d / 2} :=
      isOpen_lt (continuous_id.sub (continuous_const (y := y))).norm continuous_const
    have hev : radialCutoff y d =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hball] with z hz
      exact cutoffChi0_eq_one ((div_le_iff₀ hd).2 (by linarith))
    have hgrad0 : gradRadialCutoff y d x = 0 := by
      unfold gradRadialCutoff
      split_ifs
      · rfl
      · rw [deriv_cutoffChi0_eq_zero_of_le ((div_le_iff₀ hd).2 (by linarith)), zero_div, zero_smul]
    rw [hgrad0, map_zero]
    exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev
  · push Not at hball
    have hpos : 0 < ‖x - y‖ := by linarith
    have hxy : x ≠ y := fun h => by subst h; simp at hpos
    have hsq : HasFDerivAt (fun z : Vec3 => ‖z - y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - y)) x := by
      have hsub : HasFDerivAt (fun z : Vec3 => z - y) (ContinuousLinearMap.id ℝ Vec3) x :=
        (hasFDerivAt_id x).sub_const y
      have h1 := hsub.norm_sq
      have hL : (2 : ℕ) • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ Vec3) =
          (2 : ℝ) • innerSL ℝ (x - y) := by
        ext v; simp [two_smul]
      rwa [hL] at h1
    have hnorm : HasFDerivAt (fun z : Vec3 => ‖z - y‖)
        ((‖x - y‖)⁻¹ • innerSL ℝ (x - y)) x := by
      have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x hsq
      have hfn : (Real.sqrt ∘ fun z : Vec3 => ‖z - y‖ ^ 2) = fun z => ‖z - y‖ := by
        ext z; exact Real.sqrt_sq (norm_nonneg _)
      rw [hfn, Real.sqrt_sq hpos.le] at hs
      have hL : (1 / (2 * ‖x - y‖)) • ((2 : ℝ) • innerSL ℝ (x - y)) =
          (‖x - y‖)⁻¹ • innerSL ℝ (x - y) := by
        ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        field_simp [hpos.ne']
      rwa [hL] at hs
    have hdiv : HasFDerivAt (fun z : Vec3 => ‖z - y‖ / d)
        ((d * ‖x - y‖)⁻¹ • innerSL ℝ (x - y)) x := by
      have h1 := hnorm.const_mul d⁻¹
      have hfn : (fun z : Vec3 => d⁻¹ * ‖z - y‖) = fun z => ‖z - y‖ / d := by
        ext z; rw [div_eq_inv_mul]
      rw [hfn] at h1
      have hL : d⁻¹ • ((‖x - y‖)⁻¹ • innerSL ℝ (x - y)) =
          (d * ‖x - y‖)⁻¹ • innerSL ℝ (x - y) := by
        ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        field_simp [hd.ne', hpos.ne']
      rwa [hL] at h1
    have hchi : HasDerivAt cutoffChi0 (deriv cutoffChi0 (‖x - y‖ / d)) (‖x - y‖ / d) :=
      (contDiff_cutoffChi0.differentiable (by simp) _).hasDerivAt
    have hcomp := hchi.comp_hasFDerivAt x hdiv
    have hL : deriv cutoffChi0 (‖x - y‖ / d) • ((d * ‖x - y‖)⁻¹ • innerSL ℝ (x - y)) =
        innerSL ℝ (gradRadialCutoff y d x) := by
      unfold gradRadialCutoff
      simp only [hxy, ↓reduceIte, map_smul]
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rwa [hL] at hcomp

private lemma continuous_gradRadialCutoff (y : Vec3) {d : ℝ} (hd : 0 < d) :
    Continuous (gradRadialCutoff y d) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hball : ‖x - y‖ < d / 2
  · have hopen : IsOpen {z : Vec3 | ‖z - y‖ < d / 2} :=
      isOpen_lt (continuous_id.sub (continuous_const (y := y))).norm continuous_const
    have hev : gradRadialCutoff y d =ᶠ[𝓝 x] fun _ => (0 : Vec3) := by
      filter_upwards [hopen.mem_nhds hball] with z hz
      unfold gradRadialCutoff
      split_ifs
      · rfl
      · rw [deriv_cutoffChi0_eq_zero_of_le ((div_le_iff₀ hd).2 (by linarith)), zero_div, zero_smul]
    exact continuousAt_const.congr hev.symm
  · push Not at hball
    have hpos : 0 < ‖x - y‖ := by linarith
    have hxy : x ≠ y := fun h => by subst h; simp at hpos
    have hev : gradRadialCutoff y d =ᶠ[𝓝 x]
        fun z => (deriv cutoffChi0 (‖z - y‖ / d) / (d * ‖z - y‖)) • (z - y) := by
      filter_upwards [isOpen_ne.mem_nhds hxy] with z hz
      unfold gradRadialCutoff; simp [hz]
    have hcont : ContinuousAt
        (fun z : Vec3 => (deriv cutoffChi0 (‖z - y‖ / d) / (d * ‖z - y‖)) • (z - y)) x := by
      have hcd : Continuous (deriv cutoffChi0) := contDiff_cutoffChi0.continuous_deriv (by simp)
      have hsub_cont : Continuous (fun z : Vec3 => z - y) :=
        continuous_id.sub (continuous_const (y := y))
      have hsc_cont : ContinuousAt (fun z : Vec3 => deriv cutoffChi0 (‖z - y‖ / d) / (d * ‖z - y‖)) x :=
        ContinuousAt.div (hcd.comp (hsub_cont.norm.div_const d)).continuousAt
          (continuous_const.mul hsub_cont.norm).continuousAt (mul_ne_zero hd.ne' hpos.ne')
      exact hsc_cont.smul hsub_cont.continuousAt
    exact hcont.congr hev.symm

/-- Real vector field curl `curl3 b x`. -/
private def curl3 (b : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  let dp (r j : Fin 3) : ℝ := fderiv ℝ (fun z : Vec3 => b z r) x (stdBasis j)
  WithLp.toLp 2 ![dp 2 1 - dp 1 2, dp 0 2 - dp 2 0, dp 1 0 - dp 0 1]

private lemma differentiableAt_vectorPotKernelP_coord (P : RadialBandProfile) (l r : Fin 3) (w : Vec3) :
    DifferentiableAt ℝ (fun z : Vec3 => vectorPotKernelP P l z r) w := by
  unfold vectorPotKernelP
  fin_cases r
  · exact (((hasFDerivAt_gradNewtonKernelP_coord P w 1).mul_const (stdBasis l 2)).sub
      ((hasFDerivAt_gradNewtonKernelP_coord P w 2).mul_const (stdBasis l 1))).differentiableAt
  · exact (((hasFDerivAt_gradNewtonKernelP_coord P w 2).mul_const (stdBasis l 0)).sub
      ((hasFDerivAt_gradNewtonKernelP_coord P w 0).mul_const (stdBasis l 2))).differentiableAt
  · exact (((hasFDerivAt_gradNewtonKernelP_coord P w 0).mul_const (stdBasis l 1)).sub
      ((hasFDerivAt_gradNewtonKernelP_coord P w 1).mul_const (stdBasis l 0))).differentiableAt

private lemma fderiv_cutoff_vectorPot_coord (P : RadialBandProfile) (l r j : Fin 3)
    (y : Vec3) {d : ℝ} (hd : 0 < d) (x : Vec3) :
    fderiv ℝ (fun z : Vec3 => (radialCutoff y d z • vectorPotKernelP P l (z - y)) r) x (stdBasis j) =
      gradRadialCutoff y d x j * vectorPotKernelP P l (x - y) r +
        radialCutoff y d x *
          fderiv ℝ (fun w : Vec3 => vectorPotKernelP P l w r) (x - y) (stdBasis j) := by
  have hda : HasFDerivAt (fun w : Vec3 => vectorPotKernelP P l w r)
      (fderiv ℝ (fun w : Vec3 => vectorPotKernelP P l w r) (x - y)) (x - y) :=
    (differentiableAt_vectorPotKernelP_coord P l r (x - y)).hasFDerivAt
  have hshift : HasFDerivAt (fun z : Vec3 => vectorPotKernelP P l (z - y) r)
      ((fderiv ℝ (fun w : Vec3 => vectorPotKernelP P l w r) (x - y)).comp
        (ContinuousLinearMap.id ℝ Vec3)) x := by
    have h1 := hda.comp x ((hasFDerivAt_id x).sub_const y)
    exact h1
  have hmul := (hasFDerivAt_radialCutoff y hd x).mul hshift
  have hfun : (fun z : Vec3 => (radialCutoff y d z • vectorPotKernelP P l (z - y)) r) =
      radialCutoff y d * fun z => vectorPotKernelP P l (z - y) r := rfl
  rw [hfun, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_stdBasis_right, smul_eq_mul]
  ring

private lemma curl3_cutoff_vectorPotKernelP (P : RadialBandProfile) (l : Fin 3)
    (y : Vec3) {d : ℝ} (hd : 0 < d) (x : Vec3) :
    curl3 (fun z => radialCutoff y d z • vectorPotKernelP P l (z - y)) x =
      radialCutoff y d x • WithLp.toLp 2 (fun i : Fin 3 => transverseSmoothKernelP P (x - y) i l) +
        cross3 (gradRadialCutoff y d x) (vectorPotKernelP P l (x - y)) := by
  have hcurl := curl_vectorPotKernelP_eq P (x - y) l
  ext i
  fin_cases i
  · change fderiv ℝ (fun z => (radialCutoff y d z • vectorPotKernelP P l (z - y)) 2) x (stdBasis 1) -
        fderiv ℝ (fun z => (radialCutoff y d z • vectorPotKernelP P l (z - y)) 1) x (stdBasis 2) = _
    rw [fderiv_cutoff_vectorPot_coord P l 2 1 y hd x, fderiv_cutoff_vectorPot_coord P l 1 2 y hd x]
    change _ = radialCutoff y d x * transverseSmoothKernelP P (x - y) 0 l +
      (gradRadialCutoff y d x 1 * vectorPotKernelP P l (x - y) 2 -
        gradRadialCutoff y d x 2 * vectorPotKernelP P l (x - y) 1)
    rw [← hcurl.1]; ring
  · change fderiv ℝ (fun z => (radialCutoff y d z • vectorPotKernelP P l (z - y)) 0) x (stdBasis 2) -
        fderiv ℝ (fun z => (radialCutoff y d z • vectorPotKernelP P l (z - y)) 2) x (stdBasis 0) = _
    rw [fderiv_cutoff_vectorPot_coord P l 0 2 y hd x, fderiv_cutoff_vectorPot_coord P l 2 0 y hd x]
    change _ = radialCutoff y d x * transverseSmoothKernelP P (x - y) 1 l +
      (gradRadialCutoff y d x 2 * vectorPotKernelP P l (x - y) 0 -
        gradRadialCutoff y d x 0 * vectorPotKernelP P l (x - y) 2)
    rw [← hcurl.2.1]; ring
  · change fderiv ℝ (fun z => (radialCutoff y d z • vectorPotKernelP P l (z - y)) 1) x (stdBasis 0) -
        fderiv ℝ (fun z => (radialCutoff y d z • vectorPotKernelP P l (z - y)) 0) x (stdBasis 1) = _
    rw [fderiv_cutoff_vectorPot_coord P l 1 0 y hd x, fderiv_cutoff_vectorPot_coord P l 0 1 y hd x]
    change _ = radialCutoff y d x * transverseSmoothKernelP P (x - y) 2 l +
      (gradRadialCutoff y d x 0 * vectorPotKernelP P l (x - y) 1 -
        gradRadialCutoff y d x 1 * vectorPotKernelP P l (x - y) 0)
    rw [← hcurl.2.2]; ring

private lemma continuous_fderiv_vectorPotKernelP_coord (P : RadialBandProfile) (l r j : Fin 3) :
    Continuous (fun w : Vec3 => fderiv ℝ (fun z : Vec3 => vectorPotKernelP P l z r) w (stdBasis j)) := by
  have hform : ∀ w : Vec3,
      fderiv ℝ (fun z : Vec3 => vectorPotKernelP P l z r) w (stdBasis j) =
        cross3 (WithLp.toLp 2 fun q => hessNewtonKernelP P w q j) (stdBasis l) r := fun w => by
    unfold vectorPotKernelP
    fin_cases r
    · have hfd := ((hasFDerivAt_gradNewtonKernelP_coord P w 1).mul_const (stdBasis l 2)).sub
        ((hasFDerivAt_gradNewtonKernelP_coord P w 2).mul_const (stdBasis l 1))
      have hfn : (fun z : Vec3 => cross3 (gradNewtonKernelP P z) (stdBasis l) 0) =
          (fun z => gradNewtonKernelP P z 1 * stdBasis l 2) -
          (fun z => gradNewtonKernelP P z 2 * stdBasis l 1) := by ext z; simp [cross3_apply_zero]
      change fderiv ℝ (fun z => cross3 (gradNewtonKernelP P z) (stdBasis l) 0) w (stdBasis j) = _
      rw [hfn, hfd.fderiv]
      simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      simp [EuclideanSpace.proj, cross3, stdBasis_apply]
    · have hfd := ((hasFDerivAt_gradNewtonKernelP_coord P w 2).mul_const (stdBasis l 0)).sub
        ((hasFDerivAt_gradNewtonKernelP_coord P w 0).mul_const (stdBasis l 2))
      have hfn : (fun z : Vec3 => cross3 (gradNewtonKernelP P z) (stdBasis l) 1) =
          (fun z => gradNewtonKernelP P z 2 * stdBasis l 0) -
          (fun z => gradNewtonKernelP P z 0 * stdBasis l 2) := by ext z; simp [cross3_apply_one]
      change fderiv ℝ (fun z => cross3 (gradNewtonKernelP P z) (stdBasis l) 1) w (stdBasis j) = _
      rw [hfn, hfd.fderiv]
      simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      simp [EuclideanSpace.proj, cross3, stdBasis_apply]
    · have hfd := ((hasFDerivAt_gradNewtonKernelP_coord P w 0).mul_const (stdBasis l 1)).sub
        ((hasFDerivAt_gradNewtonKernelP_coord P w 1).mul_const (stdBasis l 0))
      have hfn : (fun z : Vec3 => cross3 (gradNewtonKernelP P z) (stdBasis l) 2) =
          (fun z => gradNewtonKernelP P z 0 * stdBasis l 1) -
          (fun z => gradNewtonKernelP P z 1 * stdBasis l 0) := by ext z; simp [cross3_apply_two]
      change fderiv ℝ (fun z => cross3 (gradNewtonKernelP P z) (stdBasis l) 2) w (stdBasis j) = _
      rw [hfn, hfd.fderiv]
      simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      simp [EuclideanSpace.proj, cross3, stdBasis_apply]
  simp_rw [hform]
  fin_cases r
  · exact ((continuous_hessNewtonKernelP P 1 j).mul continuous_const).sub
      ((continuous_hessNewtonKernelP P 2 j).mul continuous_const)
  · exact ((continuous_hessNewtonKernelP P 2 j).mul continuous_const).sub
      ((continuous_hessNewtonKernelP P 0 j).mul continuous_const)
  · exact ((continuous_hessNewtonKernelP P 0 j).mul continuous_const).sub
      ((continuous_hessNewtonKernelP P 1 j).mul continuous_const)

private lemma continuous_vectorPotKernelP_shift (P : RadialBandProfile) (l : Fin 3) (y : Vec3) :
    Continuous (fun z : Vec3 => vectorPotKernelP P l (z - y)) := by
  have hg : Continuous (fun z : Vec3 => gradNewtonKernelP P (z - y)) :=
    (continuous_gradNewtonKernelP P).comp (continuous_id.sub (continuous_const (y := y)))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun r => ?_)
  fin_cases r
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp hg).mul continuous_const).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp hg).mul continuous_const)
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp hg).mul continuous_const).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hg).mul continuous_const)
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hg).mul continuous_const).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp hg).mul continuous_const)

private lemma continuous_cross3_gradCutoff_vectorPot (P : RadialBandProfile) (l : Fin 3)
    (y : Vec3) {d : ℝ} (hd : 0 < d) :
    Continuous (fun x : Vec3 => cross3 (gradRadialCutoff y d x) (vectorPotKernelP P l (x - y))) := by
  have hg := continuous_gradRadialCutoff y hd
  have ha := continuous_vectorPotKernelP_shift P l y
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun r => ?_)
  fin_cases r
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp ha)).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp ha))
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp ha)).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp ha))
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp ha)).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp ha))

private lemma continuous_transverseSmoothKernelP (P : RadialBandProfile) (i l : Fin 3) :
    Continuous (fun w : Vec3 => transverseSmoothKernelP P w i l) := by
  have hbd_mat : ∀ k : Vec3, |transverseProjMat k i l| ≤ 1 := fun k => by
    unfold transverseProjMat
    split_ifs with hk hil
    · norm_num
    · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
      have hki : k i ^ 2 ≤ ‖k‖ ^ 2 := by
        have := PiLp.norm_apply_le k i; rw [Real.norm_eq_abs] at this
        nlinarith [sq_abs (k i), abs_nonneg (k i)]
      subst hil
      rw [abs_le]; constructor
      · have : k i * k i / ‖k‖ ^ 2 ≤ 1 := (div_le_one hpos).2 (by nlinarith)
        linarith
      · have : 0 ≤ k i * k i / ‖k‖ ^ 2 := div_nonneg (by nlinarith) hpos.le
        linarith
    · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hk)
      have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
      have hkl : |k l| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k l
      rw [zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
      nlinarith [abs_nonneg (k i), abs_nonneg (k l)]
  have hm_mat : Measurable (fun k : Vec3 => transverseProjMat k i l) := by
    unfold transverseProjMat
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable).div (continuous_norm.pow 2).measurable)
  unfold transverseSmoothKernelP
  refine continuous_const.mul ?_
  refine continuous_of_dominated
    (bound := fun _ : Vec3 => (1 : ℝ)) ?_ ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
  · intro w
    exact (((P.measurable.comp continuous_norm.measurable).mul hm_mat).mul
      (Real.continuous_cos.measurable.comp (continuous_id.inner continuous_const).measurable)).aestronglyMeasurable
  · intro w
    refine ae_of_all _ fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (P.bounds ‖k‖).1]
    exact mul_le_one_of_le_one (mul_nonneg (P.bounds ‖k‖).1 (abs_nonneg _))
      (mul_le_one_of_le_one (P.bounds ‖k‖).1 (P.bounds ‖k‖).2 (abs_nonneg _) (hbd_mat k))
      (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact ae_of_all _ fun k =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.inner continuous_id))

/-- **Smooth curl-cutoff divergence-free test field `ψ = curl(χ a_{y,l}) ∈ L²_σ(ℰ)` (`appB_cited.tex:78`)**:
given `Metric.ball y d ⊆ ℰ` (`d > 0`), `ψ` belongs to `leraySubspace ℰ` and agrees a.e. with
`χ K_P(· - y) e_l + ∇χ × a_{P, l}(· - y)`. -/
private lemma exists_curl_cutoff_mem_leraySubspace (P : RadialBandProfile) (l : Fin 3)
    {ℰ : Set Vec3} {y : Vec3} {d : ℝ} (hd : 0 < d)
    (hball_sub : ∀ x ∈ ℰᶜ, d ≤ ‖x - y‖) :
    ∃ ψ : FieldL2C, ψ ∈ leraySubspace ℰ ∧
      (ψ : Vec3 → Vec3C) =ᵐ[volume] fun x =>
        vecToComplex 3
          (radialCutoff y d x • WithLp.toLp 2 (fun i : Fin 3 => transverseSmoothKernelP P (x - y) i l) +
            cross3 (gradRadialCutoff y d x) (vectorPotKernelP P l (x - y))) := by
  let b : Vec3 → Vec3 := fun z => radialCutoff y d z • vectorPotKernelP P l (z - y)
  let ψ_fn : Vec3 → Vec3C := fun x => vecToComplex 3 (curl3 b x)
  have hψ_eq : ∀ x : Vec3, ψ_fn x = vecToComplex 3
      (radialCutoff y d x • WithLp.toLp 2 (fun i : Fin 3 => transverseSmoothKernelP P (x - y) i l) +
        cross3 (gradRadialCutoff y d x) (vectorPotKernelP P l (x - y))) := fun x => by
    dsimp only [ψ_fn, b]; rw [curl3_cutoff_vectorPotKernelP P l y hd x]
  have hcont_chi : Continuous (radialCutoff y d) :=
    contDiff_cutoffChi0.continuous.comp
      (((continuous_id.sub (continuous_const (y := y))).norm).div_const d)
  have hcont_a : Continuous (fun z : Vec3 => vectorPotKernelP P l (z - y)) :=
    continuous_vectorPotKernelP_shift P l y
  have hcont_b : Continuous b := hcont_chi.smul hcont_a
  have hcont_ψ : Continuous ψ_fn := by
    have hfun : ψ_fn = fun x => vecToComplex 3
        (radialCutoff y d x • WithLp.toLp 2 (fun i : Fin 3 => transverseSmoothKernelP P (x - y) i l) +
          cross3 (gradRadialCutoff y d x) (vectorPotKernelP P l (x - y))) := funext hψ_eq
    rw [hfun]
    have hK_cont : Continuous (fun x : Vec3 =>
        WithLp.toLp 2 (fun i : Fin 3 => transverseSmoothKernelP P (x - y) i l)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i =>
        (continuous_transverseSmoothKernelP P i l).comp (continuous_id.sub (continuous_const (y := y))))
    exact (vecToComplex 3).continuous.comp
      ((hcont_chi.smul hK_cont).add (continuous_cross3_gradCutoff_vectorPot P l y hd))
  have hvanish_out : ∀ x : Vec3, d ≤ ‖x - y‖ →
      radialCutoff y d x = 0 ∧ gradRadialCutoff y d x = 0 := fun x hx => by
    have hge1 : 1 ≤ ‖x - y‖ / d := (one_le_div hd).2 hx
    refine ⟨cutoffChi0_eq_zero hge1, ?_⟩
    unfold gradRadialCutoff
    split_ifs
    · rfl
    · rw [deriv_cutoffChi0_eq_zero_of_ge hge1, zero_div, zero_smul]
  have hb_supp : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y d) fun x hx => ?_
    by_contra hnot
    have hgt : d < ‖x - y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
    exact hx (by simp [b, (hvanish_out x hgt.le).1])
  have hψ_supp : HasCompactSupport ψ_fn := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y d) fun x hx => ?_
    by_contra hnot
    have hgt : d < ‖x - y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
    have hv := hvanish_out x hgt.le
    apply hx
    rw [hψ_eq x, hv.1, hv.2, zero_smul, zero_add]
    have hc0 : cross3 0 (vectorPotKernelP P l (x - y)) = 0 := by
      ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    rw [hc0, map_zero]
  have hψ_L1 : Integrable ψ_fn volume := hcont_ψ.integrable_of_hasCompactSupport hψ_supp
  have hψ_L2 : MemLp ψ_fn 2 volume := hcont_ψ.memLp_of_hasCompactSupport hψ_supp
  let ψ : FieldL2C := hψ_L2.toLp ψ_fn
  have hψ_ae : (ψ : Vec3 → Vec3C) =ᵐ[volume] ψ_fn := hψ_L2.coeFn_toLp
  have hψ_reg : ψ ∈ regionSubspace ℰ := by
    filter_upwards [hψ_ae] with x hx hnotE
    rw [hx, hψ_eq x]
    have hv := hvanish_out x (hball_sub x hnotE)
    rw [hv.1, hv.2, zero_smul, zero_add]
    have hc0 : cross3 0 (vectorPotKernelP P l (x - y)) = 0 := by
      ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    rw [hc0, map_zero]
  have hcont_dbr : ∀ r j : Fin 3, Continuous (fun x : Vec3 =>
      (fderiv ℝ (fun z => b z r) x (stdBasis j) : ℂ)) := fun r j => by
    have hrule : (fun x : Vec3 => (fderiv ℝ (fun z => b z r) x (stdBasis j) : ℂ)) =
        fun x => ((gradRadialCutoff y d x j * vectorPotKernelP P l (x - y) r +
          radialCutoff y d x *
            fderiv ℝ (fun w => vectorPotKernelP P l w r) (x - y) (stdBasis j) : ℝ) : ℂ) := by
      ext x; exact congrArg Complex.ofReal (fderiv_cutoff_vectorPot_coord P l r j y hd x)
    rw [hrule]
    exact Complex.continuous_ofReal.comp
      ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp (continuous_gradRadialCutoff y hd)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r).comp hcont_a)).add
        (hcont_chi.mul ((continuous_fderiv_vectorPotKernelP_coord P l r j).comp
          (continuous_id.sub (continuous_const (y := y))))))
  have hsupp_dbr : ∀ r j : Fin 3, HasCompactSupport (fun x : Vec3 =>
      (fderiv ℝ (fun z => b z r) x (stdBasis j) : ℂ)) := fun r j =>
    (HasCompactSupport.comp_left (g := fun L : Vec3 →L[ℝ] ℝ => L (stdBasis j))
      ((hb_supp.comp_left (g := fun v : Vec3 => v r) (by simp)).fderiv (𝕜 := ℝ)) (by simp)).comp_left
      Complex.ofReal_zero
  have hψ_div : ψ ∈ transverseSubspaceInf := by
    rw [mem_transverseSubspaceInf_iff]
    apply vecPhysFourierₗᵢ.injective
    have hLHS : vecPhysFourierₗᵢ (transverseProjInf ψ) = momTransverseProjInf (vecPhysFourierₗᵢ ψ) := by
      simp only [transverseProjInf, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hLHS]
    apply Lp.ext
    have hfhat : (vecPhysFourierₗᵢ ψ : Vec3 → Vec3C) =ᵐ[volume]
        fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) • PaperI.vec3PhysFourierInt ψ_fn k) := by
      rw [vecPhysFourierₗᵢ_eq_vec3PhysFourierₗᵢ]
      exact PaperI.vec3PhysFourierₗᵢ_eq_int_ae hψ_L1 hψ_L2
    have hae0 : ∀ᵐ k : Vec3, k ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton 0
    have hibp_rj : ∀ (k : Vec3) (r j : Fin 3),
        physFourierInt (fun x : Vec3 => (fderiv ℝ (fun z => b z r) x (stdBasis j) : ℂ)) k =
          (Complex.I * (k j : ℂ)) * physFourierInt (fun x : Vec3 => (b x r : ℂ)) k := fun k r j => by
      have hdiff_br : ∀ x : Vec3, DifferentiableAt ℝ (fun z : Vec3 => b z r) x := fun x =>
        (hasFDerivAt_radialCutoff y hd x).differentiableAt.mul
          ((differentiableAt_vectorPotKernelP_coord P l r (x - y)).comp x
            ((hasFDerivAt_id x).sub_const y).differentiableAt)
      let f : Vec3 → ℂ := fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))
      let g : Vec3 → ℂ := fun x => (b x r : ℂ)
      have hf_diff : ∀ x : Vec3, HasFDerivAt f
          (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) •
            ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k)))) x := fun x =>
        (Complex.hasDerivAt_exp _).comp_hasFDerivAt x
          ((Complex.ofRealCLM.comp (innerSL ℝ k)).hasFDerivAt.const_mul (-Complex.I))
      have hfd_f : ∀ x : Vec3, fderiv ℝ f x (stdBasis j) =
          Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (-Complex.I * (k j : ℂ)) := fun x => by
        rw [(hf_diff x).fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, innerSL_apply_apply, inner_stdBasis_right, smul_eq_mul]
      have hfd_g : ∀ x : Vec3, fderiv ℝ g x (stdBasis j) =
          (fderiv ℝ (fun z => b z r) x (stdBasis j) : ℂ) := fun x => by
        have hg1 : HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ (fun z => b z r) x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x (hdiff_br x).hasFDerivAt
        rw [hg1.fderiv]; rfl
      have hcont_g : Continuous g :=
        Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r).comp hcont_b)
      have hsupp_g : HasCompactSupport g :=
        hb_supp.comp_left (g := fun v : Vec3 => (v r : ℂ)) (by simp)
      have hcont_f : Continuous f :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := g)
        (v := stdBasis j)
        (((by simp_rw [hfd_f]; exact hcont_f.mul continuous_const : Continuous (fun x => fderiv ℝ f x (stdBasis j))).mul
          hcont_g).integrable_of_hasCompactSupport hsupp_g.mul_left)
        ((hcont_f.mul (by simpa only [hfd_g] using hcont_dbr r j)).integrable_of_hasCompactSupport
          (by simpa only [hfd_g] using (hsupp_dbr r j).mul_left))
        ((hcont_f.mul hcont_g).integrable_of_hasCompactSupport hsupp_g.mul_left)
        (fun x _ => (hf_diff x).differentiableAt)
        (fun x _ => Complex.ofRealCLM.differentiableAt.comp x (hdiff_br x))
      unfold physFourierInt
      simp_rw [← hfd_g]
      rw [hibp, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hfd_f x]; dsimp only [f, g]; ring
    filter_upwards [momTransverseProjInf_coeFn_ae (vecPhysFourierₗᵢ ψ), hfhat, hae0] with k h1 h2 hk0
    rw [h1, h2, transverseProjC_smul]
    congr 1
    let B : Fin 3 → ℂ := fun r => physFourierInt (fun x => (b x r : ℂ)) k
    have hcont_f : Continuous (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hint_dp : ∀ r j : Fin 3, Integrable (fun x : Vec3 =>
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          (fderiv ℝ (fun z => b z r) x (stdBasis j) : ℂ)) volume := fun r j =>
      (hcont_f.mul (hcont_dbr r j)).integrable_of_hasCompactSupport (hsupp_dbr r j).mul_left
    have hcomp_F : ∀ i : Fin 3,
        PaperI.vec3PhysFourierInt ψ_fn k i =
          match i with
          | 0 => Complex.I * ((k 1 : ℂ) * B 2 - (k 2 : ℂ) * B 1)
          | 1 => Complex.I * ((k 2 : ℂ) * B 0 - (k 0 : ℂ) * B 2)
          | 2 => Complex.I * ((k 0 : ℂ) * B 1 - (k 1 : ℂ) * B 0) := fun i => by
      rw [PaperI.vec3PhysFourierInt_apply]
      unfold physFourierInt
      fin_cases i
      · change ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ψ_fn x 0 =
            Complex.I * ((k 1 : ℂ) * B 2 - (k 2 : ℂ) * B 1)
        have hsplit : (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ψ_fn x 0) =
            fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                (fderiv ℝ (fun z => b z 2) x (stdBasis 1) : ℂ) -
              Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                (fderiv ℝ (fun z => b z 1) x (stdBasis 2) : ℂ) := by
          ext x; simp [ψ_fn, curl3, mul_sub]
        rw [hsplit, integral_sub (hint_dp 2 1) (hint_dp 1 2)]
        change physFourierInt _ k - physFourierInt _ k = _
        rw [hibp_rj k 2 1, hibp_rj k 1 2]; dsimp only [B]; ring
      · change ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ψ_fn x 1 =
            Complex.I * ((k 2 : ℂ) * B 0 - (k 0 : ℂ) * B 2)
        have hsplit : (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ψ_fn x 1) =
            fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                (fderiv ℝ (fun z => b z 0) x (stdBasis 2) : ℂ) -
              Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                (fderiv ℝ (fun z => b z 2) x (stdBasis 0) : ℂ) := by
          ext x; simp [ψ_fn, curl3, mul_sub]
        rw [hsplit, integral_sub (hint_dp 0 2) (hint_dp 2 0)]
        change physFourierInt _ k - physFourierInt _ k = _
        rw [hibp_rj k 0 2, hibp_rj k 2 0]; dsimp only [B]; ring
      · change ∫ x : Vec3, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ψ_fn x 2 =
            Complex.I * ((k 0 : ℂ) * B 1 - (k 1 : ℂ) * B 0)
        have hsplit : (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ψ_fn x 2) =
            fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                (fderiv ℝ (fun z => b z 1) x (stdBasis 0) : ℂ) -
              Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
                (fderiv ℝ (fun z => b z 0) x (stdBasis 1) : ℂ) := by
          ext x; simp [ψ_fn, curl3, mul_sub]
        rw [hsplit, integral_sub (hint_dp 1 0) (hint_dp 0 1)]
        change physFourierInt _ k - physFourierInt _ k = _
        rw [hibp_rj k 1 0, hibp_rj k 0 1]; dsimp only [B]; ring
    have horth_k : ⟪vecToComplex 3 k, PaperI.vec3PhysFourierInt ψ_fn k⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [hcomp_F 0, hcomp_F 1, hcomp_F 2]
      change (Complex.I * ((k 1 : ℂ) * B 2 - (k 2 : ℂ) * B 1)) * star (k 0 : ℂ) +
          (Complex.I * ((k 2 : ℂ) * B 0 - (k 0 : ℂ) * B 2)) * star (k 1 : ℂ) +
          (Complex.I * ((k 0 : ℂ) * B 1 - (k 1 : ℂ) * B 0)) * star (k 2 : ℂ) = 0
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    unfold transverseProjC
    simp [hk0, horth_k]
  exact ⟨ψ, ⟨hψ_div, hψ_reg⟩, hψ_ae.trans (ae_of_all _ hψ_eq)⟩

private lemma lerayRemainder_kernelColP_norm_sq_le (P : RadialBandProfile)
    {C_P : ℝ} (_hCP_nn : 0 ≤ C_P)
    (hCP : ∀ w : Vec3, Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P w i j ^ 2) ≤
      C_P / (1 + ‖w‖) ^ 3)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) {y : Vec3} {D_Q : ℝ} (hDQ : 0 < D_Q)
    (hdist : ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖) (l : Fin 3) :
    ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (kernelColP P y l)‖ ^ 2 ≤
      (2 * ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
          ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) +
        (2 * ∫ x in Metric.ball y D_Q,
          ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2) := by
  classical
  obtain ⟨ψ, hψ_mem, hψ_ae⟩ := exists_curl_cutoff_mem_leraySubspace P l hDQ hdist
  refine (norm_sq_opSqrt_lerayRemainderOp_le_dist hℰ
    (kernelColP_mem_transverseSubspaceInf P y l) hψ_mem).trans ?_
  rw [PaperI.lp_norm_sq_eq_integral']
  let f₁ : Vec3 → ℝ := (Metric.ball y (D_Q / 2))ᶜ.indicator
    (fun x => ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2)
  let f₂ : Vec3 → ℝ := (Metric.ball y D_Q).indicator
    (fun x => ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2)
  have hint_f1 : Integrable f₁ volume := by
    rw [integrable_indicator_iff measurableSet_ball.compl]
    have hdom_shift : IntegrableOn (fun x : Vec3 => C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹)
        (Metric.ball y (D_Q / 2))ᶜ volume := by
      have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
      have hpre : (fun x : Vec3 => x - y) ⁻¹' (Metric.ball (0 : Vec3) (D_Q / 2))ᶜ =
          (Metric.ball y (D_Q / 2))ᶜ := by ext x; simp [Metric.mem_ball, dist_eq_norm]
      rw [← hpre]
      exact (hmp.restrict_preimage measurableSet_ball.compl).integrable_comp_emb
        (Homeomorph.subRight y).measurableEmbedding |>.2
        (((integral_compl_ball_inv_norm_six (half_pos hDQ)).1).const_mul (C_P ^ 2))
    refine hdom_shift.mono' ?_ ?_
    · exact (continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_transverseSmoothKernelP P i l).comp
          (continuous_id.sub (continuous_const (y := y)))).pow 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hge : D_Q / 2 ≤ ‖x - y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hd_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hDQ) hge
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hle_sum : ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2 ≤
          ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P (x - y) i j ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ l)
      have hsq : ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P (x - y) i j ^ 2 ≤
          C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hCP (x - y)) 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          div_pow, ← pow_mul] at h1
        exact h1
      calc ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2
          ≤ C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := hle_sum.trans hsq
        _ ≤ C_P ^ 2 / ‖x - y‖ ^ 6 :=
            div_le_div_of_nonneg_left (sq_nonneg C_P) (pow_pos hd_pos 6)
              (pow_le_pow_left₀ hd_pos.le (by linarith) 6)
        _ = C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ := div_eq_mul_inv _ _
  have hint_f2 : Integrable f₂ volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    have hcont : Continuous (fun x : Vec3 =>
        ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2) :=
      (continuous_cross3_gradCutoff_vectorPot P l y hDQ).norm.pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall y D_Q)).mono_set
      Metric.ball_subset_closedBall
  have hpt_ae : ∀ᵐ x : Vec3,
      ‖((regionProj ℰ hℰ (kernelColP P y l) - ψ : FieldL2C) : Vec3 → Vec3C) x‖ ^ 2 ≤
        2 * f₁ x + 2 * f₂ x := by
    filter_upwards [Lp.coeFn_sub (regionProj ℰ hℰ (kernelColP P y l)) ψ,
      regionProj_coeFn_ae ℰ hℰ (kernelColP P y l), kernelColP_coeFn_ae P y l, hψ_ae]
      with x hsub hreg hker hψx
    rw [hsub, Pi.sub_apply, hreg, hψx]
    let u_r : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => transverseSmoothKernelP P (x - y) i l)
    let v_r : Vec3 := cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))
    have hcoeff : ℰ.indicator (kernelColP P y l : Vec3 → Vec3C) x -
          vecToComplex 3 (radialCutoff y D_Q x • u_r + v_r) =
        vecToComplex 3 (((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x) • u_r - v_r) := by
      by_cases hxE : x ∈ ℰ
      · rw [Set.indicator_of_mem hxE, hker]
        simp only [hxE, ↓reduceIte]
        ext i; simp [u_r, v_r, sub_mul]; ring
      · rw [Set.indicator_of_notMem hxE]
        simp only [hxE, ↓reduceIte]
        ext i; simp [u_r, v_r]; ring
    rw [hcoeff, (vecToComplex 3).norm_map]
    have htri : ‖((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x) • u_r - v_r‖ ^ 2 ≤
        2 * ‖((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x) • u_r‖ ^ 2 + 2 * ‖v_r‖ ^ 2 := by
      have h1 := norm_sub_le
        (((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x) • u_r) v_r
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x) • u_r‖ - ‖v_r‖)]
    have hterm1 : ‖((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x) • u_r‖ ^ 2 ≤ f₁ x := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      by_cases hball : x ∈ Metric.ball y (D_Q / 2)
      · have hlt : ‖x - y‖ < D_Q / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hball
        have hxE : x ∈ ℰ := by
          by_contra hnotE
          have := hdist x hnotE; linarith
        have hchi1 : radialCutoff y D_Q x = 1 :=
          cutoffChi0_eq_one ((div_le_iff₀ hDQ).2 (by linarith))
        simp [hxE, hchi1, f₁, Set.indicator_of_notMem (show x ∉ (Metric.ball y (D_Q / 2))ᶜ by simp [hball])]
      · have hmem : x ∈ (Metric.ball y (D_Q / 2))ᶜ := hball
        dsimp only [f₁]
        rw [Set.indicator_of_mem hmem]
        have hdiff_le : |(if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x| ≤ 1 := by
          by_cases hxE : x ∈ ℰ
          · simp only [hxE, ↓reduceIte]
            have hbd := cutoffChi0_bounds (‖x - y‖ / D_Q)
            change |1 - cutoffChi0 (‖x - y‖ / D_Q)| ≤ 1
            rw [abs_of_nonneg (by linarith [hbd.2])]
            linarith [hbd.1]
          · have hge : D_Q ≤ ‖x - y‖ := hdist x hxE
            have hchi0 : radialCutoff y D_Q x = 0 := cutoffChi0_eq_zero ((one_le_div hDQ).2 hge)
            simp [hxE, hchi0]
        have hdiff_sq : |(if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x| ^ 2 ≤ 1 := by
          nlinarith [abs_nonneg ((if x ∈ ℰ then (1 : ℝ) else 0) - radialCutoff y D_Q x)]
        have hu_sq : ‖u_r‖ ^ 2 = ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2 := by
          rw [norm_sq_vec]
        rw [hu_sq]
        nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (transverseSmoothKernelP P (x - y) i l)]
    have hterm2 : ‖v_r‖ ^ 2 ≤ f₂ x := by
      dsimp only [f₂]
      by_cases hball : x ∈ Metric.ball y D_Q
      · rw [Set.indicator_of_mem hball]
      · have hge : D_Q ≤ ‖x - y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hball
        have hg0 : gradRadialCutoff y D_Q x = 0 := by
          unfold gradRadialCutoff
          split_ifs
          · rfl
          · rw [deriv_cutoffChi0_eq_zero_of_ge ((one_le_div hDQ).2 hge), zero_div, zero_smul]
        have hv0 : v_r = 0 := by
          dsimp only [v_r]; rw [hg0]
          ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
        rw [hv0, norm_zero, zero_pow two_ne_zero, Set.indicator_of_notMem hball]
    linarith
  calc ∫ x : Vec3, ‖((regionProj ℰ hℰ (kernelColP P y l) - ψ : FieldL2C) : Vec3 → Vec3C) x‖ ^ 2
      ≤ ∫ x : Vec3, (2 * f₁ x + 2 * f₂ x) :=
        integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
          ((hint_f1.const_mul 2).add (hint_f2.const_mul 2)) hpt_ae
    _ = (2 * ∫ x : Vec3, f₁ x) + (2 * ∫ x : Vec3, f₂ x) := by
        rw [integral_add (hint_f1.const_mul 2) (hint_f2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ = (2 * ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
          ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) +
        (2 * ∫ x in Metric.ball y D_Q,
          ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2) := by
        dsimp only [f₁, f₂]
        rw [integral_indicator measurableSet_ball.compl, integral_indicator measurableSet_ball]

/-- **Leray boundary-layer Hilbert–Schmidt bound (`appB_cited.tex:78-82`)**:
for every `P : RadialBandProfile`, there exists a constant `C''_P ≥ 0` (depending ONLY on `P`)
such that for all measurable `ℰ, Q` (`volume Q < ∞`) and `D_Q > 0` with `dist(Q, ℰᶜ) ≥ D_Q`,
`∑' i, ‖R'^{1/2} S_P Π 1_Q (b i)‖² ≤ C''_P |Q| D_Q⁻³`. -/
theorem lerayRemainder_hs_bound (P : RadialBandProfile) :
    ∃ C'' : ℝ, 0 ≤ C'' ∧
      ∀ {ℰ Q : Set Vec3} (hℰ : MeasurableSet ℰ) (hQ : MeasurableSet Q) (_hQ_fin : volume Q < ⊤)
        {D_Q : ℝ} (_hDQ : 0 < D_Q) (_hdist : ∀ y ∈ Q, ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖)
        {ι : Type*} (b : HilbertBasis ι ℂ FieldL2C),
        Summable (fun i : ι =>
          ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp P.measurable P.bounds
            (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ∧
        (∑' i : ι, ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp P.measurable P.bounds
            (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
          C'' * (volume Q).toReal / D_Q ^ 3 := by
  obtain ⟨C_P, hCP_nn, hCP⟩ := transverseSmoothKernelP_hs_decay P
  obtain ⟨C'_P, hCP'_nn, hCP'⟩ := gradNewtonKernelP_decay P
  obtain ⟨M_chi, hMchi_nn, hMchi⟩ := exists_deriv_cutoffChi0_bound
  let C'' : ℝ := (64 * π / 3) * C_P ^ 2 + (256 * π / 3) * M_chi ^ 2 * C'_P ^ 2
  have hC''_nn : 0 ≤ C'' := by dsimp only [C'']; positivity
  refine ⟨C'', hC''_nn, fun {ℰ Q} hℰ hQ hQ_fin {D_Q} hDQ hdist {ι} b => ?_⟩
  have henn := tsum_norm_comp_smoothBand_proj_eq (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)) P hQ b
  have hpt : ∀ y ∈ Q,
      ∑ l : Fin 3, ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (kernelColP P y l)‖ ^ 2 ≤
        C'' / D_Q ^ 3 := fun y hy => by
    have htest : ∀ l : Fin 3,
        ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (kernelColP P y l)‖ ^ 2 ≤
          (2 * ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
              ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) +
            (2 * ∫ x in Metric.ball y D_Q,
              ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2) :=
      lerayRemainder_kernelColP_norm_sq_le P hCP_nn hCP hℰ hDQ (hdist y hy)
    -- Sum `htest l` over `l : Fin 3` and bound both integrals cleanly.
    have hsum_le : ∑ l : Fin 3, ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (kernelColP P y l)‖ ^ 2 ≤
        (2 * (∑ l : Fin 3, ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
            ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2)) +
          (2 * (∑ l : Fin 3, ∫ x in Metric.ball y D_Q,
            ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2)) := by
      calc ∑ l : Fin 3, ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (kernelColP P y l)‖ ^ 2
          ≤ ∑ l : Fin 3, ((2 * ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
                ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) +
              (2 * ∫ x in Metric.ball y D_Q,
                ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2)) :=
            Finset.sum_le_sum fun l _ => htest l
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpart1 : 2 * (∑ l : Fin 3, ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
          ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2) ≤
        (64 * π / 3) * C_P ^ 2 / D_Q ^ 3 := by
      have hdom_shift : IntegrableOn (fun x : Vec3 => C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹)
          (Metric.ball y (D_Q / 2))ᶜ volume := by
        have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
        have hpre : (fun x : Vec3 => x - y) ⁻¹' (Metric.ball (0 : Vec3) (D_Q / 2))ᶜ =
            (Metric.ball y (D_Q / 2))ᶜ := by ext x; simp [Metric.mem_ball, dist_eq_norm]
        rw [← hpre]
        exact (hmp.restrict_preimage measurableSet_ball.compl).integrable_comp_emb
          (Homeomorph.subRight y).measurableEmbedding |>.2
          (((integral_compl_ball_inv_norm_six (half_pos hDQ)).1).const_mul (C_P ^ 2))
      have hint_l : ∀ l : Fin 3, IntegrableOn
          (fun x : Vec3 => ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2)
          (Metric.ball y (D_Q / 2))ᶜ volume := fun l => by
        refine hdom_shift.mono'
          (continuous_finsetSum Finset.univ fun i _ =>
            ((continuous_transverseSmoothKernelP P i l).comp
              (continuous_id.sub (continuous_const (y := y)))).pow 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
        have hge : D_Q / 2 ≤ ‖x - y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hd_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hDQ) hge
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hle_sum : ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2 ≤
            ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P (x - y) i j ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ l)
        have hsq : ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P (x - y) i j ^ 2 ≤
            C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hCP (x - y)) 2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
            div_pow, ← pow_mul] at h1
          exact h1
        calc ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2
            ≤ C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := hle_sum.trans hsq
          _ ≤ C_P ^ 2 / ‖x - y‖ ^ 6 :=
              div_le_div_of_nonneg_left (sq_nonneg C_P) (pow_pos hd_pos 6)
                (pow_le_pow_left₀ hd_pos.le (by linarith) 6)
          _ = C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ := div_eq_mul_inv _ _
      rw [← integral_finsetSum Finset.univ fun l _ => hint_l l]
      have hmono : ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
            ∑ l : Fin 3, ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2 ≤
          ∫ x in (Metric.ball y (D_Q / 2))ᶜ, C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ := by
        refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun l _ => hint_l l)
          hdom_shift measurableSet_ball.compl fun x hx => ?_
        have hge : D_Q / 2 ≤ ‖x - y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hd_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hDQ) hge
        have hsq : ∑ i : Fin 3, ∑ j : Fin 3, transverseSmoothKernelP P (x - y) i j ^ 2 ≤
            C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hCP (x - y)) 2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
            div_pow, ← pow_mul] at h1
          exact h1
        rw [Finset.sum_comm]
        calc ∑ i : Fin 3, ∑ l : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2
            ≤ C_P ^ 2 / (1 + ‖x - y‖) ^ 6 := hsq
          _ ≤ C_P ^ 2 / ‖x - y‖ ^ 6 :=
              div_le_div_of_nonneg_left (sq_nonneg C_P) (pow_pos hd_pos 6)
                (pow_le_pow_left₀ hd_pos.le (by linarith) 6)
          _ = C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ := div_eq_mul_inv _ _
      have heval : ∫ x in (Metric.ball y (D_Q / 2))ᶜ, C_P ^ 2 * (‖x - y‖ ^ 6)⁻¹ =
          C_P ^ 2 * ((4 * π / 3) / (D_Q / 2) ^ 3) := by
        rw [integral_const_mul]
        congr 1
        have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
        have hpre : (fun x : Vec3 => x - y) ⁻¹' (Metric.ball (0 : Vec3) (D_Q / 2))ᶜ =
            (Metric.ball y (D_Q / 2))ᶜ := by ext x; simp [Metric.mem_ball, dist_eq_norm]
        rw [← hpre, hmp.setIntegral_preimage_emb (Homeomorph.subRight y).measurableEmbedding
          (fun w : Vec3 => (‖w‖ ^ 6)⁻¹) (Metric.ball (0 : Vec3) (D_Q / 2))ᶜ,
          (integral_compl_ball_inv_norm_six (half_pos hDQ)).2]
      calc 2 * ∫ x in (Metric.ball y (D_Q / 2))ᶜ,
              ∑ l : Fin 3, ∑ i : Fin 3, transverseSmoothKernelP P (x - y) i l ^ 2
          ≤ 2 * (C_P ^ 2 * ((4 * π / 3) / (D_Q / 2) ^ 3)) := by
            rw [← heval]; exact mul_le_mul_of_nonneg_left hmono (by norm_num)
        _ = (64 * π / 3) * C_P ^ 2 / D_Q ^ 3 := by field_simp [hDQ.ne']; ring
    have hpart2 : 2 * (∑ l : Fin 3, ∫ x in Metric.ball y D_Q,
          ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2) ≤
        (256 * π / 3) * M_chi ^ 2 * C'_P ^ 2 / D_Q ^ 3 := by
      have hint_l : ∀ l : Fin 3, IntegrableOn
          (fun x : Vec3 => ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2)
          (Metric.ball y D_Q) volume := fun l =>
        (((continuous_cross3_gradCutoff_vectorPot P l y hDQ).norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall y D_Q)).mono_set Metric.ball_subset_closedBall
      rw [← integral_finsetSum Finset.univ fun l _ => hint_l l]
      have hpt_x : ∀ x ∈ Metric.ball y D_Q,
          ∑ l : Fin 3, ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2 ≤
            2 * (M_chi / D_Q) ^ 2 * (C'_P / (D_Q / 2) ^ 2) ^ 2 := fun x _ => by
        by_cases hle : ‖x - y‖ ≤ D_Q / 2
        · have hg0 : gradRadialCutoff y D_Q x = 0 := by
            unfold gradRadialCutoff
            split_ifs
            · rfl
            · rw [deriv_cutoffChi0_eq_zero_of_le ((div_le_iff₀ hDQ).2 (by linarith)), zero_div, zero_smul]
          have h0 : ∑ l : Fin 3, ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun l _ => by
              rw [hg0]
              have hc : cross3 0 (vectorPotKernelP P l (x - y)) = 0 := by
                ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
              rw [hc, norm_zero, zero_pow two_ne_zero]
          rw [h0]; positivity
        · push Not at hle
          have hpos : 0 < ‖x - y‖ := lt_trans (half_pos hDQ) hle
          have hxy : x ≠ y := fun h => by subst h; simp at hpos
          have hgnorm : ‖gradRadialCutoff y D_Q x‖ ≤ M_chi / D_Q := by
            unfold gradRadialCutoff
            simp only [hxy, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (mul_pos hDQ hpos)]
            calc |deriv cutoffChi0 (‖x - y‖ / D_Q)| / (D_Q * ‖x - y‖) * ‖x - y‖
                = |deriv cutoffChi0 (‖x - y‖ / D_Q)| / D_Q := by field_simp [hDQ.ne', hpos.ne']
              _ ≤ M_chi / D_Q := div_le_div_of_nonneg_right (hMchi _) hDQ.le
          have hgn_a : ‖gradNewtonKernelP P (x - y)‖ ≤ C'_P / (D_Q / 2) ^ 2 :=
            (hCP' (x - y)).trans (div_le_div_of_nonneg_left hCP'_nn (sq_pos_of_pos (half_pos hDQ))
              (pow_le_pow_left₀ (half_pos hDQ).le (by linarith) 2))
          calc ∑ l : Fin 3, ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2
              ≤ ∑ l : Fin 3, ‖gradRadialCutoff y D_Q x‖ ^ 2 * ‖vectorPotKernelP P l (x - y)‖ ^ 2 :=
                Finset.sum_le_sum fun l _ => norm_cross3_sq_le _ _
            _ = ‖gradRadialCutoff y D_Q x‖ ^ 2 *
                  ∑ l : Fin 3, ‖cross3 (gradNewtonKernelP P (x - y)) (stdBasis l)‖ ^ 2 := by
                rw [← Finset.mul_sum]; rfl
            _ = ‖gradRadialCutoff y D_Q x‖ ^ 2 * (2 * ‖gradNewtonKernelP P (x - y)‖ ^ 2) := by
                rw [sum_norm_cross3_stdBasis_sq]
            _ ≤ (M_chi / D_Q) ^ 2 * (2 * (C'_P / (D_Q / 2) ^ 2) ^ 2) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hgnorm 2)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgn_a 2) (by norm_num))
                  (by positivity) (by positivity)
            _ = 2 * (M_chi / D_Q) ^ 2 * (C'_P / (D_Q / 2) ^ 2) ^ 2 := by ring
      have hvol_y : (volume (Metric.ball y D_Q)).toReal = 4 / 3 * π * D_Q ^ 3 := by
        have htr := Measure.addHaar_ball_center (volume : Measure Vec3) y D_Q
        rw [htr, volume_ball_vec3 hDQ]
      calc 2 * ∫ x in Metric.ball y D_Q,
              ∑ l : Fin 3, ‖cross3 (gradRadialCutoff y D_Q x) (vectorPotKernelP P l (x - y))‖ ^ 2
          ≤ 2 * ∫ _x in Metric.ball y D_Q,
              (2 * (M_chi / D_Q) ^ 2 * (C'_P / (D_Q / 2) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on
              (integrable_finsetSum Finset.univ fun l _ => hint_l l)
              (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hpt_x) (by norm_num)
        _ = 2 * ((volume (Metric.ball y D_Q)).toReal *
              (2 * (M_chi / D_Q) ^ 2 * (C'_P / (D_Q / 2) ^ 2) ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = (256 * π / 3) * M_chi ^ 2 * C'_P ^ 2 / D_Q ^ 3 := by
            rw [hvol_y]; field_simp [hDQ.ne']; ring
    dsimp only [C'']
    rw [add_div]
    linarith
  have hbound_enn : ∑' i : ι, ENNReal.ofReal
      (‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp P.measurable P.bounds
        (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
      ENNReal.ofReal (C'' * (volume Q).toReal / D_Q ^ 3) := by
    rw [henn]
    calc ∫⁻ y in Q, ENNReal.ofReal
            (∑ l : Fin 3, ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (kernelColP P y l)‖ ^ 2)
        ≤ ∫⁻ _y in Q, ENNReal.ofReal (C'' / D_Q ^ 3) :=
          setLIntegral_mono' hQ fun y hy => ENNReal.ofReal_le_ofReal (hpt y hy)
      _ = ENNReal.ofReal (C'' / D_Q ^ 3) * volume Q := setLIntegral_const Q _
      _ = ENNReal.ofReal (C'' * (volume Q).toReal / D_Q ^ 3) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hQ_fin.ne]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hR_nn : 0 ≤ C'' * (volume Q).toReal / D_Q ^ 3 := by positivity
  have hsum : Summable (fun i : ι =>
      ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp P.measurable P.bounds
        (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _)
      (c := C'' * (volume Q).toReal / D_Q ^ 3) fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s,
        ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp P.measurable P.bounds
          (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
        ENNReal.ofReal (C'' * (volume Q).toReal / D_Q ^ 3) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact (ENNReal.sum_le_tsum s).trans hbound_enn
    exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 h1
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum] at hbound_enn
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 hbound_enn

/-! #### 3.5. Exact Decomposition `X = S² Π - Δ - S R' S` and Telescoping Trace Bound -/

/-- Exact operator decomposition `X = S² Π - Δ - S R' S` (`appB_cited.tex:66`). -/
lemma externalOp_decomp {S : ℝ → ℝ} (hS_m : Measurable S) (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1)
    (hS_supp : ∀ r, π < r → S r = 0) (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    let Sop := smoothBandOp hS_m hS_bd
    let Δ := Sop.comp (transverseProjBand.comp ((regionProj ℰᶜ hℰ.compl).comp
      (transverseProjBand.comp Sop)))
    externalOp hS_m hS_bd ℰ hℰ =
      (Sop.comp Sop).comp transverseProjBand - Δ - Sop.comp ((lerayRemainderOp ℰ hℰ).comp Sop) := by
  intro Sop Δ
  ext1 f
  have hS_inf : ∀ g : FieldL2C, Sop (transverseProjInf g) = Sop (transverseProjBand g) := fun g =>
    congrArg (fun T => T g) (smoothBandOp_comp_transverseProjInf_eq_band hS_m hS_bd hS_supp)
  have hinf_S : ∀ g : FieldL2C, transverseProjInf (Sop g) = transverseProjBand (Sop g) :=
    transverseProjInf_smoothBandOp_eq_band hS_m hS_bd hS_supp
  have hsum_reg : ∀ g : FieldL2C, regionProj ℰ hℰ g + regionProj ℰᶜ hℰ.compl g = g := fun g => by
    have h1 := congrArg (fun T => T g) (PaperI.indicatorMulOp_add_compl hℰ)
    simpa only [← regionProj_eq_indicatorMulOp, add_apply, one_apply_eq_self] using h1
  have hPi2 : ∀ g : FieldL2C, transverseProjBand (transverseProjBand g) = transverseProjBand g := fun g =>
    congrArg (fun T => T g) transverseProjBand_comp_self
  have hcomm : ∀ g : FieldL2C, Sop (transverseProjBand g) = transverseProjBand (Sop g) := fun g =>
    congrArg (fun T => T g) (smoothBandOp_comm_transverseProjBand hS_m hS_bd)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Δ, lerayRemainderOp, externalOp]
  rw [map_sub, hS_inf, hinf_S]
  have hsum : Sop (transverseProjBand (regionProj ℰᶜ hℰ.compl (transverseProjBand (Sop f)))) +
      Sop (transverseProjBand (regionProj ℰ hℰ (transverseProjBand (Sop f)))) =
      Sop (Sop (transverseProjBand f)) := by
    rw [← map_add, ← map_add, add_comm (regionProj ℰᶜ hℰ.compl _), hsum_reg, hPi2, ← hcomm]
  rw [← hsum]
  abel

private lemma telescoping_pow_sub {R : Type*} [Ring R] (A B : R) (j : ℕ) :
    A ^ j - B ^ j = ∑ a ∈ Finset.range j, A ^ a * (A - B) * B ^ (j - 1 - a) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : A ^ (k + 1) - B ^ (k + 1) = (A ^ k - B ^ k) * B + A ^ k * (A - B) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a < k := Finset.mem_range.1 ha
    have hexp : k - a = k - 1 - a + 1 := by omega
    rw [mul_assoc, mul_assoc, ← pow_succ, ← hexp, ← mul_assoc]

private lemma clm_pow_adjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : A.adjoint = A) (n : ℕ) :
    (A ^ n).adjoint = A ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]; exact ContinuousLinearMap.adjoint_id
  | succ k ih =>
    rw [pow_succ]
    change ((A ^ k).comp A).adjoint = (A ^ k).comp A
    rw [ContinuousLinearMap.adjoint_comp, hA, ih]
    change A * A ^ k = A ^ k * A
    exact (Commute.pow_right rfl k).eq

private lemma clm_sandwich_factor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q A W B : H →L[ℂ] H) (hQ : Q.adjoint = Q) (hA : A.adjoint = A) :
    Q.comp (A.comp ((W.adjoint.comp W).comp (B.comp Q))) =
      (W.comp (A.comp Q)).adjoint.comp (W.comp (B.comp Q)) := by
  simp only [ContinuousLinearMap.adjoint_comp, hQ, hA, ContinuousLinearMap.comp_assoc]

private lemma tsum_re_inner_adjoint_comp_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (U V : H →L[ℂ] H)
    (hU : Summable (fun i : ι => ‖U (b i)‖ ^ 2))
    (hV : Summable (fun i : ι => ‖V (b i)‖ ^ 2)) :
    Summable (fun i : ι => (⟪b i, (U.adjoint.comp V) (b i)⟫_ℂ).re) ∧
    |∑' i : ι, (⟪b i, (U.adjoint.comp V) (b i)⟫_ℂ).re| ≤
      Real.sqrt (∑' i : ι, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i : ι, ‖V (b i)‖ ^ 2) := by
  have hterm : ∀ i : ι, (⟪b i, (U.adjoint.comp V) (b i)⟫_ℂ).re = (⟪U (b i), V (b i)⟫_ℂ).re := fun i => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hterm]
  have habs_le : ∀ i : ι, |(⟪U (b i), V (b i)⟫_ℂ).re| ≤ ‖U (b i)‖ * ‖V (b i)‖ := fun i =>
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsum_abs : Summable (fun i : ι => ‖U (b i)‖ * ‖V (b i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i => by nlinarith [sq_nonneg (‖U (b i)‖ - ‖V (b i)‖)])
      ((hU.add hV).mul_left (1 / 2 : ℝ))
  have hsum : Summable (fun i : ι => (⟪U (b i), V (b i)⟫_ℂ).re) :=
    Summable.of_norm_bounded hsum_abs fun i => by simpa [Real.norm_eq_abs] using habs_le i
  refine ⟨hsum, ?_⟩
  have htend : Tendsto (fun s : Finset ι => |∑ i ∈ s, (⟪U (b i), V (b i)⟫_ℂ).re|)
      atTop (𝓝 |∑' i : ι, (⟪U (b i), V (b i)⟫_ℂ).re|) :=
    (continuous_abs.tendsto _).comp hsum.hasSum
  refine le_of_tendsto htend (Eventually.of_forall fun s : Finset ι => ?_)
  have h1 : |∑ i ∈ s, (⟪U (b i), V (b i)⟫_ℂ).re| ≤ ∑ i ∈ s, ‖U (b i)‖ * ‖V (b i)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => habs_le i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖U (b i)‖) (fun i => ‖V (b i)‖)
  have hsU : ∑ i ∈ s, ‖U (b i)‖ ^ 2 ≤ ∑' i : ι, ‖U (b i)‖ ^ 2 :=
    hU.sum_le_tsum s fun _ _ => sq_nonneg _
  have hsV : ∑ i ∈ s, ‖V (b i)‖ ^ 2 ≤ ∑' i : ι, ‖V (b i)‖ ^ 2 :=
    hV.sum_le_tsum s fun _ _ => sq_nonneg _
  have hprod : (∑ i ∈ s, ‖U (b i)‖ * ‖V (b i)‖) ^ 2 ≤
      (Real.sqrt (∑' i : ι, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i : ι, ‖V (b i)‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    exact hcs.trans (mul_le_mul hsU hsV (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _))
  have h2 : ∑ i ∈ s, ‖U (b i)‖ * ‖V (b i)‖ ≤
      Real.sqrt (∑' i : ι, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i : ι, ‖V (b i)‖ ^ 2) := by
    have hsq := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsq
  exact h1.trans h2

private lemma externalOp_norm_le_one {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (f : FieldL2C) :
    ‖externalOp hS_m hS_bd ℰ hℰ f‖ ≤ ‖f‖ := by
  let _ : CompleteSpace (leraySubspace ℰ) := completeSpace_leraySubspace ℰ hℰ
  simp only [externalOp, lerayProj, ContinuousLinearMap.comp_apply]
  exact (smoothBandOp_norm_le hS_m hS_bd _).trans
    ((projCLM_norm_le (leraySubspace ℰ) _).trans (smoothBandOp_norm_le hS_m hS_bd f))

private lemma externalOp_pow_norm_le {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) (a : ℕ) (f : FieldL2C) :
    ‖(externalOp hS_m hS_bd ℰ hℰ ^ a) f‖ ≤ ‖f‖ := by
  induction a generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ‖(externalOp hS_m hS_bd ℰ hℰ ^ k) (externalOp hS_m hS_bd ℰ hℰ f)‖ ≤ ‖f‖
    exact (ih _).trans (externalOp_norm_le_one hS_m hS_bd ℰ hℰ f)

private def smoothBandSqProj (P : RadialBandProfile) : FieldL2C →L[ℂ] FieldL2C :=
  ((smoothBandOp P.measurable P.bounds).comp (smoothBandOp P.measurable P.bounds)).comp
    transverseProjBand

private lemma smoothBandOp_sq_transverse_pow (P : RadialBandProfile) {j : ℕ} (hj : 1 ≤ j) :
    smoothBandSqProj P ^ j =
      (smoothBandOp (P.pow (by omega : 1 ≤ 2 * j)).measurable
        (P.pow (by omega : 1 ≤ 2 * j)).bounds).comp transverseProjBand := by
  let Sop := smoothBandOp P.measurable P.bounds
  have hBpow : ∀ n : ℕ, smoothBandSqProj P ^ (n + 1) = (Sop ^ (2 * (n + 1))).comp transverseProjBand := fun n => by
    induction n with
    | zero =>
      rw [pow_one, show 2 * (0 + 1) = 2 by norm_num, pow_two]; rfl
    | succ k ih =>
      rw [pow_succ]
      change (smoothBandSqProj P ^ (k + 1)).comp (smoothBandSqProj P) = _
      rw [ih]
      ext1 f
      simp only [smoothBandSqProj, Sop, ContinuousLinearMap.comp_apply]
      have hcomm : ∀ g : FieldL2C, transverseProjBand (smoothBandOp P.measurable P.bounds g) =
          smoothBandOp P.measurable P.bounds (transverseProjBand g) := fun g =>
        (congrArg (fun T => T g) (smoothBandOp_comm_transverseProjBand P.measurable P.bounds)).symm
      have hPi2 : transverseProjBand (transverseProjBand f) = transverseProjBand f :=
        congrArg (fun T => T f) transverseProjBand_comp_self
      rw [hcomm, hcomm, hPi2]
      have hexp : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      rw [hexp, pow_add, pow_two]; rfl
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [hBpow n, smoothBandOp_pow P (by omega : 1 ≤ 2 * (n + 1))]

private lemma adjoint_comp_three_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B C : H →L[ℂ] H) (hA : A.adjoint = A) (hB : B.adjoint = B) (hC : C.adjoint = C) :
    (A.comp (B.comp C)).adjoint = C.comp (B.comp A) := by
  simp only [ContinuousLinearMap.adjoint_comp, hA, hB, hC, ContinuousLinearMap.comp_assoc]

private lemma adjoint_comp_two_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (hA : A.adjoint = A) (hB : B.adjoint = B) :
    (A.comp B).adjoint = B.comp A := by
  simp only [ContinuousLinearMap.adjoint_comp, hA, hB]

private lemma tsum_norm_sq_transfer_selfAdjoint_comp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H) (b₂ : HilbertBasis ι₂ ℂ H)
    (A B : H →L[ℂ] H) (hA : A.adjoint = A) (hB : B.adjoint = B) :
    ∑' i : ι₁, ENNReal.ofReal (‖A (B (b₁ i))‖ ^ 2) =
      ∑' j : ι₂, ENNReal.ofReal (‖A (B (b₂ j))‖ ^ 2) := by
  have h1 := tsum_norm_sq_eq_tsum_norm_adjoint_sq_two b₁ b₂ (A.comp B)
  have h2 := tsum_norm_sq_eq_tsum_norm_adjoint_sq_two b₂ b₂ (B.comp A)
  rw [adjoint_comp_two_self A B hA hB] at h1
  rw [adjoint_comp_two_self B A hB hA] at h2
  exact h1.trans h2

/-- **Exact Hilbert–Schmidt trace of `1_Q Π 1_Q`**:
`∑' i, ‖Π (1_Q (b i))‖² = (π / 3) |Q|` for any Hilbert basis `b` and finite-volume `Q`. -/
lemma tsum_norm_sq_transverseProjBand_regionProj_eq {Q : Set Vec3} (hQ : MeasurableSet Q)
    (hQ_fin : volume Q < ⊤) {ι : Type*} (b : HilbertBasis ι ℂ FieldL2C) :
    Summable (fun i : ι => ‖transverseProjBand (regionProj Q hQ (b i))‖ ^ 2) ∧
    (∑' i : ι, ‖transverseProjBand (regionProj Q hQ (b i))‖ ^ 2) = (π / 3) * (volume Q).toReal := by
  obtain ⟨b_c⟩ := exists_countableFieldL2Basis
  have htransfer := tsum_norm_sq_transfer_selfAdjoint_comp b b_c transverseProjBand (regionProj Q hQ)
    transverseProjBand_adjoint (regionProj_adjoint Q hQ)
  have hw_m : AEStronglyMeasurable (Q.indicator (fun _ : Vec3 => (1 : ℝ))) volume :=
    aestronglyMeasurable_const.indicator hQ
  have hw_bd : ∀ x : Vec3, |Q.indicator (fun _ : Vec3 => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Q <;> simp [hx]
  have hw_L2 : MemLp (Q.indicator (fun _ : Vec3 => (1 : ℝ))) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hw_m).2 ?_
    have heq : (fun x : Vec3 => ‖Q.indicator (fun _ : Vec3 => (1 : ℝ)) x‖ ^ 2) =
        Q.indicator (fun _ : Vec3 => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx]
    rw [heq, integrable_indicator_iff hQ]; exact integrableOn_const hQ_fin.ne
  have hmw : PaperI.realWeightMulOp (E := Vec3C) hw_m hw_bd = regionProj Q hQ := by
    ext1 f; apply Lp.ext
    filter_upwards [PaperI.realWeightMulOp_coeFn_ae (E := Vec3C) hw_m hw_bd f,
      regionProj_coeFn_ae Q hQ f] with x h1 h2
    rw [h1, h2]; by_cases hx : x ∈ Q <;> simp [hx]
  have hint : ∫ x : Vec3, (Q.indicator (fun _ : Vec3 => (1 : ℝ)) x) ^ 2 = (volume Q).toReal := by
    have heq : (fun x : Vec3 => (Q.indicator (fun _ : Vec3 => (1 : ℝ)) x) ^ 2) =
        Q.indicator (fun _ : Vec3 => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx]
    rw [heq, integral_indicator hQ, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have htr_eq : ∑' k, ENNReal.ofReal (‖transverseProjBand (regionProj Q hQ (b_c k))‖ ^ 2) =
      ENNReal.ofReal ((π / 3) * (volume Q).toReal) := by
    have htr := PaperI.opTrace_bandProjR3_mul_weight_sq hw_m hw_bd hw_L2 b_c
    dsimp only at htr
    rw [← PaperI.opTrace_adjoint_mul_self_eq b_c b_c,
      PaperI.opTrace_adjoint_comp_eq_tsum_norm_sq, hmw, ← transverseProjBand_eq_bandProjR3, hint] at htr
    exact htr
  have henn : ∑' i : ι, ENNReal.ofReal (‖transverseProjBand (regionProj Q hQ (b i))‖ ^ 2) =
      ENNReal.ofReal ((π / 3) * (volume Q).toReal) := htransfer.trans htr_eq
  have hsum : Summable (fun i : ι => ‖transverseProjBand (regionProj Q hQ (b i))‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := (π / 3) * (volume Q).toReal) fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s, ‖transverseProjBand (regionProj Q hQ (b i))‖ ^ 2) ≤
        ENNReal.ofReal ((π / 3) * (volume Q).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← henn]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) (by positivity)).1 henn

private lemma re_inner_adjoint_comp_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : H) :
    (⟪x, (T.adjoint.comp T) x⟫_ℂ).re = ‖T x‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T x)

/-- **Exact trace of `1_Q (S^{2j} Π) 1_Q`** for `j ≥ 1`:
`∑' i, (⟪b i, (1_Q (S^{2j} Π) 1_Q) (b i)⟫_ℂ).re = (π / 3) |Q| ⟨S^{2j}⟩` (`appB_cited.tex:82`). -/
theorem tsum_re_inner_smoothBand_even_pow_eq (P : RadialBandProfile) {j : ℕ} (hj : 1 ≤ j)
    {Q : Set Vec3} (hQ : MeasurableSet Q) (hQ_fin : volume Q < ⊤)
    {ι : Type*} (b : HilbertBasis ι ℂ FieldL2C) :
    let P2j := P.pow (by omega : 1 ≤ 2 * j)
    let M := (regionProj Q hQ).comp ((smoothBandOp P2j.measurable P2j.bounds).comp
      (transverseProjBand.comp (regionProj Q hQ)))
    Summable (fun i : ι => (⟪b i, M (b i)⟫_ℂ).re) ∧
    (∑' i : ι, (⟪b i, M (b i)⟫_ℂ).re) =
      (π / 3) * (volume Q).toReal * ballAvg (fun r => P.S r ^ (2 * j)) := by
  intro P2j M
  let Pj := P.pow hj
  have hS2 : (smoothBandOp Pj.measurable Pj.bounds).comp (smoothBandOp Pj.measurable Pj.bounds) =
      smoothBandOp P2j.measurable P2j.bounds := by
    rw [← smoothBandOp_pow P hj, ← smoothBandOp_pow P (by omega : 1 ≤ 2 * j)]
    change (smoothBandOp P.measurable P.bounds) ^ j * (smoothBandOp P.measurable P.bounds) ^ j = _
    rw [← pow_add, show j + j = 2 * j by omega]
  have hfac : M = ((smoothBandOp Pj.measurable Pj.bounds).comp
      (transverseProjBand.comp (regionProj Q hQ))).adjoint.comp
      ((smoothBandOp Pj.measurable Pj.bounds).comp (transverseProjBand.comp (regionProj Q hQ))) := by
    rw [adjoint_comp_three_self (smoothBandOp Pj.measurable Pj.bounds) transverseProjBand
      (regionProj Q hQ) (smoothBandOp_adjoint Pj.measurable Pj.bounds) transverseProjBand_adjoint
      (regionProj_adjoint Q hQ)]
    ext1 g
    simp only [M, ContinuousLinearMap.comp_apply]
    have hcomm : ∀ u : FieldL2C, transverseProjBand (smoothBandOp Pj.measurable Pj.bounds u) =
        smoothBandOp Pj.measurable Pj.bounds (transverseProjBand u) := fun u =>
      (congrArg (fun T => T u) (smoothBandOp_comm_transverseProjBand Pj.measurable Pj.bounds)).symm
    have hPi2 : transverseProjBand (transverseProjBand (regionProj Q hQ g)) =
        transverseProjBand (regionProj Q hQ g) :=
      congrArg (fun T => T (regionProj Q hQ g)) transverseProjBand_comp_self
    have hS2g : smoothBandOp Pj.measurable Pj.bounds
          (smoothBandOp Pj.measurable Pj.bounds (transverseProjBand (regionProj Q hQ g))) =
        smoothBandOp P2j.measurable P2j.bounds (transverseProjBand (regionProj Q hQ g)) :=
      congrArg (fun T => T (transverseProjBand (regionProj Q hQ g))) hS2
    rw [hcomm, hcomm, hPi2, hS2g]
  have hM_eq : ∀ f : FieldL2C,
      (⟪f, M f⟫_ℂ).re = ‖smoothBandOp Pj.measurable Pj.bounds (transverseProjBand (regionProj Q hQ f))‖ ^ 2 := fun f => by
    rw [hfac]
    exact re_inner_adjoint_comp_self _ f
  simp_rw [hM_eq]
  have hts := tsum_norm_sq_smoothBand_proj_eq Pj hQ hQ_fin b
  have hball : ballAvg (fun r => Pj.S r ^ 2) = ballAvg (fun r => P.S r ^ (2 * j)) := by
    congr 1; ext r; simp only [Pj, RadialBandProfile.pow, ← pow_mul, mul_comm j 2]
  exact ⟨hts.1, hts.2.trans (by rw [hball])⟩

private lemma clm_pow_zero_apply {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (A : H →L[ℂ] H) (x : H) :
    (A ^ 0) x = x := rfl

private lemma clm_pow_succ_apply {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (A : H →L[ℂ] H) (k : ℕ) (x : H) :
    (A ^ (k + 1)) x = (A ^ k) (A x) := by
  rw [pow_succ]; rfl

private lemma transverseProjBand_smoothBandOp_B_pow_apply (P : RadialBandProfile) (c : ℕ) (g : FieldL2C) :
    transverseProjBand (smoothBandOp P.measurable P.bounds ((smoothBandSqProj P ^ c) g)) =
      smoothBandOp (P.pow (by omega : 1 ≤ 2 * c + 1)).measurable
        (P.pow (by omega : 1 ≤ 2 * c + 1)).bounds (transverseProjBand g) := by
  induction c generalizing g with
  | zero =>
    rw [clm_pow_zero_apply]
    have h1 := congrArg (fun T => T g) (smoothBandOp_comm_transverseProjBand P.measurable P.bounds)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← h1]
    have hpow1 : smoothBandOp P.measurable P.bounds =
        smoothBandOp (P.pow (by omega : 1 ≤ 2 * 0 + 1)).measurable
          (P.pow (by omega : 1 ≤ 2 * 0 + 1)).bounds := by
      rw [← smoothBandOp_pow P (by omega : 1 ≤ 2 * 0 + 1), pow_one]
    rw [hpow1]
  | succ k ih =>
    rw [clm_pow_succ_apply, ih]
    simp only [smoothBandSqProj, ContinuousLinearMap.comp_apply]
    have hcomm1 := congrArg (fun T => T (smoothBandOp P.measurable P.bounds (transverseProjBand g)))
      (smoothBandOp_comm_transverseProjBand P.measurable P.bounds)
    have hcomm2 := congrArg (fun T => T (transverseProjBand g))
      (smoothBandOp_comm_transverseProjBand P.measurable P.bounds)
    have hPi2 := congrArg (fun T => T g) transverseProjBand_comp_self
    simp only [ContinuousLinearMap.comp_apply] at hcomm1 hcomm2 hPi2
    rw [← hcomm1, ← hcomm2, hPi2]
    have hcomp : (smoothBandOp (P.pow (by omega : 1 ≤ 2 * k + 1)).measurable
        (P.pow (by omega : 1 ≤ 2 * k + 1)).bounds).comp
        ((smoothBandOp P.measurable P.bounds).comp (smoothBandOp P.measurable P.bounds)) =
        smoothBandOp (P.pow (by omega : 1 ≤ 2 * (k + 1) + 1)).measurable
          (P.pow (by omega : 1 ≤ 2 * (k + 1) + 1)).bounds := by
      rw [← smoothBandOp_pow P (by omega : 1 ≤ 2 * k + 1),
        ← smoothBandOp_pow P (by omega : 1 ≤ 2 * (k + 1) + 1)]
      change (smoothBandOp P.measurable P.bounds) ^ (2 * k + 1) *
          ((smoothBandOp P.measurable P.bounds) * (smoothBandOp P.measurable P.bounds)) = _
      rw [← pow_two, ← pow_add]
      congr 1
    exact congrArg (fun T => T (transverseProjBand g)) hcomp

private lemma trace_diff_term_bound_abstract {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H)
    (Q_op X B W : H →L[ℂ] H) (a c : ℕ)
    (hQ_adj : Q_op.adjoint = Q_op) (hX_adj : X.adjoint = X)
    {α β vol D_Q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hvol : 0 ≤ vol) (hDQ : 0 < D_Q)
    (hU_sum : Summable (fun i : ι => ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2))
    (hU_le : ∑' i : ι, ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2 ≤ α * vol)
    (hV_sum : Summable (fun i : ι => ‖(W.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2))
    (hV_le : ∑' i : ι, ‖(W.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2 ≤ β * vol / D_Q ^ 3) :
    let T := Q_op.comp ((X ^ a).comp ((W.adjoint.comp W).comp ((B ^ c).comp Q_op)))
    Summable (fun i : ι => (⟪b i, T (b i)⟫_ℂ).re) ∧
    |∑' i : ι, (⟪b i, T (b i)⟫_ℂ).re| ≤
      Real.sqrt α * Real.sqrt β * vol * D_Q ^ (-(3 : ℝ) / 2) := by
  intro T
  have hfac : T = (W.comp ((X ^ a).comp Q_op)).adjoint.comp (W.comp ((B ^ c).comp Q_op)) :=
    clm_sandwich_factor Q_op (X ^ a) W (B ^ c) hQ_adj (clm_pow_adjoint hX_adj a)
  have hD_rpow : Real.sqrt (D_Q ^ 3)⁻¹ = D_Q ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast D_Q 3, ← Real.rpow_neg hDQ.le,
      ← Real.rpow_mul hDQ.le]; congr 1; ring
  rw [hfac]
  have hcs := tsum_re_inner_adjoint_comp_le b
    (W.comp ((X ^ a).comp Q_op)) (W.comp ((B ^ c).comp Q_op)) hU_sum hV_sum
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have hsq1 : Real.sqrt (∑' i : ι, ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2) ≤
      Real.sqrt α * Real.sqrt vol := by
    rw [← Real.sqrt_mul hα]; exact Real.sqrt_le_sqrt hU_le
  have hsq2 : Real.sqrt (∑' i : ι, ‖(W.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2) ≤
      Real.sqrt β * Real.sqrt vol * D_Q ^ (-(3 : ℝ) / 2) := by
    have hrew : β * vol / D_Q ^ 3 = β * (vol * (D_Q ^ 3)⁻¹) := by ring
    have hcalc : Real.sqrt (β * vol / D_Q ^ 3) =
        Real.sqrt β * Real.sqrt vol * D_Q ^ (-(3 : ℝ) / 2) := by
      rw [hrew, Real.sqrt_mul hβ, Real.sqrt_mul hvol, hD_rpow]; ring
    rw [← hcalc]; exact Real.sqrt_le_sqrt hV_le
  calc Real.sqrt (∑' i : ι, ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2) *
        Real.sqrt (∑' i : ι, ‖(W.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2)
      ≤ (Real.sqrt α * Real.sqrt vol) * (Real.sqrt β * Real.sqrt vol * D_Q ^ (-(3 : ℝ) / 2)) :=
        mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt α * Real.sqrt β * (Real.sqrt vol * Real.sqrt vol) * D_Q ^ (-(3 : ℝ) / 2) := by ring
    _ = Real.sqrt α * Real.sqrt β * vol * D_Q ^ (-(3 : ℝ) / 2) := by rw [Real.mul_self_sqrt hvol]

private lemma clm_sandwich_telescoping {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q_op X B D1 D2 : H →L[ℂ] H) (j : ℕ) (hXB : X - B = -(D1 + D2)) :
    Q_op.comp ((X ^ j - B ^ j).comp Q_op) =
      -(∑ a ∈ Finset.range j,
        (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
         Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op))))) := by
  have h1 := telescoping_pow_sub X B j
  rw [hXB] at h1
  rw [h1]
  ext1 f
  simp only [neg_apply, Finset.sum_apply, FunLike.coe_sum, add_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change Q_op ((X ^ a) ((-(D1 + D2)) ((B ^ (j - 1 - a)) (Q_op f)))) = _
  simp only [neg_apply, add_apply, map_neg, map_add]

private theorem trace_diff_pow_bound_abstract {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℂ H)
    (Q_op X B B_j P_band W1 W2 : H →L[ℂ] H) (j : ℕ)
    (hBj : B ^ j = B_j)
    (hQ_adj : Q_op.adjoint = Q_op) (hX_adj : X.adjoint = X)
    (hX_norm : ∀ u : H, ‖X u‖ ≤ ‖u‖) (hXP : ∀ u : H, X (P_band u) = X u)
    (hW1_norm : ∀ u : H, ‖W1 u‖ ≤ ‖u‖) (hW1_P : ∀ u : H, W1 (P_band u) = W1 u)
    (hW2_norm : ∀ u : H, ‖W2 u‖ ≤ ‖u‖) (hW2_P : ∀ u : H, W2 (P_band u) = W2 u)
    (hXB : X - B = -(W1.adjoint.comp W1 + W2.adjoint.comp W2))
    {α vol D_Q : ℝ} (hα : 0 ≤ α) (hvol : 0 ≤ vol) (hDQ : 0 < D_Q)
    (hPQ_sum : Summable (fun i : ι => ‖P_band (Q_op (b i))‖ ^ 2))
    (hPQ_eq : ∑' i : ι, ‖P_band (Q_op (b i))‖ ^ 2 = α * vol)
    (β₁ β₂ : ℕ → ℝ) (hβ₁ : ∀ c, 0 ≤ β₁ c) (hβ₂ : ∀ c, 0 ≤ β₂ c)
    (hV1 : ∀ c : ℕ, Summable (fun i : ι => ‖(W1.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2) ∧
      ∑' i : ι, ‖(W1.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2 ≤ β₁ c * vol / D_Q ^ 3)
    (hV2 : ∀ c : ℕ, Summable (fun i : ι => ‖(W2.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2) ∧
      ∑' i : ι, ‖(W2.comp ((B ^ c).comp Q_op)) (b i)‖ ^ 2 ≤ β₂ c * vol / D_Q ^ 3) :
    let D_op := Q_op.comp ((X ^ j - B_j).comp Q_op)
    Summable (fun i : ι => (⟪b i, D_op (b i)⟫_ℂ).re) ∧
    |∑' i : ι, (⟪b i, D_op (b i)⟫_ℂ).re| ≤
      (∑ a ∈ Finset.range j,
        Real.sqrt α * (Real.sqrt (β₁ (j - 1 - a)) + Real.sqrt (β₂ (j - 1 - a)))) *
        vol * D_Q ^ (-(3 : ℝ) / 2) := by
  intro D_op
  have hX_pow_norm : ∀ (a : ℕ) (u : H), ‖(X ^ a) u‖ ≤ ‖u‖ := fun a => by
    induction a with
    | zero => intro u; rw [clm_pow_zero_apply]
    | succ k ih => intro u; rw [clm_pow_succ_apply]; exact (ih _).trans (hX_norm u)
  have hU_bound : ∀ (W : H →L[ℂ] H), (∀ u : H, ‖W u‖ ≤ ‖u‖) → (∀ u : H, W (P_band u) = W u) →
      ∀ a : ℕ, Summable (fun i : ι => ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2) ∧
        ∑' i : ι, ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2 ≤ α * vol := fun W hWn hWP a => by
    have hpt : ∀ u : H, ‖(W.comp ((X ^ a).comp Q_op)) u‖ ≤ ‖P_band (Q_op u)‖ := fun u => by
      simp only [ContinuousLinearMap.comp_apply]
      cases a with
      | zero => rw [clm_pow_zero_apply, ← hWP]; exact hWn _
      | succ k =>
        rw [clm_pow_succ_apply, ← hXP (Q_op u), ← clm_pow_succ_apply]
        exact (hWn _).trans (hX_pow_norm (k + 1) _)
    have hsum : Summable (fun i : ι => ‖(W.comp ((X ^ a).comp Q_op)) (b i)‖ ^ 2) :=
      hPQ_sum.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun i => pow_le_pow_left₀ (norm_nonneg _) (hpt (b i)) 2)
    refine ⟨hsum, ?_⟩
    exact (hsum.tsum_le_tsum (fun i =>
      pow_le_pow_left₀ (norm_nonneg _) (hpt (b i)) 2) hPQ_sum).trans hPQ_eq.le
  let D1 := W1.adjoint.comp W1
  let D2 := W2.adjoint.comp W2
  have htele : D_op = -(∑ a ∈ Finset.range j,
      (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
       Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op))))) := by
    dsimp only [D_op]; rw [← hBj]
    exact clm_sandwich_telescoping Q_op X B D1 D2 j hXB
  have hterm : ∀ a ∈ Finset.range j,
      let T1 := Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op)))
      let T2 := Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op)))
      Summable (fun i : ι => (⟪b i, (T1 + T2) (b i)⟫_ℂ).re) ∧
      |∑' i : ι, (⟪b i, (T1 + T2) (b i)⟫_ℂ).re| ≤
        Real.sqrt α * (Real.sqrt (β₁ (j - 1 - a)) + Real.sqrt (β₂ (j - 1 - a))) *
          vol * D_Q ^ (-(3 : ℝ) / 2) := fun a _ => by
    intro T1 T2
    have hU1 := hU_bound W1 hW1_norm hW1_P a
    have hU2 := hU_bound W2 hW2_norm hW2_P a
    have hT1 := trace_diff_term_bound_abstract b Q_op X B W1 a (j - 1 - a) hQ_adj hX_adj
      hα (hβ₁ _) hvol hDQ hU1.1 hU1.2 (hV1 _).1 (hV1 _).2
    have hT2 := trace_diff_term_bound_abstract b Q_op X B W2 a (j - 1 - a) hQ_adj hX_adj
      hα (hβ₂ _) hvol hDQ hU2.1 hU2.2 (hV2 _).1 (hV2 _).2
    have hadd : (fun i : ι => (⟪b i, (T1 + T2) (b i)⟫_ℂ).re) =
        fun i => (⟪b i, T1 (b i)⟫_ℂ).re + (⟪b i, T2 (b i)⟫_ℂ).re := by
      ext i; rw [add_apply, inner_add_right, Complex.add_re]
    rw [hadd]
    refine ⟨hT1.1.add hT2.1, ?_⟩
    rw [hT1.1.tsum_add hT2.1]
    exact (abs_add_le _ _).trans (by linarith [hT1.2, hT2.2])
  have hD_fn : (fun i : ι => (⟪b i, D_op (b i)⟫_ℂ).re) =
      fun i => -(∑ a ∈ Finset.range j, (⟪b i,
        (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
         Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op)))) (b i)⟫_ℂ).re) := by
    ext i
    rw [htele, neg_apply, inner_neg_right, Complex.neg_re, FunLike.coe_sum, Finset.sum_apply,
      inner_sum, Complex.re_sum]
  rw [hD_fn]
  have hsum_all : Summable (fun i : ι => ∑ a ∈ Finset.range j, (⟪b i,
      (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
       Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op)))) (b i)⟫_ℂ).re) :=
    summable_sum fun a ha => (hterm a ha).1
  refine ⟨hsum_all.neg, ?_⟩
  rw [tsum_neg, abs_neg, Summable.tsum_finsetSum fun a ha => (hterm a ha).1]
  have hle1 : |∑ a ∈ Finset.range j, ∑' i : ι, (⟪b i,
      (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
       Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op)))) (b i)⟫_ℂ).re| ≤
      ∑ a ∈ Finset.range j, |∑' i : ι, (⟪b i,
        (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
         Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op)))) (b i)⟫_ℂ).re| :=
    Finset.abs_sum_le_sum_abs _ _
  have hle2 : ∑ a ∈ Finset.range j, |∑' i : ι, (⟪b i,
      (Q_op.comp ((X ^ a).comp (D1.comp ((B ^ (j - 1 - a)).comp Q_op))) +
       Q_op.comp ((X ^ a).comp (D2.comp ((B ^ (j - 1 - a)).comp Q_op)))) (b i)⟫_ℂ).re| ≤
      ∑ a ∈ Finset.range j,
        Real.sqrt α * (Real.sqrt (β₁ (j - 1 - a)) + Real.sqrt (β₂ (j - 1 - a))) *
          vol * D_Q ^ (-(3 : ℝ) / 2) :=
    Finset.sum_le_sum fun a ha => (hterm a ha).2
  refine (hle1.trans hle2).trans_eq ?_
  rw [Finset.sum_mul, Finset.sum_mul]

private lemma externalOp_decomp_W1_W2 (P : RadialBandProfile) (ℰ : Set Vec3) (hℰ : MeasurableSet ℰ) :
    let Sop := smoothBandOp P.measurable P.bounds
    let W1 : FieldL2C →L[ℂ] FieldL2C := (regionProj ℰᶜ hℰ.compl).comp (transverseProjBand.comp Sop)
    let W2 : FieldL2C →L[ℂ] FieldL2C := (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)).comp Sop
    (externalOp P.measurable P.bounds ℰ hℰ - smoothBandSqProj P =
      -(W1.adjoint.comp W1 + W2.adjoint.comp W2)) ∧
    (∀ u : FieldL2C, ‖W1 u‖ ≤ ‖u‖) ∧
    (∀ u : FieldL2C, W1 (transverseProjBand u) = W1 u) ∧
    (∀ u : FieldL2C, ‖W2 u‖ ≤ ‖u‖) ∧
    (∀ u : FieldL2C, W2 (transverseProjBand u) = W2 u) := by
  intro Sop W1 W2
  have hW1_sq : W1.adjoint.comp W1 =
      Sop.comp (transverseProjBand.comp ((regionProj ℰᶜ hℰ.compl).comp (transverseProjBand.comp Sop))) := by
    rw [adjoint_comp_three_self (regionProj ℰᶜ hℰ.compl) transverseProjBand Sop
      (regionProj_adjoint ℰᶜ hℰ.compl) transverseProjBand_adjoint (smoothBandOp_adjoint P.measurable P.bounds)]
    have hreg2 : (regionProj ℰᶜ hℰ.compl).comp (regionProj ℰᶜ hℰ.compl) = regionProj ℰᶜ hℰ.compl := by
      rw [regionProj_eq_indicatorMulOp, PaperI.indicatorMulOp_comp_self]
    ext1 f; simp only [W1, ContinuousLinearMap.comp_apply]
    have hr := congrArg (fun T => T (transverseProjBand (Sop f))) hreg2
    simp only [ContinuousLinearMap.comp_apply] at hr; rw [hr]
  have hW2_sq : W2.adjoint.comp W2 = Sop.comp ((lerayRemainderOp ℰ hℰ).comp Sop) := by
    rw [adjoint_comp_two_self (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)) Sop
      (PaperI.opSqrt_adjoint (lerayRemainderOp ℰ hℰ)) (smoothBandOp_adjoint P.measurable P.bounds)]
    ext1 f; simp only [W2, ContinuousLinearMap.comp_apply]
    have hsq := congrArg (fun T => T (Sop f)) (PaperI.opSqrt_comp_self (lerayRemainderOp_isPositive ℰ hℰ))
    simp only [ContinuousLinearMap.comp_apply] at hsq; rw [hsq]
  have hXB : externalOp P.measurable P.bounds ℰ hℰ - smoothBandSqProj P =
      -(W1.adjoint.comp W1 + W2.adjoint.comp W2) := by
    ext1 f
    have hdec := externalOp_decomp P.measurable P.bounds P.supp_le_pi ℰ hℰ
    dsimp only at hdec
    have h := congrArg (fun T => T f) hdec
    have h1 := congrArg (fun T => T f) hW1_sq
    have h2 := congrArg (fun T => T f) hW2_sq
    simp only [sub_apply, neg_apply, add_apply] at h ⊢
    rw [h1, h2]
    change externalOp P.measurable P.bounds ℰ hℰ f - smoothBandSqProj P f = _
    dsimp only [smoothBandSqProj, Sop]
    rw [h]; abel
  have hW1_norm : ∀ u : FieldL2C, ‖W1 u‖ ≤ ‖u‖ := fun u => by
    dsimp only [W1]
    have hreg1 : ‖regionProj ℰᶜ hℰ.compl‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    calc ‖regionProj ℰᶜ hℰ.compl (transverseProjBand (Sop u))‖
        ≤ ‖regionProj ℰᶜ hℰ.compl‖ * ‖transverseProjBand (Sop u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖transverseProjBand (Sop u)‖ := mul_le_mul_of_nonneg_right hreg1 (norm_nonneg _)
      _ = ‖transverseProjBand (Sop u)‖ := one_mul _
      _ ≤ ‖Sop u‖ := by
          rw [← transverseProjInf_smoothBandOp_eq_band P.measurable P.bounds P.supp_le_pi,
            ← projCLM_transverseSubspaceInf_eq]
          exact projCLM_norm_le transverseSubspaceInf _
      _ ≤ ‖u‖ := smoothBandOp_norm_le P.measurable P.bounds u
  have hW1_P : ∀ u : FieldL2C, W1 (transverseProjBand u) = W1 u := fun u => by
    have hcomm := congrArg (fun T => T u) (smoothBandOp_comm_transverseProjBand P.measurable P.bounds)
    have hPi2 := congrArg (fun T => T (Sop u)) transverseProjBand_comp_self
    simp only [ContinuousLinearMap.comp_apply] at hcomm hPi2
    calc W1 (transverseProjBand u)
        = regionProj ℰᶜ hℰ.compl (transverseProjBand (Sop (transverseProjBand u))) := rfl
      _ = regionProj ℰᶜ hℰ.compl (transverseProjBand (transverseProjBand (Sop u))) :=
          congrArg (fun v => regionProj ℰᶜ hℰ.compl (transverseProjBand v)) hcomm
      _ = regionProj ℰᶜ hℰ.compl (transverseProjBand (Sop u)) :=
          congrArg (regionProj ℰᶜ hℰ.compl) hPi2
      _ = W1 u := rfl
  have hW2_norm : ∀ u : FieldL2C, ‖W2 u‖ ≤ ‖u‖ := fun u =>
    (norm_opSqrt_lerayRemainderOp_le ℰ hℰ (Sop u)).trans (smoothBandOp_norm_le P.measurable P.bounds u)
  have hW2_P : ∀ u : FieldL2C, W2 (transverseProjBand u) = W2 u := fun u => by
    have hcomm := congrArg (fun T => T u) (smoothBandOp_comm_transverseProjBand P.measurable P.bounds)
    have hinf := opSqrt_lerayRemainderOp_transverseProjInf ℰ hℰ (Sop u)
    have hband := transverseProjInf_smoothBandOp_eq_band P.measurable P.bounds P.supp_le_pi u
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    calc W2 (transverseProjBand u)
        = PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (Sop (transverseProjBand u)) := rfl
      _ = PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (transverseProjBand (Sop u)) :=
          congrArg (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)) hcomm
      _ = PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (transverseProjInf (Sop u)) :=
          congrArg (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)) hband.symm
      _ = PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (Sop u) := hinf
      _ = W2 u := rfl
  exact ⟨hXB, hW1_norm, hW1_P, hW2_norm, hW2_P⟩

/-- **Telescoping trace error bound (`appB_cited.tex:68-82`)**:
for every `P : RadialBandProfile` and every `j ≥ 1`, there exists a constant `K_j ≥ 0`
(depending ONLY on `P` and `j`) such that for all measurable `ℰ, Q` (`volume Q < ∞`),
`D_Q > 0` with `dist(Q, ℰᶜ) ≥ D_Q`, and every Hilbert basis `b`:
`|tr(1_Q (X^j - S^{2j} Π) 1_Q)| ≤ K_j |Q| D_Q^{-3/2}`. -/
theorem trace_diff_externalOp_pow_bound.{u} (P : RadialBandProfile) {j : ℕ} (hj : 1 ≤ j) :
    ∃ K_j : ℝ, 0 ≤ K_j ∧
      ∀ {ℰ Q : Set Vec3} (hℰ : MeasurableSet ℰ) (hQ : MeasurableSet Q) (_hQ_fin : volume Q < ⊤)
        {D_Q : ℝ} (_hDQ : 0 < D_Q) (_hdist : ∀ y ∈ Q, ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖)
        {ι : Type u} (b : HilbertBasis ι ℂ FieldL2C),
        let X := externalOp P.measurable P.bounds ℰ hℰ
        let P2j := P.pow (by omega : 1 ≤ 2 * j)
        let D_op := (regionProj Q hQ).comp ((X ^ j - (smoothBandOp P2j.measurable P2j.bounds).comp
          transverseProjBand).comp (regionProj Q hQ))
        Summable (fun i : ι => (⟪b i, D_op (b i)⟫_ℂ).re) ∧
        |∑' i : ι, (⟪b i, D_op (b i)⟫_ℂ).re| ≤ K_j * (volume Q).toReal * D_Q ^ (-(3 : ℝ) / 2) := by
  have hex_m : ∀ m : ℕ, ∃ C_m C''_m : ℝ, 0 ≤ C_m ∧ 0 ≤ C''_m ∧
      (∀ (hm : 1 ≤ m),
        (∀ w : Vec3, Real.sqrt (∑ i : Fin 3, ∑ k : Fin 3, transverseSmoothKernelP (P.pow hm) w i k ^ 2) ≤
          C_m / (1 + ‖w‖) ^ 3) ∧
        (∀ {ℰ Q : Set Vec3} (hℰ : MeasurableSet ℰ) (hQ : MeasurableSet Q) (_hQ_fin : volume Q < ⊤)
          {D_Q : ℝ} (_hDQ : 0 < D_Q) (_hdist : ∀ y ∈ Q, ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖)
          {ι : Type u} (b : HilbertBasis ι ℂ FieldL2C),
          Summable (fun i : ι =>
            ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp (P.pow hm).measurable (P.pow hm).bounds
              (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ∧
          (∑' i : ι, ‖PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp (P.pow hm).measurable (P.pow hm).bounds
              (transverseProjBand (regionProj Q hQ (b i))))‖ ^ 2) ≤
            C''_m * (volume Q).toReal / D_Q ^ 3)) := fun m => by
    by_cases hm : 1 ≤ m
    · obtain ⟨C_m, hCm_nn, hCm⟩ := transverseSmoothKernelP_hs_decay (P.pow hm)
      obtain ⟨C''_m, hC''m_nn, hC''m⟩ := lerayRemainder_hs_bound (P.pow hm)
      exact ⟨C_m, C''_m, hCm_nn, hC''m_nn, fun _ => ⟨hCm, fun {ℰ Q} hℰ hQ hQ_fin {D_Q} hDQ hdist {ι} b =>
        hC''m hℰ hQ hQ_fin hDQ hdist b⟩⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun h => absurd h hm⟩
  choose C_f C''_f hC_nn hC''_nn hC_spec using hex_m
  let β₁ : ℕ → ℝ := fun c => (4 * π / 3) * C_f (2 * c + 1) ^ 2
  let β₂ : ℕ → ℝ := fun c => C''_f (2 * c + 1)
  let K_j : ℝ := ∑ a ∈ Finset.range j,
    Real.sqrt (π / 3) * (Real.sqrt (β₁ (j - 1 - a)) + Real.sqrt (β₂ (j - 1 - a)))
  have hKj_nn : 0 ≤ K_j := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨K_j, hKj_nn, fun {ℰ Q} hℰ hQ hQ_fin {D_Q} hDQ hdist {ι} b => ?_⟩
  intro X P2j D_op
  let Sop := smoothBandOp P.measurable P.bounds
  let W1 : FieldL2C →L[ℂ] FieldL2C := (regionProj ℰᶜ hℰ.compl).comp (transverseProjBand.comp Sop)
  let W2 : FieldL2C →L[ℂ] FieldL2C := (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)).comp Sop
  obtain ⟨hXB, hW1_norm, hW1_P, hW2_norm, hW2_P⟩ := externalOp_decomp_W1_W2 P ℰ hℰ
  have hPiQ := tsum_norm_sq_transverseProjBand_regionProj_eq hQ hQ_fin b
  have hV1 : ∀ c : ℕ,
      Summable (fun i : ι => ‖(W1.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) (b i)‖ ^ 2) ∧
      ∑' i : ι, ‖(W1.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) (b i)‖ ^ 2 ≤
        β₁ c * (volume Q).toReal / D_Q ^ 3 := fun c => by
    have hm : 1 ≤ 2 * c + 1 := by omega
    have hfc := farCut_hs_bound (P.pow hm) (hC_nn _) (hC_spec _ hm).1 hℰ hQ hQ_fin hDQ hdist b
    have heq : ∀ f : FieldL2C,
        (W1.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) f =
          regionProj ℰᶜ hℰ.compl (smoothBandOp (P.pow hm).measurable (P.pow hm).bounds
            (transverseProjBand (regionProj Q hQ f))) := fun f =>
      congrArg (regionProj ℰᶜ hℰ.compl) (transverseProjBand_smoothBandOp_B_pow_apply P c (regionProj Q hQ f))
    simpa only [heq] using hfc
  have hV2 : ∀ c : ℕ,
      Summable (fun i : ι => ‖(W2.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) (b i)‖ ^ 2) ∧
      ∑' i : ι, ‖(W2.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) (b i)‖ ^ 2 ≤
        β₂ c * (volume Q).toReal / D_Q ^ 3 := fun c => by
    have hm : 1 ≤ 2 * c + 1 := by omega
    have hlr := (hC_spec (2 * c + 1) hm).2 hℰ hQ hQ_fin hDQ hdist b
    have heq : ∀ f : FieldL2C,
        (W2.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) f =
          PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (smoothBandOp (P.pow hm).measurable (P.pow hm).bounds
            (transverseProjBand (regionProj Q hQ f))) := fun f => by
      have hinf := opSqrt_lerayRemainderOp_transverseProjInf ℰ hℰ
        (Sop (((smoothBandSqProj P) ^ c) (regionProj Q hQ f)))
      have hband := transverseProjInf_smoothBandOp_eq_band P.measurable P.bounds P.supp_le_pi
        (((smoothBandSqProj P) ^ c) (regionProj Q hQ f))
      calc (W2.comp (((smoothBandSqProj P) ^ c).comp (regionProj Q hQ))) f
          = PaperI.opSqrt (lerayRemainderOp ℰ hℰ) (Sop (((smoothBandSqProj P) ^ c) (regionProj Q hQ f))) := rfl
        _ = PaperI.opSqrt (lerayRemainderOp ℰ hℰ)
              (transverseProjInf (Sop (((smoothBandSqProj P) ^ c) (regionProj Q hQ f)))) := hinf.symm
        _ = PaperI.opSqrt (lerayRemainderOp ℰ hℰ)
              (transverseProjBand (Sop (((smoothBandSqProj P) ^ c) (regionProj Q hQ f)))) :=
            congrArg (PaperI.opSqrt (lerayRemainderOp ℰ hℰ)) hband
        _ = _ := congrArg (PaperI.opSqrt (lerayRemainderOp ℰ hℰ))
            (transverseProjBand_smoothBandOp_B_pow_apply P c (regionProj Q hQ f))
    simpa only [heq] using hlr
  exact trace_diff_pow_bound_abstract b (regionProj Q hQ) X (smoothBandSqProj P)
    ((smoothBandOp P2j.measurable P2j.bounds).comp transverseProjBand) transverseProjBand W1 W2 j
    (smoothBandOp_sq_transverse_pow P hj) (regionProj_adjoint Q hQ)
    (externalOp_adjoint P.measurable P.bounds ℰ hℰ)
    (externalOp_norm_le_one P.measurable P.bounds ℰ hℰ)
    (externalOp_transverseProjBand P.measurable P.bounds P.supp_le_pi ℰ hℰ)
    hW1_norm hW1_P hW2_norm hW2_P hXB
    (by positivity : 0 ≤ π / 3) ENNReal.toReal_nonneg hDQ hPiQ.1 hPiQ.2
    β₁ β₂ (fun c => by dsimp only [β₁]; positivity) (fun c => hC''_nn _) hV1 hV2

/-! ### Section 4: Complete Concrete Proof of Lemma 8.4(ii) (`lem:hardy(ii)`) -/

section Lemma84ii

open scoped Matrix

/-! #### 4.1. Real-Linear External Cube Map `externalDivFreeCubeMap` and Gram Matrix `G'_e` -/

private lemma conjVecFieldL2_restrictLp (Q : Set Vec3) (hQ : MeasurableSet Q) (f : FieldL2C) :
    Foundations.Analysis.Neumann.conjVecFieldL2 (PaperI.restrictLp Vec3C Q hQ f) =
      PaperI.restrictLp Vec3C Q hQ (conjFieldL2 f) := by
  apply Lp.ext
  filter_upwards [Foundations.Analysis.Neumann.conjVecFieldL2_coeFn (PaperI.restrictLp Vec3C Q hQ f),
    PaperI.restrictLp_coeFn_ae hQ f, PaperI.restrictLp_coeFn_ae hQ (conjFieldL2 f),
    ae_restrict_of_ae (conjFieldL2_coeFn_ae f)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

private lemma conjFieldL2_real_linear_comb {M : ℕ} {v : Fin M → FieldL2C}
    (hv_real : ∀ m, conjFieldL2 (v m) = v m) (x : Vec M) :
    conjFieldL2 (∑ m : Fin M, (x m : ℂ) • v m) = ∑ m : Fin M, (x m : ℂ) • v m := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smulₛₗ, Complex.conj_ofReal, hv_real m]

private lemma norm_sq_real_linear_comb_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : ℕ} {v : Fin M → H} (hv : Orthonormal ℂ v) (x : Vec M) :
    ‖∑ m : Fin M, (x m : ℂ) • v m‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : (‖∑ m : Fin M, (x m : ℂ) • v m‖ ^ 2 : ℝ) =
      (⟪∑ m : Fin M, (x m : ℂ) • v m, ∑ n : Fin M, (x n : ℂ) • v n⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, sum_inner, Complex.re_sum, norm_sq_vec]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_sum]
  have hsingle : ∑ n : Fin M, ⟪(x m : ℂ) • v m, (x n : ℂ) • v n⟫_ℂ =
      ⟪(x m : ℂ) • v m, (x m : ℂ) • v m⟫_ℂ :=
    Finset.sum_eq_single m (fun n _ hne => by
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv m n]
      simp [hne.symm]) (fun h => absurd (Finset.mem_univ m) h)
  rw [hsingle, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv m m]
  simp only [↓reduceIte, Complex.conj_ofReal, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

private lemma coe_smul_lp_vec3C (Q : Set Vec3) (r : ℝ) (f : Lp Vec3C 2 (volume.restrict Q)) :
    (r : ℂ) • f = r • f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r : ℂ) f, Lp.coeFn_smul r f] with x h1 h2
  rw [h1, h2]
  ext j
  simp [Complex.real_smul]

private def externalDivFreeCubeMapLM {M : ℕ} (v : Fin M → FieldL2C) (c : Vec3)
    {s : ℝ} (hs : 0 < s) :
    Vec M →ₗ[ℝ] Lp Vec3 2 (volume.restrict (openCube c s)) where
  toFun x :=
    PaperI.reVecFieldL2 (openCube c s)
      (Foundations.Analysis.Neumann.divFreeProjCube c hs
        (PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
          (∑ m : Fin M, (x m : ℂ) • v m)))
  map_add' x y := by
    have hsum : (∑ m : Fin M, ((x + y) m : ℂ) • v m) =
        (∑ m : Fin M, (x m : ℂ) • v m) + ∑ m : Fin M, (y m : ℂ) • v m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [PiLp.add_apply, Complex.ofReal_add, add_smul]
    have h1 : PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
        (∑ m : Fin M, ((x + y) m : ℂ) • v m) =
        PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
          (∑ m : Fin M, (x m : ℂ) • v m) +
        PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
          (∑ m : Fin M, (y m : ℂ) • v m) := by
      rw [hsum, map_add]
    have h2 : Foundations.Analysis.Neumann.divFreeProjCube c hs
        (PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
          (∑ m : Fin M, ((x + y) m : ℂ) • v m)) =
        Foundations.Analysis.Neumann.divFreeProjCube c hs
          (PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
            (∑ m : Fin M, (x m : ℂ) • v m)) +
        Foundations.Analysis.Neumann.divFreeProjCube c hs
          (PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
            (∑ m : Fin M, (y m : ℂ) • v m)) := by
      rw [h1]
      exact map_add (Foundations.Analysis.Neumann.divFreeProjCube c hs) _ _
    rw [h2]
    exact map_add (PaperI.reVecFieldL2 (openCube c s)) _ _
  map_smul' r x := by
    have hsmul : (∑ m : Fin M, ((r • x) m : ℂ) • v m) =
        (r : ℂ) • ∑ m : Fin M, (x m : ℂ) • v m := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
    have h1 : PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
        (∑ m : Fin M, ((r • x) m : ℂ) • v m) =
        (r : ℂ) • PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
          (∑ m : Fin M, (x m : ℂ) • v m) := by
      rw [hsmul, map_smul]
    have h2 : Foundations.Analysis.Neumann.divFreeProjCube c hs
        (PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
          (∑ m : Fin M, ((r • x) m : ℂ) • v m)) =
        (r : ℂ) • Foundations.Analysis.Neumann.divFreeProjCube c hs
          (PaperI.restrictLp Vec3C (openCube c s) (measurableSet_openCube c s)
            (∑ m : Fin M, (x m : ℂ) • v m)) := by
      rw [h1]
      exact map_smul (Foundations.Analysis.Neumann.divFreeProjCube c hs) (r : ℂ) _
    rw [h2, RingHom.id_apply, coe_smul_lp_vec3C]
    exact map_smul (PaperI.reVecFieldL2 (openCube c s)) r _

/-- Real continuous linear map `L : ℝ^M →L[ℝ] L²(Q; ℝ³)` sending external mode coordinates `x`
to the gauge-projected divergence-free field `P'_Q (1_Q ∑_m x_m v_m)` on `Q = openCube c s`. -/
def externalDivFreeCubeMap {M : ℕ} (v : Fin M → FieldL2C) (c : Vec3) {s : ℝ} (hs : 0 < s) :
    Vec M →L[ℝ] Lp Vec3 2 (volume.restrict (openCube c s)) :=
  (externalDivFreeCubeMapLM v c hs).toContinuousLinearMap

/-- Exact Pythagorean squared-norm formula for `externalDivFreeCubeMap` on real eigenbases. -/
lemma externalDivFreeCubeMap_norm_sq {M : ℕ} {v : Fin M → FieldL2C}
    (hv_real : ∀ m, conjFieldL2 (v m) = v m) (c : Vec3) {s : ℝ} (hs : 0 < s) (x : Vec M) :
    ‖externalDivFreeCubeMap v c hs x‖ ^ 2 =
      ‖regionProj (openCube c s) (measurableSet_openCube c s) (∑ m : Fin M, (x m : ℂ) • v m)‖ ^ 2 -
        ‖PaperI.extGradProjCube c hs (∑ m : Fin M, (x m : ℂ) • v m)‖ ^ 2 := by
  let Q := openCube c s
  have hQ : MeasurableSet Q := measurableSet_openCube c s
  let u : FieldL2C := ∑ m : Fin M, (x m : ℂ) • v m
  have hu_real : conjFieldL2 u = u := conjFieldL2_real_linear_comb hv_real x
  have hres_real : Foundations.Analysis.Neumann.conjVecFieldL2 (PaperI.restrictLp Vec3C Q hQ u) =
      PaperI.restrictLp Vec3C Q hQ u := by
    rw [conjVecFieldL2_restrictLp Q hQ u, hu_real]
  have hdiv_real : Foundations.Analysis.Neumann.conjVecFieldL2
      (Foundations.Analysis.Neumann.divFreeProjCube c hs (PaperI.restrictLp Vec3C Q hQ u)) =
      Foundations.Analysis.Neumann.divFreeProjCube c hs (PaperI.restrictLp Vec3C Q hQ u) :=
    Foundations.Analysis.Neumann.isReal_divFreeProjCube_of_conj_eq c hs hres_real
  have hnorm_re : ‖externalDivFreeCubeMap v c hs x‖ =
      ‖Foundations.Analysis.Neumann.divFreeProjCube c hs (PaperI.restrictLp Vec3C Q hQ u)‖ :=
    PaperI.norm_reVecFieldL2_of_conj_eq hdiv_real
  have hpyth := Foundations.Analysis.Neumann.pythagoras_helmholtzCube c hs
    (PaperI.restrictLp Vec3C Q hQ u)
  have hres_norm : ‖PaperI.restrictLp Vec3C Q hQ u‖ = ‖regionProj Q hQ u‖ := by
    rw [← PaperI.norm_extZeroLp hQ]
    have hcomp := congrArg (fun T => T u) (PaperI.extZeroLp_comp_restrictLp_vec3C hQ)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [hcomp, ← regionProj_eq_indicatorMulOp]
  have hgrad_norm : ‖Foundations.Analysis.Neumann.gradProjCube c hs (PaperI.restrictLp Vec3C Q hQ u)‖ =
      ‖PaperI.extGradProjCube c hs u‖ :=
    (PaperI.norm_extZeroLp hQ _).symm
  change ‖PaperI.restrictLp Vec3C Q hQ u‖ ^ 2 =
    ‖Foundations.Analysis.Neumann.gradProjCube c hs (PaperI.restrictLp Vec3C Q hQ u)‖ ^ 2 +
      ‖Foundations.Analysis.Neumann.divFreeProjCube c hs (PaperI.restrictLp Vec3C Q hQ u)‖ ^ 2 at hpyth
  rw [hnorm_re]
  rw [hres_norm, hgrad_norm] at hpyth
  linarith

lemma externalDivFreeCubeMap_stdBasis_norm_sq {M : ℕ} {v : Fin M → FieldL2C}
    (hv_real : ∀ m, conjFieldL2 (v m) = v m) (c : Vec3) {s : ℝ} (hs : 0 < s) (m : Fin M) :
    ‖externalDivFreeCubeMap v c hs (stdBasis m)‖ ^ 2 =
      ‖regionProj (openCube c s) (measurableSet_openCube c s) (v m)‖ ^ 2 -
        ‖PaperI.extGradProjCube c hs (v m)‖ ^ 2 := by
  have hsum : (∑ n : Fin M, ((stdBasis m n : ℝ) : ℂ) • v n) = v m := by
    rw [Finset.sum_eq_single m (fun n _ hne => by simp [stdBasis_apply, hne])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp [stdBasis_apply]
  simpa only [hsum] using externalDivFreeCubeMap_norm_sq hv_real c hs (stdBasis m)

/-- Contraction bound `‖externalDivFreeCubeMap v c hs‖ ≤ 1` (`appB_cited.tex:61`). -/
lemma norm_externalDivFreeCubeMap_le_one {M : ℕ} {v : Fin M → FieldL2C}
    (hv_orth : Orthonormal ℂ v) (hv_real : ∀ m, conjFieldL2 (v m) = v m)
    (c : Vec3) {s : ℝ} (hs : 0 < s) :
    ‖externalDivFreeCubeMap v c hs‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖externalDivFreeCubeMap v c hs x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [externalDivFreeCubeMap_norm_sq hv_real c hs x]
    have hreg : ‖regionProj (openCube c s) (measurableSet_openCube c s) (∑ m : Fin M, (x m : ℂ) • v m)‖ ≤
        ‖∑ m : Fin M, (x m : ℂ) • v m‖ := by
      have h1 : ‖regionProj (openCube c s) (measurableSet_openCube c s)‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc ‖regionProj (openCube c s) (measurableSet_openCube c s) _‖
          ≤ ‖regionProj (openCube c s) (measurableSet_openCube c s)‖ * ‖_‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖_‖ := one_mul _
    have hreg_sq : ‖regionProj (openCube c s) (measurableSet_openCube c s) (∑ m : Fin M, (x m : ℂ) • v m)‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
      rw [← norm_sq_real_linear_comb_orthonormal hv_orth x]
      exact pow_le_pow_left₀ (norm_nonneg _) hreg 2
    linarith [sq_nonneg ‖PaperI.extGradProjCube c hs (∑ m : Fin M, (x m : ℂ) • v m)‖]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Real symmetric Gram matrix `G'_e(m, n) := ⟪L e_m, L e_n⟫_ℝ` of the divergence-free
external cube map (`sec5_surgery.tex:41-46`, `appB_cited.tex:60-64`). -/
def externalDivFreeGram {M : ℕ} (v : Fin M → FieldL2C) (c : Vec3) {s : ℝ} (hs : 0 < s) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m n =>
    ⟪externalDivFreeCubeMap v c hs (stdBasis m), externalDivFreeCubeMap v c hs (stdBasis n)⟫_ℝ

lemma externalDivFreeGram_isHermitian {M : ℕ} (v : Fin M → FieldL2C) (c : Vec3)
    {s : ℝ} (hs : 0 < s) :
    (externalDivFreeGram v c hs).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, star_trivial, externalDivFreeGram, Matrix.of_apply]
  exact real_inner_comm _ _

lemma externalDivFreeGram_quadForm {M : ℕ} (v : Fin M → FieldL2C) (c : Vec3)
    {s : ℝ} (hs : 0 < s) (x : Vec M) :
    dotProduct x.ofLp (externalDivFreeGram v c hs *ᵥ x.ofLp) =
      ‖externalDivFreeCubeMap v c hs x‖ ^ 2 := by
  let L := externalDivFreeCubeMap v c hs
  have hx : L x = ∑ m : Fin M, x m • L (stdBasis m) := by
    conv_lhs => rw [vec_eq_sum_stdBasis x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => map_smul L (x m) (stdBasis m)
  rw [← real_inner_self_eq_norm_sq, hx, sum_inner]
  simp only [dotProduct, Matrix.mulVec, externalDivFreeGram, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [L]
  rw [inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_trivial]
  ring

lemma externalDivFreeGram_posSemidef {M : ℕ} (v : Fin M → FieldL2C) (c : Vec3)
    {s : ℝ} (hs : 0 < s) :
    (externalDivFreeGram v c hs).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (externalDivFreeGram_isHermitian v c hs)
    fun x => ?_
  have h := externalDivFreeGram_quadForm v c hs (WithLp.toLp 2 x)
  rw [show (WithLp.toLp 2 x).ofLp = x from rfl] at h
  simp only [star_trivial]
  rw [h]; exact sq_nonneg _

lemma externalDivFreeGram_le_one {M : ℕ} {v : Fin M → FieldL2C}
    (hv_orth : Orthonormal ℂ v) (hv_real : ∀ m, conjFieldL2 (v m) = v m)
    (c : Vec3) {s : ℝ} (hs : 0 < s) (x : Vec M) :
    dotProduct x.ofLp (externalDivFreeGram v c hs *ᵥ x.ofLp) ≤ ‖x‖ ^ 2 := by
  rw [externalDivFreeGram_quadForm]
  have h1 : ‖externalDivFreeCubeMap v c hs x‖ ≤ ‖x‖ := by
    calc ‖externalDivFreeCubeMap v c hs x‖
        ≤ ‖externalDivFreeCubeMap v c hs‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_externalDivFreeCubeMap_le_one hv_orth hv_real c hs)
          (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Exact trace decomposition (`appB_cited.tex:62`):
`tr G'_e = trGram L = ∑_m ‖1_Q v_m‖² - ∑_m ‖P_{∇,Q} v_m‖²`. -/
lemma externalDivFreeGram_trace_eq {M : ℕ} {v : Fin M → FieldL2C}
    (hv_real : ∀ m, conjFieldL2 (v m) = v m) (c : Vec3) {s : ℝ} (hs : 0 < s) :
    (externalDivFreeGram v c hs).trace = trGram (externalDivFreeCubeMap v c hs) ∧
    (externalDivFreeGram v c hs).trace =
      (∑ m : Fin M, ‖regionProj (openCube c s) (measurableSet_openCube c s) (v m)‖ ^ 2) -
        (∑ m : Fin M, ‖PaperI.extGradProjCube c hs (v m)‖ ^ 2) := by
  have htr : (externalDivFreeGram v c hs).trace = trGram (externalDivFreeCubeMap v c hs) := by
    simp only [Matrix.trace, Matrix.diag, externalDivFreeGram, Matrix.of_apply, trGram]
    refine Finset.sum_congr rfl fun m _ => real_inner_self_eq_norm_sq _
  refine ⟨htr, ?_⟩
  rw [htr, trGram, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => externalDivFreeCubeMap_stdBasis_norm_sq hv_real c hs m

/-! #### 4.2. Polymorphic Finite-Rank Trace Formula and Boundary Bound `tr(P_{∇,Q} P_{W_ext} P_{∇,Q}) ≤ 20 |∂Q|` -/

private lemma sum_norm_sq_apply_orthonormal_eq_tsum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : ℕ} {v : Fin M → H} (hv : Orthonormal ℂ v)
    (W : Submodule ℂ H) [CompleteSpace W]
    (hproj : ∀ f : H, projCLM W f = ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m)
    (A : H →L[ℂ] H) (hA : A.adjoint = A)
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    Summable (fun i : ι => (⟪A (b i), projCLM W (A (b i))⟫_ℂ).re) ∧
    (∑' i : ι, (⟪A (b i), projCLM W (A (b i))⟫_ℂ).re) = ∑ m : Fin M, ‖A (v m)‖ ^ 2 ∧
    (∑' i : ι, ENNReal.ofReal (‖projCLM W (A (b i))‖ ^ 2) =
      ENNReal.ofReal (∑ m : Fin M, ‖A (v m)‖ ^ 2)) := by
  have hnorm_sum : ∀ u : H, ‖projCLM W u‖ ^ 2 = ∑ m : Fin M, ‖⟪v m, u⟫_ℂ‖ ^ 2 := fun u => by
    have h1 : (‖projCLM W u‖ ^ 2 : ℝ) = (⟪projCLM W u, projCLM W u⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [h1, hproj u, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    have hsingle : ∑ n : Fin M, ⟪⟪v m, u⟫_ℂ • v m, ⟪v n, u⟫_ℂ • v n⟫_ℂ =
        ⟪⟪v m, u⟫_ℂ • v m, ⟪v m, u⟫_ℂ • v m⟫_ℂ :=
      Finset.sum_eq_single m (fun n _ hne => by
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv m n]
        simp [hne.symm]) (fun h => absurd (Finset.mem_univ m) h)
    rw [hsingle, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hv m m]
    simp only [↓reduceIte, mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hre_eq : ∀ u : H, (⟪u, projCLM W u⟫_ℂ).re = ‖projCLM W u‖ ^ 2 := fun u => by
    rw [hnorm_sum u, hproj u, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_right, ← inner_conj_symm u (v m), Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have henn : ∑' i : ι, ENNReal.ofReal (‖projCLM W (A (b i))‖ ^ 2) =
      ENNReal.ofReal (∑ m : Fin M, ‖A (v m)‖ ^ 2) := by
    have hpt : ∀ i : ι, ENNReal.ofReal (‖projCLM W (A (b i))‖ ^ 2) =
        ∑ m : Fin M, ENNReal.ofReal (‖⟪b i, A (v m)⟫_ℂ‖ ^ 2) := fun i => by
      rw [hnorm_sum (A (b i)), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hadj : ⟪v m, A (b i)⟫_ℂ = ⟪A (v m), b i⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hA]
      rw [hadj, norm_inner_symm]
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum fun m _ => ENNReal.summable,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact PaperI.parseval_ennreal b (A (v m))
  have hR_nn : 0 ≤ ∑ m : Fin M, ‖A (v m)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : Summable (fun i : ι => ‖projCLM W (A (b i))‖ ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := ∑ m : Fin M, ‖A (v m)‖ ^ 2) fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s, ‖projCLM W (A (b i))‖ ^ 2) ≤
        ENNReal.ofReal (∑ m : Fin M, ‖A (v m)‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← henn]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 h1
  have htsum : ∑' i : ι, ‖projCLM W (A (b i))‖ ^ 2 = ∑ m : Fin M, ‖A (v m)‖ ^ 2 := by
    have h1 := henn
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) hR_nn).1 h1
  simp_rw [hre_eq]
  exact ⟨hsum, htsum, henn⟩

/-- Every element in the range of `P_{W_ext}` is band-limited transverse, so
`‖P_{W_ext} f‖ ≤ ‖Π f‖` for all `f ∈ FieldL2C`. -/
lemma norm_externalProj_le_transverseProjBand {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (f : FieldL2C) :
    ‖externalProj hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ f‖ ≤ ‖transverseProjBand f‖ := by
  let _ : CompleteSpace (externalSubspace hS_m hS_bd ℰ hℰ t₀) :=
    completeSpace_externalSubspace hS_m hS_bd hS_supp hℰ hℰ_fin ht₀
  obtain ⟨M, v, μ, _, _, hμ, hv_eig, _, _, hproj⟩ :=
    externalOp_real_orthonormal_eigenbasis hS_m hS_bd hS_supp hℰ hℰ_fin ht₀
  have hv_pi : ∀ m : Fin M, transverseProjBand (v m) = v m := fun m => by
    have h1 : transverseProjBand (externalOp hS_m hS_bd ℰ hℰ (v m)) =
        externalOp hS_m hS_bd ℰ hℰ (v m) :=
      transverseProjBand_externalOp hS_m hS_bd hS_supp ℰ hℰ (v m)
    rw [hv_eig m, map_smul] at h1
    have hne : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lt_of_lt_of_le ht₀ (hμ m).1).ne'
    exact smul_right_injective FieldL2C hne h1
  have hcomp : externalProj hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ f =
      externalProj hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ (transverseProjBand f) := by
    change projCLM (externalSubspace hS_m hS_bd ℰ hℰ t₀) f =
      projCLM (externalSubspace hS_m hS_bd ℰ hℰ t₀) (transverseProjBand f)
    rw [hproj f, hproj (transverseProjBand f)]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left, transverseProjBand_adjoint, hv_pi m]
  rw [hcomp]
  exact projCLM_norm_le (externalSubspace hS_m hS_bd ℰ hℰ t₀) (transverseProjBand f)

private lemma adjoint_comp_idem_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P A : H →L[ℂ] H) (hP_adj : P.adjoint = P) (hP_id : P.comp P = P) (hA_adj : A.adjoint = A) :
    (P.comp A).adjoint.comp (P.comp A) = A.comp (P.comp A) := by
  rw [adjoint_comp_two_self P A hP_adj hA_adj]
  ext1 f
  have h1 := congrArg (fun T => T (A f)) hP_id
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  exact congrArg A h1

/-- **Boundary-term bound (`appB_cited.tex:63-64`)** via `PaperI.paperI_corollary_6_7_a`:
`∑_m ‖P_{∇,Q} v_m‖² = tr(P_{∇,Q} P_{W_ext} P_{∇,Q}) ≤ tr(P_{∇,Q} Π P_{∇,Q}) ≤ 20 * (6 s²)`
for every cube `Q = openCube c s` with `s ≥ 1`. -/
theorem sum_norm_sq_extGradProjCube_eigenbasis_le {S : ℝ → ℝ} (hS_m : Measurable S)
    (hS_bd : ∀ r, 0 ≤ S r ∧ S r ≤ 1) (hS_supp : ∀ r, π < r → S r = 0)
    {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    {M : ℕ} {v : Fin M → FieldL2C} (hv_orth : Orthonormal ℂ v)
    (hv_proj : ∀ f : FieldL2C, externalProj hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ f =
      ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m)
    (c : Vec3) {s : ℝ} (hs : 1 ≤ s) :
    let hs0 : 0 < s := by linarith
    ∑ m : Fin M, ‖PaperI.extGradProjCube c hs0 (v m)‖ ^ 2 ≤ 20 * (6 * s ^ 2) := by
  intro hs0
  let _ : CompleteSpace (externalSubspace hS_m hS_bd ℰ hℰ t₀) :=
    completeSpace_externalSubspace hS_m hS_bd hS_supp hℰ hℰ_fin ht₀
  obtain ⟨ι₁, ⟨bQ⟩⟩ := exists_hilbertBasis ℂ (Foundations.Analysis.Neumann.VecFieldL2 (openCube c s))
  obtain ⟨b⟩ := exists_countableFieldL2Basis
  have htr_W := (sum_norm_sq_apply_orthonormal_eq_tsum hv_orth
    (externalSubspace hS_m hS_bd ℰ hℰ t₀) hv_proj
    (PaperI.extGradProjCube c hs0) (PaperI.extGradProjCube_adjoint c hs0) b).2.2
  have hcomp_grad : (transverseProjBand.comp (PaperI.extGradProjCube c hs0)).adjoint.comp
      (transverseProjBand.comp (PaperI.extGradProjCube c hs0)) =
      (PaperI.extGradProjCube c hs0).comp (PaperI.bandProjR3.comp (PaperI.extGradProjCube c hs0)) := by
    rw [adjoint_comp_idem_self transverseProjBand (PaperI.extGradProjCube c hs0)
      transverseProjBand_adjoint transverseProjBand_comp_self (PaperI.extGradProjCube_adjoint c hs0),
      transverseProjBand_eq_bandProjR3]
  have hcor := (PaperI.paperI_corollary_6_7_a c hs bQ b).2
  have htr_Pi : ∑' i, ENNReal.ofReal (‖transverseProjBand (PaperI.extGradProjCube c hs0 (b i))‖ ^ 2) ≤
      ENNReal.ofReal (20 * (6 * s ^ 2)) := by
    have h1 := PaperI.opTrace_adjoint_comp_eq_tsum_norm_sq b
      (transverseProjBand.comp (PaperI.extGradProjCube c hs0))
    rw [hcomp_grad] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← h1]
    exact hcor.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hle_enn : ENNReal.ofReal (∑ m : Fin M, ‖PaperI.extGradProjCube c hs0 (v m)‖ ^ 2) ≤
      ENNReal.ofReal (20 * (6 * s ^ 2)) := by
    rw [← htr_W]
    refine (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_).trans htr_Pi
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_externalProj_le_transverseProjBand hS_m hS_bd hS_supp hℰ hℰ_fin ht₀ _) 2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_enn

/-! #### 4.3. General Polynomial Trace Lower Bound (`appB_cited.tex:64-82`) -/

private lemma polyOnBandGen_re_inner_expand {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : ℝ[X]) (P_band X Q_op : H →L[ℂ] H)
    (hQ_adj : Q_op.adjoint = Q_op) (hP_adj : P_band.adjoint = P_band)
    (hP_id : P_band.comp P_band = P_band)
    (S_even : ℕ → H →L[ℂ] H) (u : H) :
    (⟪Q_op u, polyOnBandGen p P_band X (Q_op u)⟫_ℂ).re =
      p.coeff 0 * ‖P_band (Q_op u)‖ ^ 2 +
      ∑ j ∈ Finset.Icc 1 p.natDegree, p.coeff j *
        ((⟪u, (Q_op.comp ((S_even j).comp Q_op)) u⟫_ℂ).re +
         (⟪u, (Q_op.comp ((X ^ j - S_even j).comp Q_op)) u⟫_ℂ).re) := by
  dsimp only [polyOnBandGen]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, inner_add_right,
    inner_smul_right, inner_sum, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  · congr 1
    have hfac : P_band = P_band.adjoint.comp P_band := by rw [hP_adj, hP_id]
    conv_lhs => rw [hfac]
    exact re_inner_adjoint_comp_self P_band (Q_op u)
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hQ1 : ⟪u, (Q_op.comp ((S_even j).comp Q_op)) u⟫_ℂ = ⟪Q_op u, S_even j (Q_op u)⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, hQ_adj]
    have hQ2 : ⟪u, (Q_op.comp ((X ^ j - S_even j).comp Q_op)) u⟫_ℂ =
        ⟪Q_op u, (X ^ j) (Q_op u)⟫_ℂ - ⟪Q_op u, S_even j (Q_op u)⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, hQ_adj, sub_apply, inner_sub_right]
    rw [hQ1, hQ2, Complex.sub_re]; ring

private lemma ballAvg_poly_eval_sq (P : RadialBandProfile) (p : ℝ[X]) :
    ballAvg (fun r => p.eval (P.S r ^ 2)) =
      p.coeff 0 + ∑ j ∈ Finset.Icc 1 p.natDegree, p.coeff j * ballAvg (fun r => P.S r ^ (2 * j)) := by
  have hint_j : ∀ j : ℕ, IntegrableOn (fun k : Vec3 => p.coeff j * P.S ‖k‖ ^ (2 * j))
      (Metric.ball (0 : Vec3) π) volume := fun j => by
    refine (integrableOn_const (C := |p.coeff j|) measure_ball_lt_top.ne).mono' ?_
      (ae_of_all _ fun k => ?_)
    · exact (measurable_const.mul ((P.measurable.comp continuous_norm.measurable).pow_const _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (P.bounds ‖k‖).1 _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (P.bounds ‖k‖).1 (P.bounds ‖k‖).2)
  have hpt : (fun r : ℝ => p.eval (P.S r ^ 2)) =
      fun r => p.coeff 0 + ∑ j ∈ Finset.Icc 1 p.natDegree, p.coeff j * P.S r ^ (2 * j) := by
    ext r
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    simp only [pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul]
  rw [hpt,
    ballAvg_add (g₁ := fun _ => p.coeff 0)
      (g₂ := fun r => ∑ j ∈ Finset.Icc 1 p.natDegree, p.coeff j * P.S r ^ (2 * j))
      (integrableOn_const measure_ball_lt_top.ne)
      (integrable_finsetSum _ fun j _ => hint_j j),
    ballAvg_const]
  congr 1
  unfold ballAvg
  rw [integral_finsetSum _ fun j _ => hint_j j, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mul_div_assoc]

private lemma mul_add_tsum_ge_of_abs_le {ι : Type*} {f g : ι → ℝ} {c M E : ℝ}
    (hf : Summable f) (hg : Summable g) (hM : ∑' i, f i = M) (hE : |∑' i, g i| ≤ E) :
    Summable (fun i => c * (f i + g i)) ∧
    c * M - |c| * E ≤ ∑' i, c * (f i + g i) := by
  refine ⟨(hf.add hg).mul_left c, ?_⟩
  rw [tsum_mul_left, hf.tsum_add hg, hM, mul_add]
  have h1 : -(|c| * |∑' i, g i|) ≤ c * ∑' i, g i := by
    rw [← abs_mul]; exact neg_abs_le _
  have h2 : |c| * |∑' i, g i| ≤ |c| * E := mul_le_mul_of_nonneg_left hE (abs_nonneg c)
  linarith

private lemma comp_comp_assoc_congr {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q_op B S T : H →L[ℂ] H} (hB : B = S.comp T) :
    Q_op.comp (B.comp Q_op) = Q_op.comp (S.comp (T.comp Q_op)) := by
  rw [hB]; ext1 f; rfl

private lemma comp_sub_comp_congr {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q_op A B₁ B₂ : H →L[ℂ] H} (hB : B₁ = B₂) :
    Q_op.comp ((A - B₁).comp Q_op) = Q_op.comp ((A - B₂).comp Q_op) := by
  rw [hB]

private lemma tsum_add_finsetSum_ge {ι : Type*} {s : Finset ℕ}
    {g f₀ : ι → ℝ} {f : ℕ → ι → ℝ} {M₀ : ℝ} {L : ℕ → ℝ}
    (hg : g = fun i => f₀ i + ∑ j ∈ s, f j i)
    (hf₀ : Summable f₀) (hM₀ : ∑' i, f₀ i = M₀)
    (hf : ∀ j ∈ s, Summable (f j)) (hL : ∀ j ∈ s, L j ≤ ∑' i, f j i) :
    M₀ + ∑ j ∈ s, L j ≤ ∑' i, g i := by
  rw [hg, hf₀.tsum_add (summable_sum hf), hM₀, Summable.tsum_finsetSum hf]
  exact add_le_add le_rfl (Finset.sum_le_sum hL)

/-- **General polynomial trace lower bound (`appB_cited.tex:64-82`)**:
for any radial profile `P`, `t₀ > 0`, and real polynomial `p` with `p ≤ 1_{[t₀, 1]}` on `[0, 1]`,
there exists a constant `C_p ≥ 0` depending ONLY on `(P, p)` such that for every measurable
finite-volume `ℰ`, every cube `Q = openCube c s` with `s ≥ 1` at distance `≥ D_Q > 0` from `ℰᶜ`,
and every real orthonormal eigenbasis `v` of `W_ext`:
`tr G'_e ≥ (π / 3) s³ (⟨p(S²)⟩ - C_p D_Q^{-3/2}) - 20 (6 s²)`. -/
theorem paperII_lemma_8_4_ii_poly (P : RadialBandProfile) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {p : ℝ[X]} (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.eval t ≤ if t₀ ≤ t then 1 else 0) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
        (c : Vec3) {s : ℝ} (hs : 1 ≤ s) {D_Q : ℝ} (hDQ : 0 < D_Q)
        (_hdist : ∀ y ∈ openCube c s, ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖)
        {M : ℕ} {v : Fin M → FieldL2C} (_hv_orth : Orthonormal ℂ v)
        (_hv_real : ∀ m, conjFieldL2 (v m) = v m)
        (_hv_proj : ∀ f : FieldL2C,
          externalProj P.measurable P.bounds P.supp_le_pi hℰ hℰ_fin ht₀ f =
            ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m),
        let hs0 : 0 < s := by linarith
        (π / 3) * s ^ 3 * (ballAvg (fun r => p.eval (P.S r ^ 2)) - C_p * D_Q ^ (-(3 : ℝ) / 2)) -
          20 * (6 * s ^ 2) ≤ (externalDivFreeGram v c hs0).trace := by
  have hex_K : ∀ j : ℕ, ∃ K_j : ℝ, 0 ≤ K_j ∧
      (∀ (hj : 1 ≤ j) {ℰ Q : Set Vec3} (hℰ : MeasurableSet ℰ) (hQ : MeasurableSet Q)
        (_hQ_fin : volume Q < ⊤) {D_Q : ℝ} (_hDQ : 0 < D_Q)
        (_hdist : ∀ y ∈ Q, ∀ x ∈ ℰᶜ, D_Q ≤ ‖x - y‖)
        {ι : Type} (b : HilbertBasis ι ℂ FieldL2C),
        let X := externalOp P.measurable P.bounds ℰ hℰ
        let P2j := P.pow (by omega : 1 ≤ 2 * j)
        let D_op := (regionProj Q hQ).comp ((X ^ j - (smoothBandOp P2j.measurable P2j.bounds).comp
          transverseProjBand).comp (regionProj Q hQ))
        Summable (fun i : ι => (⟪b i, D_op (b i)⟫_ℂ).re) ∧
        |∑' i : ι, (⟪b i, D_op (b i)⟫_ℂ).re| ≤ K_j * (volume Q).toReal * D_Q ^ (-(3 : ℝ) / 2)) := fun j => by
    by_cases hj : 1 ≤ j
    · obtain ⟨K_j, hK_nn, hK⟩ := trace_diff_externalOp_pow_bound.{0} P hj
      exact ⟨K_j, hK_nn, fun _ {ℰ Q} hℰ hQ hQ_fin {D_Q} hDQ hdist {ι} b =>
        hK hℰ hQ hQ_fin hDQ hdist b⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose K_f hK_nn hK_spec using hex_K
  let C_p : ℝ := (3 / π) * ∑ j ∈ Finset.Icc 1 p.natDegree, |p.coeff j| * K_f j
  have hCp_nn : 0 ≤ C_p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hK_nn j))
  refine ⟨C_p, hCp_nn, fun {ℰ} hℰ hℰ_fin c {s} hs {D_Q} hDQ hdist {M} {v} hv_orth hv_real hv_proj => ?_⟩
  intro hs0
  let _ : CompleteSpace (externalSubspace P.measurable P.bounds ℰ hℰ t₀) :=
    completeSpace_externalSubspace P.measurable P.bounds P.supp_le_pi hℰ hℰ_fin ht₀
  let Q := openCube c s
  have hQ : MeasurableSet Q := measurableSet_openCube c s
  have hQ_fin : volume Q < ⊤ := volume_openCube_lt_top c s
  have hvolQ : (volume Q).toReal = s ^ 3 := by
    rw [volume_openCube c hs0.le, ENNReal.toReal_ofReal (pow_nonneg hs0.le 3)]
  obtain ⟨b⟩ := exists_countableFieldL2Basis
  let X := externalOp P.measurable P.bounds ℰ hℰ
  let S_even : ℕ → FieldL2C →L[ℂ] FieldL2C := fun j =>
    if hj : 1 ≤ j then
      (smoothBandOp (P.pow (by omega : 1 ≤ 2 * j)).measurable
        (P.pow (by omega : 1 ≤ 2 * j)).bounds).comp transverseProjBand
    else 0
  have hPiQ := tsum_norm_sq_transverseProjBand_regionProj_eq hQ hQ_fin b
  rw [hvolQ] at hPiQ
  have htr_reg := sum_norm_sq_apply_orthonormal_eq_tsum hv_orth
    (externalSubspace P.measurable P.bounds ℰ hℰ t₀) hv_proj
    (regionProj Q hQ) (regionProj_adjoint Q hQ) b
  let f₀ := fun i => p.coeff 0 * ‖transverseProjBand (regionProj Q hQ (b i))‖ ^ 2
  let f_term := fun j i => p.coeff j *
    ((⟪b i, ((regionProj Q hQ).comp ((S_even j).comp (regionProj Q hQ))) (b i)⟫_ℂ).re +
     (⟪b i, ((regionProj Q hQ).comp ((X ^ j - S_even j).comp (regionProj Q hQ))) (b i)⟫_ℂ).re)
  have hterm_j : ∀ j ∈ Finset.Icc 1 p.natDegree,
      Summable (f_term j) ∧
      (π / 3) * s ^ 3 * (p.coeff j * ballAvg (fun r => P.S r ^ (2 * j))) -
          |p.coeff j| * K_f j * s ^ 3 * D_Q ^ (-(3 : ℝ) / 2) ≤
        ∑' i, f_term j i := fun j hj_mem => by
    have hj : 1 ≤ j := (Finset.mem_Icc.1 hj_mem).1
    let P2j := P.pow (by omega : 1 ≤ 2 * j)
    have hSj : S_even j = (smoothBandOp P2j.measurable P2j.bounds).comp transverseProjBand := by
      simp only [S_even, hj, ↓reduceDIte, P2j]
    have hmain := tsum_re_inner_smoothBand_even_pow_eq P hj hQ hQ_fin b
    have herr := hK_spec j hj hℰ hQ hQ_fin hDQ hdist b
    rw [hvolQ] at hmain herr
    have hM_eq := comp_comp_assoc_congr (Q_op := regionProj Q hQ) hSj
    have hD_eq := comp_sub_comp_congr (Q_op := regionProj Q hQ) (A := X ^ j) hSj
    have hstep := mul_add_tsum_ge_of_abs_le (c := p.coeff j) hmain.1 herr.1 hmain.2 herr.2
    have hsc : p.coeff j * ((π / 3) * s ^ 3 * ballAvg (fun r => P.S r ^ (2 * j))) -
        |p.coeff j| * (K_f j * s ^ 3 * D_Q ^ (-(3 : ℝ) / 2)) =
        (π / 3) * s ^ 3 * (p.coeff j * ballAvg (fun r => P.S r ^ (2 * j))) -
        |p.coeff j| * K_f j * s ^ 3 * D_Q ^ (-(3 : ℝ) / 2) := by ring
    rw [hsc] at hstep
    dsimp only [f_term]
    rw [hM_eq, hD_eq]
    exact hstep
  have hrew : (fun i => (⟪regionProj Q hQ (b i), polyOnBand p X (regionProj Q hQ (b i))⟫_ℂ).re) =
      fun i => f₀ i + ∑ j ∈ Finset.Icc 1 p.natDegree, f_term j i := by
    ext i
    exact polyOnBandGen_re_inner_expand p transverseProjBand X (regionProj Q hQ)
      (regionProj_adjoint Q hQ) transverseProjBand_adjoint transverseProjBand_comp_self S_even (b i)
  have hsum_poly : Summable (fun i => (⟪regionProj Q hQ (b i), polyOnBand p X (regionProj Q hQ (b i))⟫_ℂ).re) := by
    rw [hrew]
    exact (hPiQ.1.mul_left (p.coeff 0)).add (summable_sum fun j hj => (hterm_j j hj).1)
  have hreg_ge : (π / 3) * s ^ 3 * (ballAvg (fun r => p.eval (P.S r ^ 2)) - C_p * D_Q ^ (-(3 : ℝ) / 2)) ≤
      ∑ m : Fin M, ‖regionProj Q hQ (v m)‖ ^ 2 := by
    rw [← htr_reg.2.1]
    have hts_le : ∑' i, (⟪regionProj Q hQ (b i), polyOnBand p X (regionProj Q hQ (b i))⟫_ℂ).re ≤
        ∑' i, (⟪regionProj Q hQ (b i), projCLM (externalSubspace P.measurable P.bounds ℰ hℰ t₀) (regionProj Q hQ (b i))⟫_ℂ).re :=
      hsum_poly.tsum_le_tsum (fun i =>
        polyOnBand_le_projCLM_externalSubspace P.measurable P.bounds P.supp_le_pi hℰ hℰ_fin ht₀ hp
          (regionProj Q hQ (b i))) htr_reg.1
    have hts_ge := tsum_add_finsetSum_ge
      (M₀ := p.coeff 0 * ((π / 3) * s ^ 3))
      hrew
      (hPiQ.1.mul_left (p.coeff 0))
      (by dsimp only [f₀]; rw [tsum_mul_left, hPiQ.2])
      (fun j hj => (hterm_j j hj).1)
      (fun j hj => (hterm_j j hj).2)
    refine le_trans ?_ (hts_ge.trans hts_le)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    have hpi := Real.pi_pos
    have hbal := ballAvg_poly_eval_sq P p
    have hCp_eq : (π / 3) * s ^ 3 * (C_p * D_Q ^ (-(3 : ℝ) / 2)) =
        (∑ j ∈ Finset.Icc 1 p.natDegree, |p.coeff j| * K_f j) * s ^ 3 * D_Q ^ (-(3 : ℝ) / 2) := by
      dsimp only [C_p]; field_simp [hpi.ne']
    rw [hbal, mul_sub, hCp_eq, mul_add]
    linarith
  have hgrad_le := sum_norm_sq_extGradProjCube_eigenbasis_le P.measurable P.bounds P.supp_le_pi
    hℰ hℰ_fin ht₀ hv_orth hv_proj c hs
  have htr_eq := (externalDivFreeGram_trace_eq hv_real c hs0).2
  linarith

/-! #### 4.4. Weierstrass Ramp Approximation, `κ_* > 0`, and Complete Concrete Lemma 8.4(ii) -/

/-- Positive spectral density `κ_* := vol({|k| < π : S(|k|)² > t₀}) / vol(B(0, π))`
(`appB_cited.tex:82`). -/
def kappaStar (P : RadialBandProfile) (t₀ : ℝ) : ℝ :=
  (volume {k : Vec3 | k ∈ Metric.ball (0 : Vec3) π ∧ t₀ < P.S ‖k‖ ^ 2}).toReal /
    (4 / 3 * π * π ^ 3)

lemma kappaStar_pos (P : RadialBandProfile) {t₀ : ℝ} (ht₀_lt : t₀ < 1) :
    0 < kappaStar P t₀ := by
  unfold kappaStar
  refine div_pos ?_ (by positivity)
  have hsub : Metric.ball (0 : Vec3) P.δ₀ ⊆
      {k : Vec3 | k ∈ Metric.ball (0 : Vec3) π ∧ t₀ < P.S ‖k‖ ^ 2} := fun k hk => by
    have hk_lt : ‖k‖ < P.δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hk
    have hk_pi : k ∈ Metric.ball (0 : Vec3) π := by
      simpa [Metric.mem_ball, dist_zero_right] using lt_trans hk_lt (by linarith [P.δ₁_pos, P.hδ])
    have hS1 : P.S ‖k‖ = 1 := P.eq_one_near_zero ‖k‖ hk_lt.le
    exact ⟨hk_pi, by rw [hS1, one_pow]; exact ht₀_lt⟩
  have hfin : volume {k : Vec3 | k ∈ Metric.ball (0 : Vec3) π ∧ t₀ < P.S ‖k‖ ^ 2} < ⊤ :=
    lt_of_le_of_lt (measure_mono fun _ h => h.1) measure_ball_lt_top
  have hpos_ball : (0 : ℝ) < (volume (Metric.ball (0 : Vec3) P.δ₀)).toReal := by
    rw [volume_ball_vec3 P.δ₀_pos]; have := P.δ₀_pos; positivity
  exact lt_of_lt_of_le hpos_ball
    ((ENNReal.toReal_le_toReal measure_ball_lt_top.ne hfin.ne).2 (measure_mono hsub))

private lemma exists_weierstrass_ramp_poly {t₀ η : ℝ} (hη : 0 < η) :
    ∃ p : ℝ[X],
      (∀ t ∈ Set.Icc (0 : ℝ) 1, p.eval t ≤ if t₀ ≤ t then 1 else 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (if t₀ + η ≤ t then (1 : ℝ) else 0) - 2 * η ≤ p.eval t) := by
  let f : ℝ → ℝ := fun t => min 1 (max 0 ((t - t₀) / η))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const η))).continuousOn
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf_cont η hη
  refine ⟨q - Polynomial.C η, fun t ht => ?_, fun t ht => ?_⟩
  · have hqt := abs_sub_lt_iff.1 (hq t ht)
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    split_ifs with hge
    · have hf1 : f t ≤ 1 := min_le_left _ _
      linarith
    · have hlt : t < t₀ := not_le.1 hge
      have hdiv : (t - t₀) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      have hf0 : f t = 0 := by
        dsimp only [f]; rw [max_eq_left hdiv, min_eq_right zero_le_one]
      linarith
  · have hqt := abs_sub_lt_iff.1 (hq t ht)
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    split_ifs with hge
    · have hdiv : 1 ≤ (t - t₀) / η := (one_le_div hη).2 (by linarith)
      have hf1 : f t = 1 := by
        dsimp only [f]; rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
      linarith
    · have hf0 : 0 ≤ f t := le_min zero_le_one (le_max_left _ _)
      linarith

private lemma exists_poly_ballAvg_ge (P : RadialBandProfile) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (ht₀_lt : t₀ < 1) :
    ∃ p : ℝ[X],
      (∀ t ∈ Set.Icc (0 : ℝ) 1, p.eval t ≤ if t₀ ≤ t then 1 else 0) ∧
      (3 / 4 : ℝ) * kappaStar P t₀ ≤ ballAvg (fun r => p.eval (P.S r ^ 2)) := by
  let A : ℕ → Set Vec3 := fun n =>
    {k : Vec3 | k ∈ Metric.ball (0 : Vec3) π ∧ t₀ + 1 / ((n : ℝ) + 1) ≤ P.S ‖k‖ ^ 2}
  let A_lim : Set Vec3 := {k : Vec3 | k ∈ Metric.ball (0 : Vec3) π ∧ t₀ < P.S ‖k‖ ^ 2}
  have hA_mono : Monotone A := fun m n hmn k hk => by
    refine ⟨hk.1, le_trans ?_ hk.2⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hA_union : (⋃ n : ℕ, A n) = A_lim := by
    ext k
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hk1, hk2⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hk1, by linarith⟩
    · rintro ⟨hk1, hk2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hk2)
      exact ⟨n, hk1, by linarith⟩
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
    measurableSet_ball.inter (measurableSet_le measurable_const
      ((P.measurable.comp continuous_norm.measurable).pow_const 2))
  have hAlim_fin : volume A_lim ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun _ h => h.1) measure_ball_lt_top).ne
  have htend_meas : Tendsto (fun n : ℕ => (volume (A n)).toReal) atTop (𝓝 (volume A_lim).toReal) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := (volume : Measure Vec3)) hA_mono
    rw [hA_union] at h1
    exact (ENNReal.continuousAt_toReal hAlim_fin).tendsto.comp h1
  have htend_val : Tendsto (fun n : ℕ =>
      (volume (A n)).toReal / (4 / 3 * π * π ^ 3) - 2 * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (kappaStar P t₀)) := by
    have h1 := htend_meas.div_const (4 / 3 * π * π ^ 3)
    have h2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    simpa [kappaStar, A_lim] using h1.sub h2
  have hκ_pos := kappaStar_pos P ht₀_lt
  have hev := (tendsto_order.1 htend_val).1 ((3 / 4 : ℝ) * kappaStar P t₀) (by linarith)
  obtain ⟨N, hN⟩ := hev.exists
  set η : ℝ := 1 / ((N : ℝ) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨p, hp_le, hp_ge⟩ := exists_weierstrass_ramp_poly (t₀ := t₀) hη
  refine ⟨p, hp_le, ?_⟩
  have hind_int : IntegrableOn (fun k : Vec3 => (if t₀ + η ≤ P.S ‖k‖ ^ 2 then (1 : ℝ) else 0) - 2 * η)
      (Metric.ball (0 : Vec3) π) volume := by
    have h1 : IntegrableOn (fun k : Vec3 => if t₀ + η ≤ P.S ‖k‖ ^ 2 then (1 : ℝ) else 0)
        (Metric.ball (0 : Vec3) π) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_
        (ae_of_all _ fun k => by split_ifs <;> norm_num)
      exact (measurable_const.ite (measurableSet_le measurable_const
        ((P.measurable.comp continuous_norm.measurable).pow_const 2)) measurable_const).aestronglyMeasurable
    exact h1.sub (integrableOn_const measure_ball_lt_top.ne)
  have hp_int : IntegrableOn (fun k : Vec3 => p.eval (P.S ‖k‖ ^ 2))
      (Metric.ball (0 : Vec3) π) volume := by
    have hcont : Continuous (fun t : ℝ => p.eval t) := p.continuous
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine (integrableOn_const (C := B) measure_ball_lt_top.ne).mono' ?_ (ae_of_all _ fun k => ?_)
    · exact (hcont.measurable.comp ((P.measurable.comp continuous_norm.measurable).pow_const 2)).aestronglyMeasurable
    · exact hB (P.S ‖k‖ ^ 2) ⟨sq_nonneg _, by nlinarith [(P.bounds ‖k‖).1, (P.bounds ‖k‖).2]⟩
  have hmono : ballAvg (fun r => (if t₀ + η ≤ P.S r ^ 2 then (1 : ℝ) else 0) - 2 * η) ≤
      ballAvg (fun r => p.eval (P.S r ^ 2)) :=
    ballAvg_mono (g₁ := fun r => (if t₀ + η ≤ P.S r ^ 2 then (1 : ℝ) else 0) - 2 * η)
      (g₂ := fun r => p.eval (P.S r ^ 2)) hind_int hp_int fun r _ =>
      hp_ge (P.S r ^ 2) ⟨sq_nonneg _, by nlinarith [(P.bounds r).1, (P.bounds r).2]⟩
  have heval_ind : ballAvg (fun r => (if t₀ + η ≤ P.S r ^ 2 then (1 : ℝ) else 0) - 2 * η) =
      (volume (A N)).toReal / (4 / 3 * π * π ^ 3) - 2 * η := by
    have h1 : IntegrableOn (fun k : Vec3 => if t₀ + η ≤ P.S ‖k‖ ^ 2 then (1 : ℝ) else 0)
        (Metric.ball (0 : Vec3) π) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' ?_
        (ae_of_all _ fun k => by split_ifs <;> norm_num)
      exact (measurable_const.ite (measurableSet_le measurable_const
        ((P.measurable.comp continuous_norm.measurable).pow_const 2)) measurable_const).aestronglyMeasurable
    have hsub_eq : (fun r : ℝ => (if t₀ + η ≤ P.S r ^ 2 then (1 : ℝ) else 0) - 2 * η) =
        fun r => (if t₀ + η ≤ P.S r ^ 2 then (1 : ℝ) else 0) + (-(2 * η)) := by ext r; ring
    rw [hsub_eq,
      ballAvg_add (g₁ := fun r => if t₀ + η ≤ P.S r ^ 2 then (1 : ℝ) else 0)
        (g₂ := fun _ => -(2 * η)) h1 (integrableOn_const measure_ball_lt_top.ne),
      ballAvg_const]
    have hset_int : ∫ k in Metric.ball (0 : Vec3) π,
          (if t₀ + η ≤ P.S ‖k‖ ^ 2 then (1 : ℝ) else 0) = (volume (A N)).toReal := by
      have hind_eq : (Metric.ball (0 : Vec3) π).indicator
            (fun k : Vec3 => if t₀ + η ≤ P.S ‖k‖ ^ 2 then (1 : ℝ) else 0) =
          (A N).indicator (fun _ : Vec3 => (1 : ℝ)) := by
        ext k
        by_cases hk : k ∈ Metric.ball (0 : Vec3) π
        · by_cases hge : t₀ + η ≤ P.S ‖k‖ ^ 2
          · have hmem : k ∈ A N := ⟨hk, hge⟩
            simp [hk, hge, hmem]
          · have hnot : k ∉ A N := fun h => hge h.2
            simp [hk, hge, hnot]
        · have hnot : k ∉ A N := fun h => hk h.1
          simp [hk, hnot]
      rw [← integral_indicator measurableSet_ball, hind_eq, integral_indicator (hA_meas N),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    unfold ballAvg
    rw [hset_int]; ring
  linarith

/-- **Paper II, Lemma 8.4(ii) (`lem:hardy(ii)`, `sec5_surgery.tex:41-46`, `appB_cited.tex:60-83`)**:
For every smooth radial band profile `P : RadialBandProfile` and every threshold `t₀ ∈ (0, 1)`,
there exist constants `κ_e > 0`, `D_η > 0`, and `s₀ ≥ 1` (depending ONLY on `P` and `t₀`) such that
for EVERY measurable finite-volume external region `ℰ`, EVERY cube `Q = openCube c s` of side
`s ≥ s₀` satisfying `dist(Q, ℰᶜ) ≥ D_η`, and EVERY real orthonormal eigenbasis `{v_m}_{m : Fin M}`
of `W_ext = 1_{[t₀, 1]}(X)`:
1. The divergence-free external Gram matrix `G'_e` is real symmetric, positive semidefinite, and
   satisfies `0 ≤ G'_e ≤ 1` (`‖L‖ ≤ 1`).
2. The external Hardy gap is uniformly macroscopic:
   `tr G'_e - 2 ≥ κ_e (π / 3) s³` and `trGram L - 2 ‖L‖² ≥ κ_e (π / 3) s³`. -/
theorem paperII_lemma_8_4_ii (P : RadialBandProfile) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (ht₀_lt : t₀ < 1) :
    ∃ (κ_e D_η s₀ : ℝ), 0 < κ_e ∧ 0 < D_η ∧ 1 ≤ s₀ ∧
      ∀ {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
        (c : Vec3) {s : ℝ} (_hs : s₀ ≤ s) (hs0 : 0 < s)
        (_hdist : ∀ y ∈ openCube c s, ∀ x ∈ ℰᶜ, D_η ≤ ‖x - y‖)
        {M : ℕ} {v : Fin M → FieldL2C} (_hv_orth : Orthonormal ℂ v)
        (_hv_real : ∀ m, conjFieldL2 (v m) = v m)
        (_hv_proj : ∀ f : FieldL2C,
          externalProj P.measurable P.bounds P.supp_le_pi hℰ hℰ_fin ht₀ f =
            ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m),
        let L := externalDivFreeCubeMap v c hs0
        let G'_e := externalDivFreeGram v c hs0
        G'_e.IsHermitian ∧
        G'_e.PosSemidef ∧
        (∀ x : Vec M, dotProduct x.ofLp (G'_e *ᵥ x.ofLp) ≤ ‖x‖ ^ 2) ∧
        ‖L‖ ≤ 1 ∧
        κ_e * ((π / 3) * s ^ 3) ≤ G'_e.trace - 2 ∧
        κ_e * ((π / 3) * s ^ 3) ≤ trGram L - 2 * ‖L‖ ^ 2 := by
  have hκ_pos : 0 < kappaStar P t₀ := kappaStar_pos P ht₀_lt
  obtain ⟨p, hp_le, hp_avg⟩ := exists_poly_ballAvg_ge P ht₀ ht₀_lt
  obtain ⟨C_p, hCp_nn, hpoly⟩ := paperII_lemma_8_4_ii_poly P ht₀ hp_le
  let κ_e : ℝ := kappaStar P t₀ / 2
  let D_η : ℝ := (8 * C_p / kappaStar P t₀ + 1) ^ ((2 : ℝ) / 3)
  let s₀ : ℝ := max 1 (2928 / (kappaStar P t₀ * π))
  have hκe_pos : 0 < κ_e := half_pos hκ_pos
  have hbase_pos : 0 < 8 * C_p / kappaStar P t₀ + 1 := by positivity
  have hDη_pos : 0 < D_η := Real.rpow_pos_of_pos hbase_pos _
  have hs₀_ge1 : 1 ≤ s₀ := le_max_left _ _
  refine ⟨κ_e, D_η, s₀, hκe_pos, hDη_pos, hs₀_ge1,
    fun {ℰ} hℰ hℰ_fin c {s} hs hs0 hdist {M} {v} hv_orth hv_real hv_proj => ?_⟩
  intro L G'_e
  have hs1 : 1 ≤ s := hs₀_ge1.trans hs
  have hL_le : ‖L‖ ≤ 1 := norm_externalDivFreeCubeMap_le_one hv_orth hv_real c hs0
  have hL_sq : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
  have htr_eq := (externalDivFreeGram_trace_eq hv_real c hs0).1
  have hCp_bound : C_p * D_η ^ (-(3 : ℝ) / 2) ≤ kappaStar P t₀ / 8 := by
    have hD_pow : D_η ^ ((3 : ℝ) / 2) = 8 * C_p / kappaStar P t₀ + 1 := by
      dsimp only [D_η]
      rw [← Real.rpow_mul hbase_pos.le]
      norm_num
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hDη_pos.le, hD_pow, ← div_eq_mul_inv]
    rw [div_le_iff₀ hbase_pos]
    have h1 : (kappaStar P t₀ / 8) * (8 * C_p / kappaStar P t₀ + 1) = C_p + kappaStar P t₀ / 8 := by
      field_simp [hκ_pos.ne']
    linarith
  have hbdry_bound : 20 * (6 * s ^ 2) + 2 ≤ (kappaStar P t₀ / 8) * ((π / 3) * s ^ 3) := by
    have hs_ge : 2928 / (kappaStar P t₀ * π) ≤ s := (le_max_right _ _).trans hs
    have hpi := Real.pi_pos
    have hmul : 2928 ≤ s * (kappaStar P t₀ * π) := (div_le_iff₀ (mul_pos hκ_pos hpi)).1 hs_ge
    have h2s : (2 : ℝ) ≤ 2 * s ^ 2 := by nlinarith
    have h122 : 20 * (6 * s ^ 2) + 2 ≤ 122 * s ^ 2 := by linarith
    have hvol_ge : 122 * s ^ 2 ≤ (kappaStar P t₀ / 8) * ((π / 3) * s ^ 3) := by
      have hrew : (kappaStar P t₀ / 8) * ((π / 3) * s ^ 3) =
          (s * (kappaStar P t₀ * π)) * s ^ 2 / 24 := by ring
      rw [hrew]
      nlinarith [sq_nonneg s]
    linarith
  have htr_poly := hpoly hℰ hℰ_fin c hs1 hDη_pos hdist hv_orth hv_real hv_proj
  have hmain_ge : κ_e * ((π / 3) * s ^ 3) ≤ G'_e.trace - 2 := by
    have havg_diff : (5 / 8 : ℝ) * kappaStar P t₀ ≤
        ballAvg (fun r => p.eval (P.S r ^ 2)) - C_p * D_η ^ (-(3 : ℝ) / 2) := by
      linarith
    have hmul_vol : (5 / 8 : ℝ) * kappaStar P t₀ * ((π / 3) * s ^ 3) ≤
        (π / 3) * s ^ 3 * (ballAvg (fun r => p.eval (P.S r ^ 2)) - C_p * D_η ^ (-(3 : ℝ) / 2)) := by
      have hvol_nn : 0 ≤ (π / 3) * s ^ 3 := by positivity
      nlinarith
    dsimp only [κ_e]
    linarith
  refine ⟨externalDivFreeGram_isHermitian v c hs0, externalDivFreeGram_posSemidef v c hs0,
    externalDivFreeGram_le_one hv_orth hv_real c hs0, hL_le, hmain_ge, ?_⟩
  rw [← htr_eq]
  linarith

/-- Direct concrete Hardy inequality for the external modes on `Q = openCube c s`, combining
`paperII_lemma_8_4_ii` with `HardyLocalized.lem_hardy_i_fin_dim`:
for every shift `b ∈ L²(Q; ℝ³)` and every `ψ ∈ C¹_c(ℝ^M; ℂ)`,
`∫ ‖ψ x‖² / ‖L x + b‖² ≤ (4 / (κ_e (π / 3) s³)²) ∫ (‖L (gradRe ψ)‖² + ‖L (gradIm ψ)‖²)`. -/
theorem paperII_lemma_8_4_ii_hardy_ineq (P : RadialBandProfile) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (ht₀_lt : t₀ < 1) :
    ∃ (κ_e D_η s₀ : ℝ), 0 < κ_e ∧ 0 < D_η ∧ 1 ≤ s₀ ∧
      ∀ {ℰ : Set Vec3} (hℰ : MeasurableSet ℰ) (hℰ_fin : volume ℰ < ⊤)
        (c : Vec3) {s : ℝ} (_hs : s₀ ≤ s) (hs0 : 0 < s)
        (_hdist : ∀ y ∈ openCube c s, ∀ x ∈ ℰᶜ, D_η ≤ ‖x - y‖)
        {M : ℕ} {v : Fin M → FieldL2C} (_hv_orth : Orthonormal ℂ v)
        (_hv_real : ∀ m, conjFieldL2 (v m) = v m)
        (_hv_proj : ∀ f : FieldL2C,
          externalProj P.measurable P.bounds P.supp_le_pi hℰ hℰ_fin ht₀ f =
            ∑ m : Fin M, ⟪v m, f⟫_ℂ • v m)
        (b : Lp Vec3 2 (volume.restrict (openCube c s)))
        {ψ : Vec M → ℂ} (_hψ : ContDiff ℝ 1 ψ) (_hcs : HasCompactSupport ψ),
        let L := externalDivFreeCubeMap v c hs0
        Integrable (fun x : Vec M => ‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2) volume ∧
        ∫ x : Vec M, ‖ψ x‖ ^ 2 / ‖L x + b‖ ^ 2 ≤
          (4 / (κ_e * ((π / 3) * s ^ 3)) ^ 2) *
            ∫ x : Vec M, (‖L (gradRe ψ x)‖ ^ 2 + ‖L (gradIm ψ x)‖ ^ 2) := by
  obtain ⟨κ_e, D_η, s₀, hκe, hDη, hs₀, h84⟩ := paperII_lemma_8_4_ii P ht₀ ht₀_lt
  refine ⟨κ_e, D_η, s₀, hκe, hDη, hs₀,
    fun {ℰ} hℰ hℰ_fin c {s} hs hs0 hdist {M} {v} hv_orth hv_real hv_proj b {ψ} hψ hcs => ?_⟩
  intro L
  have hres := h84 hℰ hℰ_fin c hs hs0 hdist hv_orth hv_real hv_proj
  have hgap_ge : κ_e * ((π / 3) * s ^ 3) ≤ trGram L - 2 * ‖L‖ ^ 2 := hres.2.2.2.2.2
  have hgap_pos : 0 < κ_e * ((π / 3) * s ^ 3) := by positivity
  have hg_pos : 0 < trGram L - 2 * ‖L‖ ^ 2 := lt_of_lt_of_le hgap_pos hgap_ge
  have hhardy := lem_hardy_i_fin_dim L b hg_pos hψ hcs
  refine ⟨hhardy.1, hhardy.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hgap_pos 2)
    (pow_le_pow_left₀ hgap_pos.le hgap_ge 2)

end Lemma84ii

end PauliFierzUV.PaperII.PartII
