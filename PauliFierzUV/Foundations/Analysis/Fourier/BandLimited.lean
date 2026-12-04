import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier

/-!
# Band-Limited Fourier Analysis and Exact 3D Transverse Projection Kernel Decay

This module develops band-limited Fourier analysis on `ℝ³` in the physics convention
(`PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier`) and establishes the exact closed form
and sharp `O((1 + ‖z‖)⁻²)` Hilbert–Schmidt decay of the 3D transverse projection kernel:

1. **Sine integral `sineIntegral` (`Si(u) := ∫₀^u sinc(t) dt`)**:
   - Smoothness, derivative `Si'(u) = sinc(u)`, oddness `Si(-u) = -Si(u)`,
   - Uniform alternating-series bound `0 ≤ Si(u) ≤ π` for all `u ≥ 0` (`|Si(u)| ≤ π` for all `u`).
2. **Exact 3D ball volume, singular `|k|⁻²` / `|k|⁻¹` integrability & radial band-limited kernels**:
   - `volume_ball_vec3`: `volume (Metric.ball (0 : Vec3) R) = ENNReal.ofReal ((4/3) π R³)`,
   - `integrableOn_inv_norm_sq_ball` and `integrableOn_inv_norm_ball` via monotone convergence from
     `radialFourier3D_ball_zero`,
   - Exact closed forms for `bandLimitedUnit`, `bandLimitedInvOmega`, and `bandLimitedNewton`
     (`Si(π ‖z‖) / (2 π² ‖z‖)`).
3. **Closed-form 3D transverse projection kernel `K(z)` and decay**:
   - `transverseProjMat k i j := δ_{ij} - k_i k_j / ‖k‖²` (matching `P_⊥(k)`),
   - `transverseKernelInt z i j := (2π)⁻³ ∫_{‖k‖ < π} P_⊥(k)_{ij} e^{i ⟪k, z⟫} dk`,
   - Exact closed form for `z = 0` (`(π/9) δ_{ij}`) and `z ≠ 0` (`A(r) δ_{ij} + (A_∥(r) - A(r)) ẑ_i ẑ_j`)
     proved by differentiating `bandLimitedNewton` twice under the integral sign,
   - Explicit Hilbert–Schmidt norm identity `‖K(z)‖_HS² = 2 A(r)² + A_∥(r)²` and uniform decay
     `‖K(z)‖_HS ≤ 3 (1 + ‖z‖)⁻²` (hence `≤ 4 (1 + ‖z‖)⁻²`) and matrix operator bound.
4. **Band-limited Bernstein & `sinc` sampling foundations**:
   - `sincBasis1D`, `sincBasis3D`, exact Fourier integral representation `sincBasis1D_eq_invFourier`,
   - `bernstein_Linf_ball` and `bernstein_grad_ball` for functions band-limited to `B(0, R)`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

namespace PauliFierzUV.Foundations.Analysis.Fourier

open PauliFierzUV.Foundations.Analysis

/-! ### 1. The Sine Integral `Si(u) = ∫₀^u sinc(t) dt` and Uniform Bound `0 ≤ Si(u) ≤ π` -/

/-- The sine integral `Si(u) := ∫ t in 0..u, Real.sinc t`. -/
def sineIntegral (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, Real.sinc t

lemma sineIntegral_zero : sineIntegral 0 = 0 := by
  simp [sineIntegral]

lemma hasDerivAt_sineIntegral (u : ℝ) : HasDerivAt sineIntegral (Real.sinc u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_sinc.intervalIntegrable 0 u)
    (Real.continuous_sinc.stronglyMeasurableAtFilter _ _)
    Real.continuous_sinc.continuousAt

lemma continuous_sineIntegral : Continuous sineIntegral :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_sineIntegral u).continuousAt

lemma sineIntegral_neg (u : ℝ) : sineIntegral (-u) = -sineIntegral u := by
  unfold sineIntegral
  have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u) (f := Real.sinc)
  simp only [neg_zero, Real.sinc_neg] at hsub
  rw [intervalIntegral.integral_symm (-u) 0, hsub]

private lemma sin_add_nat_mul_pi (k : ℕ) (s : ℝ) :
    Real.sin ((k : ℝ) * Real.pi + s) = (-1 : ℝ) ^ k * Real.sin s := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show ((k : ℝ) + 1) * Real.pi + s = ((k : ℝ) * Real.pi + s) + Real.pi by ring,
      Real.sin_add_pi, ih, pow_succ]
    ring

/-- Elementary alternating-sum bounds: if `a` is antitone and nonnegative and `0 ≤ b ≤ a n`,
then `0 ≤ ∑_{k < n} (-1)^k a_k + (-1)^n b ≤ a 0`. -/
private lemma alternating_sum_bounds :
    ∀ (n : ℕ) {a : ℕ → ℝ}, Antitone a → (∀ k, 0 ≤ a k) → ∀ (b : ℝ), 0 ≤ b → b ≤ a n →
      0 ≤ (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) + (-1 : ℝ) ^ n * b ∧
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) + (-1 : ℝ) ^ n * b ≤ a 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a hanti hnn b hb0 hbn
    match n with
    | 0 =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      exact ⟨hb0, hbn⟩
    | 1 =>
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one, neg_one_mul]
      have h10 : a 1 ≤ a 0 := hanti (Nat.zero_le 1)
      exact ⟨by linarith, by linarith⟩
    | m + 2 =>
      have hrec := ih m (by omega) (a := fun k => a (k + 2))
        (fun i j hij => hanti (Nat.add_le_add_right hij 2)) (fun k => hnn (k + 2)) b hb0 hbn
      have hsplit : (∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * a k) + (-1 : ℝ) ^ (m + 2) * b =
          (a 0 - a 1) + ((∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a (k + 2)) + (-1 : ℝ) ^ m * b) := by
        rw [show m + 2 = 2 + m by omega, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, one_mul, pow_one, neg_one_mul, pow_add]
        have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
        simp only [hsq, one_mul]
        have hcomm : ∑ x ∈ Finset.range m, (-1 : ℝ) ^ x * a (2 + x) =
            ∑ x ∈ Finset.range m, (-1 : ℝ) ^ x * a (x + 2) :=
          Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm]
        rw [hcomm]
        ring
      rw [hsplit]
      have h10 : a 1 ≤ a 0 := hanti (Nat.zero_le 1)
      have h21 : a 2 ≤ a 1 := hanti (by omega)
      exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩

private lemma halfPeriod_integrand_nonneg (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    0 ≤ (-1 : ℝ) ^ k * Real.sinc ((k : ℝ) * Real.pi + s) := by
  by_cases hzero : (k : ℝ) * Real.pi + s = 0
  · have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hkne
      nlinarith [Real.pi_pos]
    subst hk0
    simp [show s = 0 by simpa using hzero]
  · rw [Real.sinc_of_ne_zero hzero, sin_add_nat_mul_pi]
    have hsq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * Real.sin s) = Real.sin s := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [mul_div_assoc', hsq]
    have hpos : 0 < (k : ℝ) * Real.pi + s :=
      lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0 hspi) hpos.le

/-- **Uniform Sine Integral Bounds (`0 ≤ Si(u) ≤ π` for all `u ≥ 0`)**:
proved via alternating half-period integrals `a_k = ∫₀^π sin(s)/(kπ + s) ds`. -/
theorem sineIntegral_nonneg_and_le_pi {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ sineIntegral u ∧ sineIntegral u ≤ Real.pi := by
  let a : ℕ → ℝ := fun k => ∫ s in (0 : ℝ)..Real.pi, (-1 : ℝ) ^ k * Real.sinc ((k : ℝ) * Real.pi + s)
  have ha_nn : ∀ k, 0 ≤ a k := fun k =>
    intervalIntegral.integral_nonneg Real.pi_pos.le fun s hs => halfPeriod_integrand_nonneg k hs.1 hs.2
  have ha_anti : Antitone a := fun k m hkm => by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.add continuous_id))).intervalIntegrable _ _)
      ((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.add continuous_id))).intervalIntegrable _ _)
      fun s hs => ?_
    by_cases hs0 : s = 0
    · subst hs0
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hm0 : m = 0
        · subst hm0; exact le_rfl
        · have hmne : (m : ℝ) * Real.pi ≠ 0 := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
            nlinarith [Real.pi_pos]
          simp only [add_zero, Real.sinc_of_ne_zero hmne, Real.sin_nat_mul_pi, zero_div, mul_zero,
            Nat.cast_zero, zero_mul, pow_zero, one_mul, Real.sinc_zero, zero_le_one]
      · have hkne : (k : ℝ) * Real.pi ≠ 0 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          nlinarith [Real.pi_pos]
        have hmne : (m : ℝ) * Real.pi ≠ 0 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
          nlinarith [Real.pi_pos]
        simp only [add_zero, Real.sinc_of_ne_zero hkne, Real.sinc_of_ne_zero hmne,
          Real.sin_nat_mul_pi, zero_div, mul_zero, le_rfl]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hk_pos : 0 < (k : ℝ) * Real.pi + s := by positivity
      have hm_pos : 0 < (m : ℝ) * Real.pi + s := by positivity
      rw [Real.sinc_of_ne_zero hk_pos.ne', Real.sinc_of_ne_zero hm_pos.ne',
        sin_add_nat_mul_pi, sin_add_nat_mul_pi, mul_div_assoc', mul_div_assoc']
      have hsq : ∀ j : ℕ, (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * Real.sin s) = Real.sin s := fun j => by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rw [hsq k, hsq m]
      have hle_den : (k : ℝ) * Real.pi + s ≤ (m : ℝ) * Real.pi + s := by
        have hkmR : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
        nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_left (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) hk_pos hle_den
  have ha0_le : a 0 ≤ Real.pi := by
    calc a 0 = ∫ s in (0 : ℝ)..Real.pi, Real.sinc s := by simp [a]
      _ ≤ ∫ _s in (0 : ℝ)..Real.pi, (1 : ℝ) :=
          intervalIntegral.integral_mono_on Real.pi_pos.le
            (Real.continuous_sinc.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
            fun s _ => Real.sinc_le_one s
      _ = Real.pi := by simp
  let n : ℕ := Nat.floor (u / Real.pi)
  let r : ℝ := u - (n : ℝ) * Real.pi
  have hr0 : 0 ≤ r := by
    have hfl : (n : ℝ) ≤ u / Real.pi := Nat.floor_le (div_nonneg hu Real.pi_pos.le)
    have hmul := (le_div_iff₀ Real.pi_pos).mp hfl
    linarith
  have hr_lt : r < Real.pi := by
    have hfl : u / Real.pi < (n : ℝ) + 1 := Nat.lt_floor_add_one (u / Real.pi)
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hfl
    linarith
  let b : ℝ := ∫ s in (0 : ℝ)..r, (-1 : ℝ) ^ n * Real.sinc ((n : ℝ) * Real.pi + s)
  have hb0 : 0 ≤ b :=
    intervalIntegral.integral_nonneg hr0 fun s hs =>
      halfPeriod_integrand_nonneg n hs.1 (hs.2.trans hr_lt.le)
  have hbn : b ≤ a n := by
    have hsplit : a n = b + ∫ s in r..Real.pi, (-1 : ℝ) ^ n * Real.sinc ((n : ℝ) * Real.pi + s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.add continuous_id))).intervalIntegrable 0 r)
        ((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.add continuous_id))).intervalIntegrable r Real.pi)).symm
    have htail : 0 ≤ ∫ s in r..Real.pi, (-1 : ℝ) ^ n * Real.sinc ((n : ℝ) * Real.pi + s) :=
      intervalIntegral.integral_nonneg hr_lt.le fun s hs =>
        halfPeriod_integrand_nonneg n (hr0.trans hs.1) hs.2
    linarith
  have hsum_eq : ∫ t in (0 : ℝ)..((n : ℝ) * Real.pi), Real.sinc t =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k := by
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ← ihm]
      push_cast
      have hadd := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (Real.continuous_sinc.intervalIntegrable 0 ((m : ℝ) * Real.pi))
        (Real.continuous_sinc.intervalIntegrable ((m : ℝ) * Real.pi) (((m : ℝ) + 1) * Real.pi))).symm
      rw [hadd]
      congr 1
      have hshift := intervalIntegral.integral_comp_add_left Real.sinc ((m : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
      simp only [add_zero] at hshift
      rw [show ((m : ℝ) + 1) * Real.pi = (m : ℝ) * Real.pi + Real.pi by ring, ← hshift]
      dsimp only [a]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_assoc, ← mul_pow]; norm_num
  have htail_eq : ∫ t in ((n : ℝ) * Real.pi)..u, Real.sinc t = (-1 : ℝ) ^ n * b := by
    have hu_eq : u = (n : ℝ) * Real.pi + r := by dsimp only [r]; ring
    have hshift := intervalIntegral.integral_comp_add_left Real.sinc ((n : ℝ) * Real.pi) (a := (0 : ℝ)) (b := r)
    simp only [add_zero] at hshift
    rw [hu_eq, ← hshift]
    dsimp only [b]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, ← mul_pow]; norm_num
  have hSi_eq : sineIntegral u = (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k) + (-1 : ℝ) ^ n * b := by
    unfold sineIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable 0 ((n : ℝ) * Real.pi))
      (Real.continuous_sinc.intervalIntegrable ((n : ℝ) * Real.pi) u), hsum_eq, htail_eq]
  rw [hSi_eq]
  have hbd := alternating_sum_bounds n ha_anti ha_nn b hb0 hbn
  exact ⟨hbd.1, hbd.2.trans ha0_le⟩

theorem abs_sineIntegral_le_pi (u : ℝ) : |sineIntegral u| ≤ Real.pi := by
  rcases le_total 0 u with hu | hu
  · have h := sineIntegral_nonneg_and_le_pi hu
    rw [abs_of_nonneg h.1]; exact h.2
  · have h := sineIntegral_nonneg_and_le_pi (neg_nonneg.mpr hu)
    rw [show sineIntegral u = -sineIntegral (-u) by rw [sineIntegral_neg, neg_neg], abs_neg, abs_of_nonneg h.1]
    exact h.2

/-! ### 2. Exact 3D Ball Volume, Singular `|k|⁻²`/`|k|⁻¹` Integrability & Radial Band-Limited Kernels -/

/-- Exact 3D Euclidean ball volume `volume (Metric.ball (0 : Vec3) R) = ENNReal.ofReal ((4/3) π R³)`. -/
theorem volume_ball_vec3 {R : ℝ} (hR : 0 < R) :
    (volume : Measure Vec3) (Metric.ball (0 : Vec3) R) = ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * R ^ 3) := by
  have hrad := radialFourier3D_ball_zero hR (g := fun _ : ℝ => (1 : ℂ)) continuousOn_const
  have hL : ∫ _k in Metric.ball (0 : Vec3) R, (1 : ℂ) = ((volume.real (Metric.ball (0 : Vec3) R) : ℝ) : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, mul_one]
  have hRint : ∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ) * (1 : ℂ) = ((R ^ 3 / 3 : ℝ) : ℂ) := by
    simp_rw [mul_one]
    rw [intervalIntegral.integral_ofReal, integral_pow]
    norm_num
  rw [hL, hRint] at hrad
  have hreal : volume.real (Metric.ball (0 : Vec3) R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
    have hre := congrArg Complex.re hrad
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  rw [Measure.real_def] at hreal
  have hfin : (volume : Measure Vec3) (Metric.ball (0 : Vec3) R) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, hreal]

lemma volume_real_ball_vec3 {R : ℝ} (hR : 0 < R) :
    (volume : Measure Vec3).real (Metric.ball (0 : Vec3) R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  rw [Measure.real_def, volume_ball_vec3 hR, ENNReal.toReal_ofReal (by positivity)]

private lemma ae_ne_zero_vec3 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton (0 : Vec3)

/-- `‖k‖⁻²` is integrable on every 3D ball `Metric.ball (0 : Vec3) R` (`R > 0`). -/
theorem integrableOn_inv_norm_sq_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun k : Vec3 => (‖k‖ ^ 2)⁻¹) (Metric.ball (0 : Vec3) R) volume := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => (‖k‖ ^ 2)⁻¹) (volume.restrict (Metric.ball 0 R)) :=
    ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let ε : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  let F : ℕ → Vec3 → ENNReal := fun n k => ENNReal.ofReal ((‖k‖ ^ 2 + (ε n) ^ 2)⁻¹)
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).add continuous_const).measurable.inv
  have hF_mono : Monotone F := fun m n hmn k => by
    refine ENNReal.ofReal_le_ofReal ?_
    have hε_le : ε n ≤ ε m := inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos m))
      (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1))
    have hsq_le : (ε n) ^ 2 ≤ (ε m) ^ 2 := by nlinarith [hε_pos n, hε_pos m]
    have hpos_den : 0 < ‖k‖ ^ 2 + (ε n) ^ 2 := by have := hε_pos n; positivity
    exact inv_anti₀ hpos_den (by linarith)
  have hsup_ae : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) R)),
      ‖(‖k‖ ^ 2)⁻¹‖ₑ = ⨆ n, F n k := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
    have hk2 : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hk2.le)]
    have hlim_ε : Tendsto (fun n : ℕ => (ε n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => ε n) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h1.pow 2
    have hsum_lim : Tendsto (fun n : ℕ => ‖k‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖k‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add hlim_ε
    have hlim_val : Tendsto (fun n : ℕ => (‖k‖ ^ 2 + (ε n) ^ 2)⁻¹) atTop (𝓝 ((‖k‖ ^ 2)⁻¹)) :=
      hsum_lim.inv₀ hk2.ne'
    have hlim_enn : Tendsto (fun n => F n k) atTop (𝓝 (ENNReal.ofReal ((‖k‖ ^ 2)⁻¹))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim_val
    exact (tendsto_nhds_unique hlim_enn (tendsto_atTop_iSup fun m n hmn => hF_mono hmn k))
  have hbound_n : ∀ n : ℕ, ∫⁻ k in Metric.ball (0 : Vec3) R, F n k ≤ ENNReal.ofReal (4 * Real.pi * R) := fun n => by
    let g : ℝ → ℝ := fun ρ => (ρ ^ 2 + (ε n) ^ 2)⁻¹
    have hg_cont : Continuous g :=
      ((continuous_pow 2).add continuous_const).inv₀ fun ρ =>
        (add_pos_of_nonneg_of_pos (sq_nonneg ρ) (sq_pos_of_pos (hε_pos n))).ne'
    have hint_n : IntegrableOn (fun k : Vec3 => g ‖k‖) (Metric.ball (0 : Vec3) R) volume :=
      ((hg_cont.comp continuous_norm).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun k => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrad := radialFourier3D_ball_zero hR (g := fun ρ : ℝ => (g ρ : ℂ))
      (Complex.continuous_ofReal.comp hg_cont).continuousOn
    have hreal_eq : ∫ k in Metric.ball (0 : Vec3) R, g ‖k‖ =
        4 * Real.pi * ∫ ρ in (0 : ℝ)..R, ρ ^ 2 * g ρ := by
      have hL : ∫ k in Metric.ball (0 : Vec3) R, (g ‖k‖ : ℂ) = ((∫ k in Metric.ball (0 : Vec3) R, g ‖k‖ : ℝ) : ℂ) :=
        integral_ofReal
      have hR' : ∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ) * (g ρ : ℂ) = ((∫ ρ in (0 : ℝ)..R, ρ ^ 2 * g ρ : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_mul]; exact intervalIntegral.integral_ofReal
      rw [hL, hR'] at hrad
      have hre := congrArg Complex.re hrad
      simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] using hre
    rw [hreal_eq]
    have h1d : ∫ ρ in (0 : ℝ)..R, ρ ^ 2 * g ρ ≤ R := by
      calc ∫ ρ in (0 : ℝ)..R, ρ ^ 2 * g ρ
          ≤ ∫ _ρ in (0 : ℝ)..R, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hR.le
              (((continuous_pow 2).mul hg_cont).intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun ρ _ => by
                dsimp only [g]
                have hden : 0 < ρ ^ 2 + (ε n) ^ 2 := by have := hε_pos n; positivity
                rw [← div_eq_mul_inv, div_le_one hden]
                linarith [sq_nonneg (ε n)]
        _ = R := by simp
    nlinarith [Real.pi_pos]
  calc ∫⁻ k in Metric.ball (0 : Vec3) R, ‖(‖k‖ ^ 2)⁻¹‖ₑ
      = ∫⁻ k in Metric.ball (0 : Vec3) R, ⨆ n, F n k := lintegral_congr_ae hsup_ae
    _ = ⨆ n, ∫⁻ k in Metric.ball (0 : Vec3) R, F n k := lintegral_iSup hF_meas hF_mono
    _ ≤ ENNReal.ofReal (4 * Real.pi * R) := iSup_le hbound_n
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- `‖k‖⁻¹` is integrable on every 3D ball `Metric.ball (0 : Vec3) R` (`R > 0`). -/
theorem integrableOn_inv_norm_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun k : Vec3 => ‖k‖⁻¹) (Metric.ball (0 : Vec3) R) volume := by
  have hdom : IntegrableOn (fun k : Vec3 => (1 : ℝ) + (‖k‖ ^ 2)⁻¹) (Metric.ball (0 : Vec3) R) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).add (integrableOn_inv_norm_sq_ball hR)
  refine hdom.mono' (continuous_norm.measurable.inv).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), ← inv_pow]
  nlinarith [sq_nonneg (‖k‖⁻¹ - 1)]

/-- Band-limited unit kernel `(2π)⁻³ ∫_{‖k‖ < π} e^{i ⟪k, z⟫} dk`. -/
def bandLimitedUnit (z : Vec3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) Real.pi, Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))

lemma bandLimitedUnit_zero : bandLimitedUnit 0 = ((Real.pi / 6 : ℝ) : ℂ) := by
  unfold bandLimitedUnit
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, setIntegral_const,
    Complex.real_smul, mul_one, volume_real_ball_vec3 Real.pi_pos]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
  ring

/-- Exact closed form for `bandLimitedUnit z` (`z ≠ 0`):
`(sin(π ‖z‖) - π ‖z‖ cos(π ‖z‖)) / (2 π² ‖z‖³)`. -/
theorem bandLimitedUnit_eq {z : Vec3} (hz : z ≠ 0) :
    bandLimitedUnit z =
      (((Real.sin (Real.pi * ‖z‖) - Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖)) /
        (2 * Real.pi ^ 2 * ‖z‖ ^ 3) : ℝ) : ℂ) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold bandLimitedUnit
  have hrad := radialFourier3D_ball Real.pi_pos (g := fun _ : ℝ => (1 : ℂ)) continuousOn_const hz
  simp_rw [one_mul] at hrad
  rw [hrad]
  have hint : ∫ ρ in (0 : ℝ)..Real.pi, (ρ : ℂ) * (1 : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ) =
      (((Real.sin (Real.pi * ‖z‖) - Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖)) / ‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hre : ∫ ρ in (0 : ℝ)..Real.pi, ρ * Real.sin (ρ * ‖z‖) =
        (Real.sin (Real.pi * ‖z‖) - Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖)) / ‖z‖ ^ 2 := by
      let F : ℝ → ℝ := fun ρ => (Real.sin (ρ * ‖z‖) - ρ * ‖z‖ * Real.cos (ρ * ‖z‖)) / ‖z‖ ^ 2
      have hderiv : ∀ ρ ∈ Set.uIcc 0 Real.pi, HasDerivAt F (ρ * Real.sin (ρ * ‖z‖)) ρ := fun ρ _ => by
        have hlin : HasDerivAt (fun t : ℝ => t * ‖z‖) ‖z‖ ρ := by
          simpa using (hasDerivAt_id ρ).mul_const ‖z‖
        have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * ‖z‖)) (Real.cos (ρ * ‖z‖) * ‖z‖) ρ :=
          by simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ρ * ‖z‖)).comp ρ hlin
        have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * ‖z‖)) (-Real.sin (ρ * ‖z‖) * ‖z‖) ρ :=
          by simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ρ * ‖z‖)).comp ρ hlin
        have hprod : HasDerivAt (fun t : ℝ => (t * ‖z‖) * Real.cos (t * ‖z‖))
            (‖z‖ * Real.cos (ρ * ‖z‖) + (ρ * ‖z‖) * (-Real.sin (ρ * ‖z‖) * ‖z‖)) ρ :=
          hlin.mul hcos
        have hF : HasDerivAt F
            ((Real.cos (ρ * ‖z‖) * ‖z‖ - (‖z‖ * Real.cos (ρ * ‖z‖) + (ρ * ‖z‖) * (-Real.sin (ρ * ‖z‖) * ‖z‖))) /
              ‖z‖ ^ 2) ρ :=
          (hsin.sub hprod).div_const (‖z‖ ^ 2)
        convert hF using 1
        field_simp [hr.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _)]
      simp [F]
    have hc : ∫ ρ in (0 : ℝ)..Real.pi, (ρ : ℂ) * (1 : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ) =
        ((∫ ρ in (0 : ℝ)..Real.pi, ρ * Real.sin (ρ * ‖z‖) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun ρ _ => ?_
      push_cast; ring
    rw [hc, hre]
  rw [hint]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.ofReal_ne_zero.mpr hr.ne']
  ring

/-- Band-limited `|k|⁻¹` kernel `(2π)⁻³ ∫_{‖k‖ < π} ‖k‖⁻¹ e^{i ⟪k, z⟫} dk`. -/
def bandLimitedInvOmega (z : Vec3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) Real.pi, ((‖k‖ : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))

/-- Exact closed form for `bandLimitedInvOmega z` (`z ≠ 0`):
`(1 - cos(π ‖z‖)) / (2 π² ‖z‖²)`. -/
theorem bandLimitedInvOmega_eq {z : Vec3} (hz : z ≠ 0) :
    bandLimitedInvOmega z =
      (((1 - Real.cos (Real.pi * ‖z‖)) / (2 * Real.pi ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold bandLimitedInvOmega
  let ε : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_L : Tendsto (fun n : ℕ => ∫ k in Metric.ball (0 : Vec3) Real.pi,
        (((Real.sqrt (‖k‖ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      atTop (𝓝 (∫ k in Metric.ball (0 : Vec3) Real.pi,
        ((‖k‖ : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun k => ‖k‖⁻¹) ?_ (integrableOn_inv_norm_ball Real.pi_pos) ?_ ?_
    · intro n
      have hcont : Continuous fun k : Vec3 =>
          (((Real.sqrt (‖k‖ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) :=
        (Complex.continuous_ofReal.comp
          ((Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)).inv₀ fun k =>
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖k‖) (sq_pos_of_pos (hε_pos n)))).ne')).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hle : ‖k‖ ≤ Real.sqrt (‖k‖ ^ 2 + (ε n) ^ 2) :=
        calc ‖k‖ = Real.sqrt (‖k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg k)).symm
          _ ≤ Real.sqrt (‖k‖ ^ 2 + (ε n) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (ε n)))
      exact inv_anti₀ (norm_pos_iff.mpr hk) hle
    · filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
      have hsq_lim : Tendsto (fun n => ‖k‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖k‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hrt_lim : Tendsto (fun n => Real.sqrt (‖k‖ ^ 2 + (ε n) ^ 2)) atTop (𝓝 ‖k‖) := by
        have h1 := (Real.continuous_sqrt.tendsto (‖k‖ ^ 2)).comp hsq_lim
        rw [Real.sqrt_sq (norm_nonneg k)] at h1
        exact h1
      have h2 := ((Complex.continuous_ofReal.tendsto (‖k‖⁻¹)).comp (hrt_lim.inv₀ (norm_pos_iff.mpr hk).ne')).mul_const
        (Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      simpa only [Function.comp_def, Complex.ofReal_inv] using h2
  have hlim_R : Tendsto (fun n : ℕ =>
        (((4 * Real.pi / ‖z‖ : ℝ) : ℂ) *
          ∫ ρ in (0 : ℝ)..Real.pi, (ρ : ℂ) * (((Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ) *
            (Real.sin (ρ * ‖z‖) : ℂ)))
      atTop (𝓝 (((4 * Real.pi / ‖z‖ : ℝ) : ℂ) *
        ∫ ρ in (0 : ℝ)..Real.pi, (Real.sin (ρ * ‖z‖) : ℂ))) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hcont : Continuous fun ρ : ℝ =>
          (ρ : ℂ) * (((Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ) :=
        (Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
          ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀ fun ρ =>
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ρ) (sq_pos_of_pos (hε_pos n)))).ne'))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_eq_abs]
      have hfac : ρ * (Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ρ) (sq_pos_of_pos (hε_pos n))))]
        calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ.1.le).symm
          _ ≤ Real.sqrt (ρ ^ 2 + (ε n) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (ε n)))
      calc ρ * (Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ * |Real.sin (ρ * ‖z‖)|
          ≤ 1 * 1 := mul_le_mul hfac (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hsq_lim : Tendsto (fun n => ρ ^ 2 + (ε n) ^ 2) atTop (𝓝 (ρ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hrt_lim : Tendsto (fun n => Real.sqrt (ρ ^ 2 + (ε n) ^ 2)) atTop (𝓝 ρ) := by
        have h1 := (Real.continuous_sqrt.tendsto (ρ ^ 2)).comp hsq_lim
        rw [Real.sqrt_sq hρ.1.le] at h1
        exact h1
      have h1 : Tendsto (fun n => (ρ : ℂ) * (((Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ))
          atTop (𝓝 ((ρ : ℂ) * ((ρ⁻¹ : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto (ρ⁻¹)).comp (hrt_lim.inv₀ hρ.1.ne'))
      have hsimp : (ρ : ℂ) * ((ρ⁻¹ : ℝ) : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ) = (Real.sin (ρ * ‖z‖) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hρ.1.ne', Complex.ofReal_one, one_mul]
      have h2 := h1.mul_const (Real.sin (ρ * ‖z‖) : ℂ)
      rwa [hsimp] at h2
  have hagree : ∀ n : ℕ,
      (∫ k in Metric.ball (0 : Vec3) Real.pi,
        (((Real.sqrt (‖k‖ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) =
      (((4 * Real.pi / ‖z‖ : ℝ) : ℂ) *
        ∫ ρ in (0 : ℝ)..Real.pi, (ρ : ℂ) * (((Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ) *
          (Real.sin (ρ * ‖z‖) : ℂ)) := fun n => by
    have hcg : Continuous (fun ρ : ℝ => (((Real.sqrt (ρ ^ 2 + (ε n) ^ 2))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀ fun ρ =>
          (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ρ) (sq_pos_of_pos (hε_pos n)))).ne')
    exact radialFourier3D_ball Real.pi_pos hcg.continuousOn hz
  have heq := tendsto_nhds_unique (hlim_L.congr hagree) hlim_R
  rw [heq]
  have hsin_int : ∫ ρ in (0 : ℝ)..Real.pi, (Real.sin (ρ * ‖z‖) : ℂ) =
      (((1 - Real.cos (Real.pi * ‖z‖)) / ‖z‖ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    congr 1
    let F : ℝ → ℝ := fun ρ => -Real.cos (ρ * ‖z‖) / ‖z‖
    have hderiv : ∀ ρ ∈ Set.uIcc 0 Real.pi, HasDerivAt F (Real.sin (ρ * ‖z‖)) ρ := fun ρ _ => by
      have hlin : HasDerivAt (fun t : ℝ => t * ‖z‖) ‖z‖ ρ := by simpa using (hasDerivAt_id ρ).mul_const ‖z‖
      have h1 := ((Real.hasDerivAt_cos (ρ * ‖z‖)).comp ρ hlin).neg.div_const ‖z‖
      have h1' : HasDerivAt F (-(-Real.sin (ρ * ‖z‖) * ‖z‖) / ‖z‖) ρ := h1
      convert h1' using 1
      field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
    simp [F]; ring
  rw [hsin_int]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.ofReal_ne_zero.mpr hr.ne']
  ring

/-- Band-limited Newton kernel `(2π)⁻³ ∫_{‖k‖ < π} ‖k‖⁻² e^{i ⟪k, z⟫} dk`. -/
def bandLimitedNewton (z : Vec3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) Real.pi, ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))

/-- Exact closed form for `bandLimitedNewton z` (`z ≠ 0`):
`Si(π ‖z‖) / (2 π² ‖z‖)`. -/
theorem bandLimitedNewton_eq {z : Vec3} (hz : z ≠ 0) :
    bandLimitedNewton z =
      ((sineIntegral (Real.pi * ‖z‖) / (2 * Real.pi ^ 2 * ‖z‖) : ℝ) : ℂ) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold bandLimitedNewton
  let ε : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_L : Tendsto (fun n : ℕ => ∫ k in Metric.ball (0 : Vec3) Real.pi,
        (((‖k‖ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      atTop (𝓝 (∫ k in Metric.ball (0 : Vec3) Real.pi,
        ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun k => (‖k‖ ^ 2)⁻¹) ?_
      (integrableOn_inv_norm_sq_ball Real.pi_pos) ?_ ?_
    · intro n
      have hcont : Continuous fun k : Vec3 =>
          (((‖k‖ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) :=
        (Complex.continuous_ofReal.comp
          (((continuous_norm.pow 2).add continuous_const).inv₀ fun k =>
            (add_pos_of_nonneg_of_pos (sq_nonneg ‖k‖) (sq_pos_of_pos (hε_pos n))).ne')).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr hk)) (by linarith [sq_nonneg (ε n)])
    · filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
      have hsq_lim : Tendsto (fun n => ‖k‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖k‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have h1 := ((Complex.continuous_ofReal.tendsto ((‖k‖ ^ 2)⁻¹)).comp
        (hsq_lim.inv₀ (sq_pos_of_pos (norm_pos_iff.mpr hk)).ne')).mul_const
        (Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      simpa only [Function.comp_def, Complex.ofReal_inv] using h1
  have hlim_R : Tendsto (fun n : ℕ =>
        (((4 * Real.pi / ‖z‖ : ℝ) : ℂ) *
          ∫ ρ in (0 : ℝ)..Real.pi, (ρ : ℂ) * (((ρ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) *
            (Real.sin (ρ * ‖z‖) : ℂ)))
      atTop (𝓝 (((4 * Real.pi / ‖z‖ : ℝ) : ℂ) *
        ∫ ρ in (0 : ℝ)..Real.pi, ((‖z‖ * Real.sinc (ρ * ‖z‖) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖z‖) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hcont : Continuous fun ρ : ℝ =>
          (ρ : ℂ) * (((ρ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ) :=
        (Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
          (((continuous_pow 2).add continuous_const).inv₀ fun ρ =>
            (add_pos_of_nonneg_of_pos (sq_nonneg ρ) (sq_pos_of_pos (hε_pos n))).ne'))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        Real.norm_eq_abs]
      have hsin : |Real.sin (ρ * ‖z‖)| ≤ ρ * ‖z‖ := by
        calc |Real.sin (ρ * ‖z‖)| ≤ |ρ * ‖z‖| := Real.abs_sin_le_abs
          _ = ρ * ‖z‖ := abs_of_nonneg (mul_nonneg hρ.1.le hr.le)
      have hle_inv : (ρ ^ 2 + (ε n) ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hρ.1) (by linarith [sq_nonneg (ε n)])
      have hnn : 0 ≤ ρ * (ρ ^ 2)⁻¹ := mul_nonneg hρ.1.le (inv_nonneg.mpr (sq_nonneg ρ))
      calc ρ * (ρ ^ 2 + (ε n) ^ 2)⁻¹ * |Real.sin (ρ * ‖z‖)|
          ≤ ρ * (ρ ^ 2)⁻¹ * (ρ * ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hle_inv hρ.1.le) hsin (abs_nonneg _) hnn
        _ = ‖z‖ := by field_simp [hρ.1.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hsq_lim : Tendsto (fun n => ρ ^ 2 + (ε n) ^ 2) atTop (𝓝 (ρ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have h1 : Tendsto (fun n => (ρ : ℂ) * (((ρ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ))
          atTop (𝓝 ((ρ : ℂ) * (((ρ ^ 2)⁻¹ : ℝ) : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ))) :=
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto ((ρ ^ 2)⁻¹)).comp
          (hsq_lim.inv₀ (sq_pos_of_pos hρ.1).ne'))).mul_const _
      have htarget : (ρ : ℂ) * (((ρ ^ 2)⁻¹ : ℝ) : ℂ) * (Real.sin (ρ * ‖z‖) : ℂ) =
          ((‖z‖ * Real.sinc (ρ * ‖z‖) : ℝ) : ℂ) := by
        rw [Real.sinc_of_ne_zero (mul_pos hρ.1 hr).ne']
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hρ.1.ne', Complex.ofReal_ne_zero.mpr hr.ne']
      rwa [htarget] at h1
  have hagree : ∀ n : ℕ,
      (∫ k in Metric.ball (0 : Vec3) Real.pi,
        (((‖k‖ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) =
      (((4 * Real.pi / ‖z‖ : ℝ) : ℂ) *
        ∫ ρ in (0 : ℝ)..Real.pi, (ρ : ℂ) * (((ρ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.sin (ρ * ‖z‖) : ℂ)) := fun n => by
    have hcg : Continuous (fun ρ : ℝ => (((ρ ^ 2 + (ε n) ^ 2)⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((continuous_pow 2).add continuous_const).inv₀ fun ρ =>
          (add_pos_of_nonneg_of_pos (sq_nonneg ρ) (sq_pos_of_pos (hε_pos n))).ne')
    exact radialFourier3D_ball Real.pi_pos hcg.continuousOn hz
  have heq := tendsto_nhds_unique (hlim_L.congr hagree) hlim_R
  rw [heq]
  have hsinc_int : ∫ ρ in (0 : ℝ)..Real.pi, ((‖z‖ * Real.sinc (ρ * ‖z‖) : ℝ) : ℂ) =
      ((sineIntegral (Real.pi * ‖z‖) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    congr 1
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_right Real.sinc hr.ne' (a := (0 : ℝ)) (b := Real.pi)
    simp only [zero_mul, smul_eq_mul] at hsub
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rfl
  rw [hsinc_int]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.ofReal_ne_zero.mpr hr.ne']
  ring

/-! ### 3. Closed-Form 3D Transverse Projection Kernel `K(z)` and `O((1 + ‖z‖)⁻²)` Decay -/

/-- Matrix entries of the 3D transverse projection `P_⊥(k)_{ij} = δ_{ij} - k_i k_j / ‖k‖²` (`k ≠ 0`). -/
def transverseProjMat (k : Vec3) (i j : Fin 3) : ℝ :=
  if k = 0 then 0 else (if i = j then 1 else 0) - k i * k j / ‖k‖ ^ 2

lemma transverseProjMat_symm (k : Vec3) (i j : Fin 3) :
    transverseProjMat k i j = transverseProjMat k j i := by
  unfold transverseProjMat
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hij : i = j
    · subst hij; simp [hk]
    · simp [hk, hij, Ne.symm hij, mul_comm]

lemma transverseProjMat_hs_sq {k : Vec3} (hk : k ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, transverseProjMat k i j ^ 2 = 2 := by
  have hk2 : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  simp only [transverseProjMat, hk, ↓reduceIte, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq]
  field_simp [hpos.ne']
  rw [show ‖k‖ ^ 4 = (‖k‖ ^ 2) ^ 2 by ring, hk2]
  ring

/-- The 3D band-limited transverse projection kernel
`K_{ij}(z) = (2π)⁻³ ∫_{‖k‖ < π} P_⊥(k)_{ij} e^{i ⟪k, z⟫} dk`. -/
def transverseKernelInt (z : Vec3) (i j : Fin 3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) Real.pi,
      (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))

private lemma abs_transverseProjMat_le_one (k : Vec3) (i j : Fin 3) :
    |transverseProjMat k i j| ≤ 1 := by
  unfold transverseProjMat
  split_ifs with hk hij
  · norm_num
  · subst hij
    have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hki : k i ^ 2 ≤ ‖k‖ ^ 2 := by
      have h1 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
      nlinarith [sq_abs (k i), abs_nonneg (k i)]
    have h0 : 0 ≤ k i * k i / ‖k‖ ^ 2 := div_nonneg (by nlinarith) hpos.le
    have h1 : k i * k i / ‖k‖ ^ 2 ≤ 1 := (div_le_one hpos).mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
    rw [zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
    nlinarith [abs_nonneg (k i), abs_nonneg (k j)]

private lemma integrableOn_transverseProjMat_mul_exp (z : Vec3) (i j : Fin 3) :
    IntegrableOn (fun k : Vec3 => (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      (Metric.ball (0 : Vec3) Real.pi) volume := by
  have hmeas_mat : Measurable (fun k : Vec3 => transverseProjMat k i j) := by
    unfold transverseProjMat
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact measurable_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable)
  have hmeas : AEStronglyMeasurable
      (fun k : Vec3 => (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) :=
    ((Complex.continuous_ofReal.measurable.comp hmeas_mat).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).measurable).aestronglyMeasurable
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono' hmeas (Eventually.of_forall fun k => ?_)
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_transverseProjMat_le_one k i j

/-- Exact value of `K(0)`: `K_{ij}(0) = (π / 9) δ_{ij}`. -/
theorem transverseKernelInt_zero (i j : Fin 3) :
    transverseKernelInt 0 i j = (((if i = j then Real.pi / 9 else 0 : ℝ)) : ℂ) := by
  unfold transverseKernelInt
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  -- Helper: real integral of `k i * k j / ‖k‖²` on `B(0, π)`
  have hreal_int : ∀ a b : Fin 3,
      IntegrableOn (fun k : Vec3 => k a * k b / ‖k‖ ^ 2) (Metric.ball (0 : Vec3) Real.pi) volume := fun a b => by
    have hmeas : Measurable (fun k : Vec3 => k a * k b / ‖k‖ ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable).div (continuous_norm.pow 2).measurable
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    by_cases hk : k = 0
    · simp [hk]
    · have hpos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
      have ha : |k a| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k a
      have hb : |k b| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k b
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
      nlinarith [abs_nonneg (k a), abs_nonneg (k b)]
  have hflip : ∀ (a : Fin 3), MeasurePreserving
      (fun k : Vec3 => WithLp.toLp 2 fun m => if m = a then -k m else k m)
      (volume.restrict (Metric.ball (0 : Vec3) Real.pi))
      (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) := fun a => by
    let L : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
      { toFun := fun k => WithLp.toLp 2 fun m => if m = a then -k m else k m
        invFun := fun k => WithLp.toLp 2 fun m => if m = a then -k m else k m
        left_inv := fun k => by ext m; by_cases hm : m = a <;> simp [hm]
        right_inv := fun k => by ext m; by_cases hm : m = a <;> simp [hm]
        map_add' := fun x y => by ext m; by_cases hm : m = a <;> simp [hm]; ring
        map_smul' := fun c x => by ext m; by_cases hm : m = a <;> simp [hm]
        norm_map' := fun k => by
          have hsq : ‖WithLp.toLp 2 (fun m => if m = a then -k m else k m)‖ ^ 2 = ‖k‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m = a <;> simp [hm]
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    have hpre : L ⁻¹' Metric.ball (0 : Vec3) Real.pi = Metric.ball (0 : Vec3) Real.pi := by
      ext k; simp [Metric.mem_ball, dist_zero_right]
    have hmp : MeasurePreserving L volume volume := L.measurePreserving
    have hres := hmp.restrict_preimage (s := Metric.ball (0 : Vec3) Real.pi) measurableSet_ball
    rwa [hpre] at hres
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)), MeasurePreserving
      (fun k : Vec3 => WithLp.toLp 2 fun m => k (σ m))
      (volume.restrict (Metric.ball (0 : Vec3) Real.pi))
      (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) := fun σ => by
    let L : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
      { toFun := fun k => WithLp.toLp 2 fun m => k (σ m)
        invFun := fun k => WithLp.toLp 2 fun m => k (σ.symm m)
        left_inv := fun k => by ext m; simp
        right_inv := fun k => by ext m; simp
        map_add' := fun x y => by ext m; simp
        map_smul' := fun c x => by ext m; simp
        norm_map' := fun k => by
          have hsq : ‖WithLp.toLp 2 (fun m => k (σ m))‖ ^ 2 = ‖k‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            exact Fintype.sum_equiv σ _ _ fun _ => rfl
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    have hpre : L ⁻¹' Metric.ball (0 : Vec3) Real.pi = Metric.ball (0 : Vec3) Real.pi := by
      ext k; simp [Metric.mem_ball, dist_zero_right]
    have hmp : MeasurePreserving L volume volume := L.measurePreserving
    have hres := hmp.restrict_preimage (s := Metric.ball (0 : Vec3) Real.pi) measurableSet_ball
    rwa [hpre] at hres
  have hme_flip : ∀ (a : Fin 3), MeasurableEmbedding
      (fun k : Vec3 => WithLp.toLp 2 fun m => if m = a then -k m else k m) := fun a => by
    let h : Vec3 ≃ₜ Vec3 :=
      { toFun := fun k => WithLp.toLp 2 fun m => if m = a then -k m else k m
        invFun := fun k => WithLp.toLp 2 fun m => if m = a then -k m else k m
        left_inv := fun k => by ext m; by_cases hm : m = a <;> simp [hm]
        right_inv := fun k => by ext m; by_cases hm : m = a <;> simp [hm]
        continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun m => by
            by_cases hm : m = a
            · simp only [hm, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.neg
            · simp only [hm, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) m).continuous)
        continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun m => by
            by_cases hm : m = a
            · simp only [hm, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.neg
            · simp only [hm, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) m).continuous) }
    exact h.measurableEmbedding
  have hme_perm : ∀ (σ : Equiv.Perm (Fin 3)), MeasurableEmbedding
      (fun k : Vec3 => WithLp.toLp 2 fun m => k (σ m)) := fun σ => by
    let h : Vec3 ≃ₜ Vec3 :=
      { toFun := fun k => WithLp.toLp 2 fun m => k (σ m)
        invFun := fun k => WithLp.toLp 2 fun m => k (σ.symm m)
        left_inv := fun k => by ext m; simp
        right_inv := fun k => by ext m; simp
        continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun m => (EuclideanSpace.proj (𝕜 := ℝ) (σ m)).continuous)
        continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun m => (EuclideanSpace.proj (𝕜 := ℝ) (σ.symm m)).continuous) }
    exact h.measurableEmbedding
  have hdiag_eq : ∀ a : Fin 3,
      ∫ k in Metric.ball (0 : Vec3) Real.pi, k a * k a / ‖k‖ ^ 2 =
        ∫ k in Metric.ball (0 : Vec3) Real.pi, k 0 * k 0 / ‖k‖ ^ 2 := fun a => by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 a
    have hch := (hperm σ).integral_comp (hme_perm σ) (fun k : Vec3 => k 0 * k 0 / ‖k‖ ^ 2)
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have hnorm : ‖WithLp.toLp 2 (fun m => k (σ m))‖ ^ 2 = ‖k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv σ _ _ fun _ => rfl
    simp only [σ, Equiv.swap_apply_left, hnorm]
  have hdiag_val : ∫ k in Metric.ball (0 : Vec3) Real.pi, k 0 * k 0 / ‖k‖ ^ 2 =
      (4 / 9 : ℝ) * Real.pi ^ 4 := by
    have hsum : ∑ a : Fin 3, ∫ k in Metric.ball (0 : Vec3) Real.pi, k a * k a / ‖k‖ ^ 2 =
        volume.real (Metric.ball (0 : Vec3) Real.pi) := by
      rw [← integral_finsetSum Finset.univ fun a _ => hreal_int a a]
      have hae : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) Real.pi)),
          ∑ a : Fin 3, k a * k a / ‖k‖ ^ 2 = (1 : ℝ) := by
        filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
        rw [← Finset.sum_div]
        have hnum : ∑ a : Fin 3, k a * k a = ‖k‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
        rw [hnum, div_self (sq_pos_of_pos (norm_pos_iff.mpr hk)).ne']
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hdiag_eq] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      volume_real_ball_vec3 Real.pi_pos] at hsum
    linarith
  have hoff_val : ∀ (a b : Fin 3), a ≠ b →
      ∫ k in Metric.ball (0 : Vec3) Real.pi, k a * k b / ‖k‖ ^ 2 = 0 := fun a b hab => by
    have hch := (hflip a).integral_comp (hme_flip a) (fun k : Vec3 => k a * k b / ‖k‖ ^ 2)
    have hneg : ∫ k in Metric.ball (0 : Vec3) Real.pi,
          (fun y : Vec3 => y a * y b / ‖y‖ ^ 2) (WithLp.toLp 2 fun m => if m = a then -k m else k m) =
        - ∫ k in Metric.ball (0 : Vec3) Real.pi, k a * k b / ‖k‖ ^ 2 := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      have hnorm : ‖WithLp.toLp 2 (fun m => if m = a then -k m else k m)‖ ^ 2 = ‖k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m = a <;> simp [hm]
      simp only [↓reduceIte, hab.symm, hnorm]
      ring
    linarith [hch, hneg]
  have hofReal : ∫ k in Metric.ball (0 : Vec3) Real.pi, (transverseProjMat k i j : ℂ) =
      ((∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j : ℝ) : ℂ) := integral_ofReal
  rw [hofReal]
  have hae_mat : (fun k : Vec3 => transverseProjMat k i j) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) Real.pi)]
      fun k => (if i = j then (1 : ℝ) else 0) - k i * k j / ‖k‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
    simp [transverseProjMat, hk]
  rw [integral_congr_ae hae_mat,
    integral_sub (integrableOn_const (hs := measure_ball_lt_top.ne)) (hreal_int i j),
    setIntegral_const, smul_eq_mul, volume_real_ball_vec3 Real.pi_pos]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, hdiag_eq i, hdiag_val]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
    ring
  · simp only [hij, ↓reduceIte, mul_zero, hoff_val i j hij, sub_zero, Complex.ofReal_zero, mul_zero]

/-- Perpendicular eigenvalue `A(r)` of `K(z)` (`r = ‖z‖ > 0`):
`A(r) = (-π r cos(π r) + 2 sin(π r) - Si(π r)) / (2 π² r³)`. -/
def transverseKernelA (r : ℝ) : ℝ :=
  (-Real.pi * r * Real.cos (Real.pi * r) + 2 * Real.sin (Real.pi * r) - sineIntegral (Real.pi * r)) /
    (2 * Real.pi ^ 2 * r ^ 3)

/-- Parallel eigenvalue `A_∥(r) = A(r) + B(r)` of `K(z)` (`r = ‖z‖ > 0`):
`A_∥(r) = (-sin(π r) + Si(π r)) / (π² r³)`. -/
def transverseKernelPar (r : ℝ) : ℝ :=
  (-Real.sin (Real.pi * r) + sineIntegral (Real.pi * r)) / (Real.pi ^ 2 * r ^ 3)

private lemma hasDerivAt_norm_shift {z : Vec3} (hz : z ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖z + t • stdBasis i‖) (z i / ‖z‖) 0 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : HasDerivAt (fun t : ℝ => ‖z + t • stdBasis i‖ ^ 2) (2 * z i) 0 := by
    have heq : (fun t : ℝ => ‖z + t • stdBasis i‖ ^ 2) = fun t => ‖z‖ ^ 2 + 2 * z i * t + t ^ 2 := by
      ext t
      rw [norm_add_sq_real, norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, inner_stdBasis_right]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z i * t + t ^ 2)
        (0 + 2 * z i * 1 + 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      ((hasDerivAt_const 0 (‖z‖ ^ 2)).add ((hasDerivAt_id 0).const_mul (2 * z i))).add (hasDerivAt_pow 2 0)
    convert h1 using 1; ring
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (‖z + t • stdBasis i‖ ^ 2))
      ((2 * z i) / (2 * Real.sqrt (‖z‖ ^ 2))) 0 := by
    have h0 : ‖z + (0 : ℝ) • stdBasis i‖ ^ 2 ≠ 0 := by
      rw [zero_smul, add_zero]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    simpa [zero_smul, add_zero] using hsq.sqrt h0
  have heq_norm : (fun t : ℝ => Real.sqrt (‖z + t • stdBasis i‖ ^ 2)) = fun t => ‖z + t • stdBasis i‖ := by
    ext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [heq_norm, Real.sqrt_sq hr.le] at hsqrt
  convert hsqrt using 1
  field_simp [hr.ne']

/-- Fast helper for directional derivative of `t ↦ exp(I * ⟪k, z + t • v⟫)`. -/
private lemma hasDerivAt_cexp_inner (k z v : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (⟪k, z + s • v⟫_ℝ : ℂ)))
      (Complex.I * (⟪k, v⟫_ℝ : ℂ) * Complex.exp (Complex.I * (⟪k, z + t • v⟫_ℝ : ℂ))) t := by
  have harg : (fun s : ℝ => Complex.I * (⟪k, z + s • v⟫_ℝ : ℂ)) =
      fun s : ℝ => Complex.I * (⟪k, z⟫_ℝ : ℂ) + (Complex.I * (⟪k, v⟫_ℝ : ℂ)) * (s : ℂ) := by
    ext s; rw [inner_add_right, inner_smul_right]; push_cast; ring
  have hlin : HasDerivAt (fun s : ℝ => Complex.I * (⟪k, z⟫_ℝ : ℂ) + (Complex.I * (⟪k, v⟫_ℝ : ℂ)) * (s : ℂ))
      (Complex.I * (⟪k, v⟫_ℝ : ℂ)) t := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (⟪k, v⟫_ℝ : ℂ))).const_add
      (Complex.I * (⟪k, z⟫_ℝ : ℂ))
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h1
  have hexp := hlin.cexp
  have hfun : (fun s : ℝ => Complex.exp (Complex.I * (⟪k, z + s • v⟫_ℝ : ℂ))) =
      fun s : ℝ => Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ) + (Complex.I * (⟪k, v⟫_ℝ : ℂ)) * (s : ℂ)) := by
    ext s; rw [congrFun harg s]
  rw [hfun, congrFun harg t]
  simpa only [mul_comm (Complex.exp _)] using hexp

/-- First directional derivative of `bandLimitedNewton`:
`∂_i N(z) = (2π)⁻³ ∫_{‖k‖ < π} (i k_i / ‖k‖²) e^{i ⟪k, z⟫} dk`. -/
private def bandLimitedNewtonDeriv (i : Fin 3) (z : Vec3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ k in Metric.ball (0 : Vec3) Real.pi,
      (Complex.I * (k i : ℂ) * ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ)) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))

private lemma hasDerivAt_bandLimitedNewton (z : Vec3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => bandLimitedNewton (z + t • stdBasis i)) (bandLimitedNewtonDeriv i z) 0 := by
  unfold bandLimitedNewton bandLimitedNewtonDeriv
  refine HasDerivAt.const_mul _ ?_
  let F : ℝ → Vec3 → ℂ := fun t k =>
    ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (⟪k, z + t • stdBasis i⟫_ℝ : ℂ))
  let F' : ℝ → Vec3 → ℂ := fun t k =>
    (Complex.I * (k i : ℂ) * ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ)) * Complex.exp (Complex.I * (⟪k, z + t • stdBasis i⟫_ℝ : ℂ))
  have hm_inv2 : Measurable fun k : Vec3 => ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_norm.pow 2).measurable).inv
  have hm_exp : ∀ t : ℝ, Measurable fun k : Vec3 => Complex.exp (Complex.I * (⟪k, z + t • stdBasis i⟫_ℝ : ℂ)) := fun t =>
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner (continuous_const (y := z + t • stdBasis i)))))).measurable
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) := fun t =>
    (hm_inv2.mul (hm_exp t)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) :=
    (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)).mul hm_inv2).mul (hm_exp 0)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) := by
    refine (integrableOn_inv_norm_sq_ball Real.pi_pos).mono' (hF_meas 0) (Eventually.of_forall fun k => ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have h_bound : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) Real.pi)),
      ∀ t ∈ (Set.univ : Set ℝ), ‖F' t k‖ ≤ ‖k‖⁻¹ := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk t _
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    calc |k i| * (‖k‖ ^ 2)⁻¹ ≤ ‖k‖ * (‖k‖ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hki (inv_nonneg.mpr (sq_nonneg _))
      _ = ‖k‖⁻¹ := by field_simp [hkpos.ne']
  have h_diff : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) Real.pi)),
      ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (F · k) (F' t k) t :=
    Eventually.of_forall fun k t _ => by
      have h1 := (hasDerivAt_cexp_inner k z (stdBasis i) t).const_mul ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ)
      rw [inner_stdBasis_right] at h1
      have hder : ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) * (Complex.I * (k i : ℂ) *
          Complex.exp (Complex.I * (⟪k, z + t • stdBasis i⟫_ℝ : ℂ))) = F' t k := by
        dsimp only [F']; ring
      rw [hder] at h1
      exact h1
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (integrableOn_inv_norm_ball Real.pi_pos) h_diff).2
  simpa only [F, F', zero_smul, add_zero] using hres

private lemma hasDerivAt_bandLimitedNewtonDeriv (z : Vec3) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => bandLimitedNewtonDeriv i (z + t • stdBasis j))
      (-((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) Real.pi,
          ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) 0 := by
  unfold bandLimitedNewtonDeriv
  have hneg : -((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
      ∫ k in Metric.ball (0 : Vec3) Real.pi,
        ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
      ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) Real.pi,
          (-((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) := by
    simp_rw [neg_mul, integral_neg]; ring
  rw [hneg]
  refine HasDerivAt.const_mul _ ?_
  let F : ℝ → Vec3 → ℂ := fun t k =>
    (Complex.I * (k i : ℂ) * ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ)) * Complex.exp (Complex.I * (⟪k, z + t • stdBasis j⟫_ℝ : ℂ))
  let F' : ℝ → Vec3 → ℂ := fun t k =>
    (-((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (⟪k, z + t • stdBasis j⟫_ℝ : ℂ))
  have hm_inv2 : Measurable fun k : Vec3 => ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_norm.pow 2).measurable).inv
  have hm_exp : ∀ t : ℝ, Measurable fun k : Vec3 => Complex.exp (Complex.I * (⟪k, z + t • stdBasis j⟫_ℝ : ℂ)) := fun t =>
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner (continuous_const (y := z + t • stdBasis j)))))).measurable
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) := fun t =>
    (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)).mul hm_inv2).mul (hm_exp t)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) :=
    ((Complex.continuous_ofReal.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div
        (continuous_norm.pow 2).measurable)).neg.mul (hm_exp 0)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (volume.restrict (Metric.ball (0 : Vec3) Real.pi)) := by
    refine (integrableOn_inv_norm_ball Real.pi_pos).mono' (hF_meas 0) ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    calc |k i| * (‖k‖ ^ 2)⁻¹ ≤ ‖k‖ * (‖k‖ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hki (inv_nonneg.mpr (sq_nonneg _))
      _ = ‖k‖⁻¹ := by field_simp [hkpos.ne']
  have h_bound : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) Real.pi)),
      ∀ t ∈ (Set.univ : Set ℝ), ‖F' t k‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk t _
    dsimp only [F']
    rw [norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hk)),
      div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hk))]
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
    nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
  have h_diff : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) Real.pi)),
      ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (F · k) (F' t k) t :=
    Eventually.of_forall fun k t _ => by
      have h1 := (hasDerivAt_cexp_inner k z (stdBasis j) t).const_mul (Complex.I * (k i : ℂ) * ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ))
      rw [inner_stdBasis_right] at h1
      have hder : (Complex.I * (k i : ℂ) * ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ)) *
          (Complex.I * (k j : ℂ) * Complex.exp (Complex.I * (⟪k, z + t • stdBasis j⟫_ℝ : ℂ))) = F' t k := by
        dsimp only [F']
        rw [Complex.ofReal_div, Complex.ofReal_mul, div_eq_mul_inv]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (k i : ℂ) * (k j : ℂ) * ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) *
          Complex.exp (Complex.I * (⟪k, z + t • stdBasis j⟫_ℝ : ℂ)) * hI2
      rw [hder] at h1
      exact h1
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)) h_diff).2
  simpa only [F, F', zero_smul, add_zero] using hres

private lemma bandLimitedNewtonDeriv_eq {z : Vec3} (hz : z ≠ 0) (i : Fin 3) :
    bandLimitedNewtonDeriv i z =
      ((((Real.sin (Real.pi * ‖z‖) - sineIntegral (Real.pi * ‖z‖)) /
        (2 * Real.pi ^ 2 * ‖z‖ ^ 3)) * z i : ℝ) : ℂ) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hD1 := hasDerivAt_bandLimitedNewton z i
  let Nrad : ℝ → ℝ := fun r => sineIntegral (Real.pi * r) / (2 * Real.pi ^ 2 * r)
  have hNrad_deriv : ∀ r > 0, HasDerivAt Nrad ((Real.sin (Real.pi * r) - sineIntegral (Real.pi * r)) /
      (2 * Real.pi ^ 2 * r ^ 2)) r := fun r hr0 => by
    have hSi : HasDerivAt (fun s : ℝ => sineIntegral (Real.pi * s)) (Real.sin (Real.pi * r) / r) r := by
      have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi r := by
        simpa using (hasDerivAt_id r).const_mul Real.pi
      have hc : HasDerivAt (fun s : ℝ => sineIntegral (Real.pi * s)) (Real.sinc (Real.pi * r) * Real.pi) r :=
        (hasDerivAt_sineIntegral (Real.pi * r)).comp r hlin
      convert hc using 1
      rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos hr0).ne']
      field_simp [Real.pi_pos.ne', hr0.ne']
    have hden : HasDerivAt (fun s : ℝ => 2 * Real.pi ^ 2 * s) (2 * Real.pi ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * Real.pi ^ 2)
    have hq := hSi.div hden (by positivity)
    convert hq using 1
    field_simp [Real.pi_pos.ne', hr0.ne']
  have hD2_real : HasDerivAt (fun t : ℝ => Nrad ‖z + t • stdBasis i‖)
      (((Real.sin (Real.pi * ‖z‖) - sineIntegral (Real.pi * ‖z‖)) / (2 * Real.pi ^ 2 * ‖z‖ ^ 3)) * z i) 0 := by
    have hN := hNrad_deriv ‖z‖ hr
    rw [show ‖z‖ = ‖z + (0 : ℝ) • stdBasis i‖ by simp] at hN
    have hcomp : HasDerivAt (fun t : ℝ => Nrad ‖z + t • stdBasis i‖)
        (((Real.sin (Real.pi * ‖z + (0 : ℝ) • stdBasis i‖) - sineIntegral (Real.pi * ‖z + (0 : ℝ) • stdBasis i‖)) /
          (2 * Real.pi ^ 2 * ‖z + (0 : ℝ) • stdBasis i‖ ^ 2)) * (z i / ‖z‖)) 0 := by
      simpa only [Function.comp_def] using hN.comp 0 (hasDerivAt_norm_shift hz i)
    simp only [zero_smul, add_zero] at hcomp
    convert hcomp using 1
    field_simp [Real.pi_pos.ne', hr.ne']
  have hD2 : HasDerivAt (fun t : ℝ => (Nrad ‖z + t • stdBasis i‖ : ℂ))
      ((((Real.sin (Real.pi * ‖z‖) - sineIntegral (Real.pi * ‖z‖)) / (2 * Real.pi ^ 2 * ‖z‖ ^ 3)) * z i : ℝ) : ℂ) 0 := by
    have hc := (Complex.ofRealCLM.hasFDerivAt (x := Nrad ‖z + (0 : ℝ) • stdBasis i‖)).comp_hasDerivAt 0 hD2_real
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hc
  have hev : (fun t : ℝ => bandLimitedNewton (z + t • stdBasis i)) =ᶠ[𝓝 0]
      fun t => (Nrad ‖z + t • stdBasis i‖ : ℂ) := by
    have hnhds : Metric.ball (0 : ℝ) ‖z‖ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
    filter_upwards [hnhds] with t ht
    have hne : z + t • stdBasis i ≠ 0 := by
      intro h0
      have hnorm : ‖t • stdBasis i‖ = ‖z‖ := by
        have h1 : t • stdBasis i = -z := eq_neg_of_add_eq_zero_right h0
        rw [h1, norm_neg]
      rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs] at hnorm
      have hlt : |t| < ‖z‖ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith
    exact bandLimitedNewton_eq hne
  exact hD1.unique (hD2.congr_of_eventuallyEq hev)

/-- **Exact Closed Form of the 3D Transverse Projection Kernel `K(z)` (`z ≠ 0`)**:
`K_{ij}(z) = A(‖z‖) δ_{ij} + (A_∥(‖z‖) - A(‖z‖)) (z_i z_j / ‖z‖²)`. -/
theorem transverseKernelInt_eq_closedForm {z : Vec3} (hz : z ≠ 0) (i j : Fin 3) :
    transverseKernelInt z i j =
      ((transverseKernelA ‖z‖ * (if i = j then 1 else 0) +
        (transverseKernelPar ‖z‖ - transverseKernelA ‖z‖) * (z i * z j / ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hD1 := hasDerivAt_bandLimitedNewtonDeriv z i j
  let g : ℝ → ℝ := fun r => (Real.sin (Real.pi * r) - sineIntegral (Real.pi * r)) / (2 * Real.pi ^ 2 * r ^ 3)
  have hg_deriv : HasDerivAt g
      ((Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) - 4 * Real.sin (Real.pi * ‖z‖) + 3 * sineIntegral (Real.pi * ‖z‖)) /
        (2 * Real.pi ^ 2 * ‖z‖ ^ 4)) ‖z‖ := by
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi ‖z‖ := by
      simpa using (hasDerivAt_id ‖z‖).const_mul Real.pi
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s)) (Real.cos (Real.pi * ‖z‖) * Real.pi) ‖z‖ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * ‖z‖)).comp ‖z‖ hlin
    have hSi : HasDerivAt (fun s : ℝ => sineIntegral (Real.pi * s)) (Real.sin (Real.pi * ‖z‖) / ‖z‖) ‖z‖ := by
      have hc : HasDerivAt (fun s : ℝ => sineIntegral (Real.pi * s)) (Real.sinc (Real.pi * ‖z‖) * Real.pi) ‖z‖ := by
        simpa only [Function.comp_def] using (hasDerivAt_sineIntegral (Real.pi * ‖z‖)).comp ‖z‖ hlin
      convert hc using 1
      rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos hr).ne']
      field_simp [Real.pi_pos.ne', hr.ne']
    have hden : HasDerivAt (fun s : ℝ => 2 * Real.pi ^ 2 * s ^ 3) (6 * Real.pi ^ 2 * ‖z‖ ^ 2) ‖z‖ := by
      have h1 := (hasDerivAt_pow 3 ‖z‖).const_mul (2 * Real.pi ^ 2)
      convert h1 using 1; ring
    have hq := (hsin.sub hSi).div hden (by positivity)
    convert hq using 1
    dsimp only [Pi.sub_apply]
    field_simp [Real.pi_pos.ne', hr.ne']
    ring
  have hD2_real : HasDerivAt (fun t : ℝ => g ‖z + t • stdBasis j‖ * (z + t • stdBasis j) i)
      (g ‖z‖ * (if i = j then 1 else 0) +
        ((Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) - 4 * Real.sin (Real.pi * ‖z‖) + 3 * sineIntegral (Real.pi * ‖z‖)) /
          (2 * Real.pi ^ 2 * ‖z‖ ^ 3)) * (z i * z j / ‖z‖ ^ 2)) 0 := by
    have hg0 := hg_deriv
    rw [show ‖z‖ = ‖z + (0 : ℝ) • stdBasis j‖ by simp] at hg0
    have hcomp_g : HasDerivAt (fun t : ℝ => g ‖z + t • stdBasis j‖)
        (((Real.pi * ‖z + (0 : ℝ) • stdBasis j‖ * Real.cos (Real.pi * ‖z + (0 : ℝ) • stdBasis j‖) -
            4 * Real.sin (Real.pi * ‖z + (0 : ℝ) • stdBasis j‖) +
            3 * sineIntegral (Real.pi * ‖z + (0 : ℝ) • stdBasis j‖)) /
          (2 * Real.pi ^ 2 * ‖z + (0 : ℝ) • stdBasis j‖ ^ 4)) * (z j / ‖z‖)) 0 := by
      simpa only [Function.comp_def] using hg0.comp 0 (hasDerivAt_norm_shift hz j)
    simp only [zero_smul, add_zero] at hcomp_g
    have hcoord : HasDerivAt (fun t : ℝ => (z + t • stdBasis j) i) (if i = j then 1 else 0) 0 := by
      have heq : (fun t : ℝ => (z + t • stdBasis j) i) = fun t => z i + (if i = j then 1 else 0) * t := by
        ext t
        by_cases hij : i = j
        · subst hij; simp [stdBasis_apply]
        · simp [stdBasis_apply, hij]
      rw [heq]
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (if i = j then (1 : ℝ) else 0)).const_add (z i)
      simpa only [id_eq, mul_one] using h1
    have hprod := hcomp_g.mul hcoord
    simp only [zero_smul, add_zero] at hprod
    convert hprod using 1
    field_simp [Real.pi_pos.ne', hr.ne']
    ring
  have hD2 : HasDerivAt (fun t : ℝ => ((g ‖z + t • stdBasis j‖ * (z + t • stdBasis j) i : ℝ) : ℂ))
      ((g ‖z‖ * (if i = j then 1 else 0) +
        ((Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) - 4 * Real.sin (Real.pi * ‖z‖) + 3 * sineIntegral (Real.pi * ‖z‖)) /
          (2 * Real.pi ^ 2 * ‖z‖ ^ 3)) * (z i * z j / ‖z‖ ^ 2) : ℝ) : ℂ) 0 := by
    have hc := (Complex.ofRealCLM.hasFDerivAt (x := g ‖z + (0 : ℝ) • stdBasis j‖ * (z + (0 : ℝ) • stdBasis j) i)).comp_hasDerivAt 0 hD2_real
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hc
  have hev : (fun t : ℝ => bandLimitedNewtonDeriv i (z + t • stdBasis j)) =ᶠ[𝓝 0]
      fun t => ((g ‖z + t • stdBasis j‖ * (z + t • stdBasis j) i : ℝ) : ℂ) := by
    have hnhds : Metric.ball (0 : ℝ) ‖z‖ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
    filter_upwards [hnhds] with t ht
    have hne : z + t • stdBasis j ≠ 0 := by
      intro h0
      have hnorm : ‖t • stdBasis j‖ = ‖z‖ := by
        have h1 : t • stdBasis j = -z := eq_neg_of_add_eq_zero_right h0
        rw [h1, norm_neg]
      rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs] at hnorm
      have hlt : |t| < ‖z‖ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith
    exact bandLimitedNewtonDeriv_eq hne i
  have hsecond : -((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
      ∫ k in Metric.ball (0 : Vec3) Real.pi,
        ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
      ((g ‖z‖ * (if i = j then 1 else 0) +
        ((Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) - 4 * Real.sin (Real.pi * ‖z‖) + 3 * sineIntegral (Real.pi * ‖z‖)) /
          (2 * Real.pi ^ 2 * ‖z‖ ^ 3)) * (z i * z j / ‖z‖ ^ 2) : ℝ) : ℂ) :=
    hD1.unique (hD2.congr_of_eventuallyEq hev)
  -- Split `transverseKernelInt z i j` into `δ_{ij} * bandLimitedUnit z + second derivative of N(z)`!
  have hsplit : transverseKernelInt z i j =
      (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) * bandLimitedUnit z +
      (-((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) Real.pi,
          ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) := by
    unfold transverseKernelInt bandLimitedUnit
    have hint1 : IntegrableOn (fun k : Vec3 =>
        (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
        (Metric.ball (0 : Vec3) Real.pi) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))).aestronglyMeasurable
        (Eventually.of_forall fun k => by
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
          split_ifs <;> simp)
    have hint2 : IntegrableOn (fun k : Vec3 =>
        ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
        (Metric.ball (0 : Vec3) Real.pi) volume := by
      have hmeas : Measurable (fun k : Vec3 => ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) :=
        (Complex.continuous_ofReal.measurable.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable)).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).measurable
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hk)),
        div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hk))]
      have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
      have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
      nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
    have hae_sub : (fun k : Vec3 => (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) =ᵐ[
        volume.restrict (Metric.ball (0 : Vec3) Real.pi)]
        fun k => (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) -
          ((k i * k j / ‖k‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) := by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
      simp only [transverseProjMat, hk, ↓reduceIte, Complex.ofReal_sub]
      ring
    rw [integral_congr_ae hae_sub, integral_sub hint1 hint2, integral_const_mul]
    ring
  rw [hsplit, bandLimitedUnit_eq hz, hsecond, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  dsimp only [g, transverseKernelA, transverseKernelPar]
  field_simp [Real.pi_pos.ne', hr.ne']
  ring

/-- Exact Hilbert–Schmidt norm squared of `K(z)` for `z ≠ 0`:
`∑_{i,j} ‖K_{ij}(z)‖² = 2 A(‖z‖)² + A_∥(‖z‖)²`. -/
theorem transverseKernel_hs_norm_sq {z : Vec3} (hz : z ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2 =
      2 * transverseKernelA ‖z‖ ^ 2 + transverseKernelPar ‖z‖ ^ 2 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz2 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hentry : ∀ i j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2 =
      (transverseKernelA ‖z‖ * (if i = j then 1 else 0) +
        (transverseKernelPar ‖z‖ - transverseKernelA ‖z‖) * (z i * z j / ‖z‖ ^ 2)) ^ 2 := fun i j => by
    rw [transverseKernelInt_eq_closedForm hz i j, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hentry, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hr.ne']
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hz2]
  ring

/-- **Sharp Uniform Hilbert–Schmidt Decay Bound (`C_K = 3`)**:
`‖K(z)‖_HS ≤ 3 / (1 + ‖z‖)²` for EVERY `z : Vec3`. -/
theorem transverseKernel_hs_le_three (z : Vec3) :
    Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2) ≤ 3 * (1 + ‖z‖)⁻¹ ^ 2 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  by_cases hr1 : ‖z‖ ≤ 1
  · -- Regime `‖z‖ ≤ 1`: Cauchy–Schwarz on `B(0, π)` gives `‖K(z)‖_HS² ≤ 2 (π / 6)²`!
    have hcs_entry : ∀ i j : Fin 3,
        ‖transverseKernelInt z i j‖ ^ 2 ≤
          ((2 * Real.pi) ^ 3)⁻¹ ^ 2 * volume.real (Metric.ball (0 : Vec3) Real.pi) *
            ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2 := fun i j => by
      unfold transverseKernelInt
      have hfac_norm : ‖((2 * Real.pi) ^ 3 : ℂ)⁻¹‖ = ((2 * Real.pi) ^ 3)⁻¹ := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, hfac_norm, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hint_abs : IntegrableOn (fun k : Vec3 => |transverseProjMat k i j|) (Metric.ball (0 : Vec3) Real.pi) volume := by
        have h1 := (integrableOn_transverseProjMat_mul_exp z i j).norm
        refine h1.congr (Eventually.of_forall fun k => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hint_sq : IntegrableOn (fun k : Vec3 => transverseProjMat k i j ^ 2) (Metric.ball (0 : Vec3) Real.pi) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
          (hint_abs.aestronglyMeasurable.pow 2 |>.congr (Eventually.of_forall fun k => sq_abs _))
          (Eventually.of_forall fun k => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := abs_transverseProjMat_le_one k i j
        nlinarith [sq_abs (transverseProjMat k i j), abs_nonneg (transverseProjMat k i j)]
      have hnorm_le : ‖∫ k in Metric.ball (0 : Vec3) Real.pi,
            (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))‖ ≤
          ∫ k in Metric.ball (0 : Vec3) Real.pi, |transverseProjMat k i j| := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hcs : (∫ k in Metric.ball (0 : Vec3) Real.pi, |transverseProjMat k i j|) ^ 2 ≤
          volume.real (Metric.ball (0 : Vec3) Real.pi) *
            ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2 := by
        let V := volume.real (Metric.ball (0 : Vec3) Real.pi)
        let I1 := ∫ k in Metric.ball (0 : Vec3) Real.pi, |transverseProjMat k i j|
        let I2 := ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2
        have hVpos : 0 < V := by
          dsimp only [V]; rw [volume_real_ball_vec3 Real.pi_pos]; positivity
        have hq : 0 ≤ ∫ k in Metric.ball (0 : Vec3) Real.pi,
            (V * |transverseProjMat k i j| - I1) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hexpand : ∫ k in Metric.ball (0 : Vec3) Real.pi,
              (V * |transverseProjMat k i j| - I1) ^ 2 =
            V ^ 2 * I2 - V * I1 ^ 2 := by
          have h1 : (fun k : Vec3 => (V * |transverseProjMat k i j| - I1) ^ 2) =
              fun k => (V ^ 2 * transverseProjMat k i j ^ 2 - 2 * V * I1 * |transverseProjMat k i j|) + I1 ^ 2 := by
            ext k; rw [sub_sq, mul_pow, sq_abs]; ring
          have hsub_int : IntegrableOn (fun k : Vec3 => V ^ 2 * transverseProjMat k i j ^ 2 - 2 * V * I1 * |transverseProjMat k i j|)
              (Metric.ball (0 : Vec3) Real.pi) volume :=
            (hint_sq.const_mul (V ^ 2)).sub (hint_abs.const_mul (2 * V * I1))
          rw [h1, integral_add hsub_int (integrableOn_const (hs := measure_ball_lt_top.ne)),
            integral_sub (hint_sq.const_mul (V ^ 2)) (hint_abs.const_mul (2 * V * I1)),
            integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
          dsimp only [V, I1, I2]; ring
        rw [hexpand] at hq
        nlinarith
      calc ‖∫ k in Metric.ball (0 : Vec3) Real.pi,
              (transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))‖ ^ 2
          ≤ (∫ k in Metric.ball (0 : Vec3) Real.pi, |transverseProjMat k i j|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ volume.real (Metric.ball (0 : Vec3) Real.pi) *
              ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2 := hcs
    have hsum_sq : ∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2 ≤ 2 * (Real.pi / 6) ^ 2 := by
      have hint_sq : ∀ i j : Fin 3,
          IntegrableOn (fun k : Vec3 => transverseProjMat k i j ^ 2) (Metric.ball (0 : Vec3) Real.pi) volume := fun i j => by
        have hmeas : Measurable (fun k : Vec3 => transverseProjMat k i j ^ 2) := by
          unfold transverseProjMat
          exact (Measurable.ite (measurableSet_singleton 0) measurable_const
            (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
              (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))).pow_const 2
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
          hmeas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := abs_transverseProjMat_le_one k i j
        nlinarith [sq_abs (transverseProjMat k i j), abs_nonneg (transverseProjMat k i j)]
      have htot : ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2 =
          2 * volume.real (Metric.ball (0 : Vec3) Real.pi) := by
        have hinner : ∀ i : Fin 3, ∑ j : Fin 3,
              ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2 =
            ∫ k in Metric.ball (0 : Vec3) Real.pi, ∑ j : Fin 3, transverseProjMat k i j ^ 2 := fun i =>
          (integral_finsetSum Finset.univ fun j _ => hint_sq i j).symm
        simp_rw [hinner]
        rw [← integral_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ => hint_sq i j]
        have hae : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) Real.pi)),
            ∑ i : Fin 3, ∑ j : Fin 3, transverseProjMat k i j ^ 2 = (2 : ℝ) := by
          filter_upwards [ae_restrict_of_ae ae_ne_zero_vec3] with k hk
          exact transverseProjMat_hs_sq hk
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_comm]
      calc ∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2
          ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              ((2 * Real.pi) ^ 3)⁻¹ ^ 2 * volume.real (Metric.ball (0 : Vec3) Real.pi) *
                ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs_entry i j
        _ = ((2 * Real.pi) ^ 3)⁻¹ ^ 2 * volume.real (Metric.ball (0 : Vec3) Real.pi) *
              (∑ i : Fin 3, ∑ j : Fin 3,
                ∫ k in Metric.ball (0 : Vec3) Real.pi, transverseProjMat k i j ^ 2) := by
            simp_rw [← Finset.mul_sum]
        _ = 2 * (Real.pi / 6) ^ 2 := by
            rw [htot, volume_real_ball_vec3 Real.pi_pos]
            field_simp [Real.pi_pos.ne']
            ring
    have hden_le : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
    have hinv_ge : (1 / 4 : ℝ) ≤ (1 + ‖z‖)⁻¹ ^ 2 := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) hden_le
    rw [Real.sqrt_le_left (by positivity)]
    have hnum : 2 * (Real.pi / 6) ^ 2 ≤ (3 * (1 / 4 : ℝ)) ^ 2 := by nlinarith
    have hsq_le : (3 * (1 / 4 : ℝ)) ^ 2 ≤ (3 * (1 + ‖z‖)⁻¹ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  · -- Regime `‖z‖ > 1`: use `transverseKernel_hs_norm_sq` and `0 ≤ Si(π r) ≤ π`!
    push Not at hr1
    have hr : 0 < ‖z‖ := by linarith
    have hz : z ≠ 0 := norm_ne_zero_iff.mp hr.ne'
    rw [transverseKernel_hs_norm_sq hz]
    have hSi : 0 ≤ sineIntegral (Real.pi * ‖z‖) ∧ sineIntegral (Real.pi * ‖z‖) ≤ Real.pi :=
      sineIntegral_nonneg_and_le_pi (by positivity)
    have hA_abs : |transverseKernelA ‖z‖| ≤ (Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2) := by
      unfold transverseKernelA
      rw [abs_div, abs_of_pos (show 0 < 2 * Real.pi ^ 2 * ‖z‖ ^ 3 by positivity)]
      have hnum : |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) + 2 * Real.sin (Real.pi * ‖z‖) -
            sineIntegral (Real.pi * ‖z‖)| ≤ (2 * Real.pi + 2) * ‖z‖ := by
        have h1 : |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖)| ≤ Real.pi * ‖z‖ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos hr]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have h2 : |2 * Real.sin (Real.pi * ‖z‖)| ≤ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [Real.abs_sin_le_one (Real.pi * ‖z‖)]
        have h3 : |sineIntegral (Real.pi * ‖z‖)| ≤ Real.pi := by
          rw [abs_of_nonneg hSi.1]; exact hSi.2
        have htri : |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) + 2 * Real.sin (Real.pi * ‖z‖) -
              sineIntegral (Real.pi * ‖z‖)| ≤
            |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖)| + |2 * Real.sin (Real.pi * ‖z‖)| +
              |sineIntegral (Real.pi * ‖z‖)| := by
          calc |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) + 2 * Real.sin (Real.pi * ‖z‖) -
                  sineIntegral (Real.pi * ‖z‖)|
              ≤ |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) + 2 * Real.sin (Real.pi * ‖z‖)| +
                  |sineIntegral (Real.pi * ‖z‖)| := abs_sub _ _
            _ ≤ |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖)| + |2 * Real.sin (Real.pi * ‖z‖)| +
                  |sineIntegral (Real.pi * ‖z‖)| := add_le_add (abs_add_le _ _) le_rfl
        nlinarith [Real.pi_pos]
      calc |-Real.pi * ‖z‖ * Real.cos (Real.pi * ‖z‖) + 2 * Real.sin (Real.pi * ‖z‖) -
              sineIntegral (Real.pi * ‖z‖)| / (2 * Real.pi ^ 2 * ‖z‖ ^ 3)
          ≤ ((2 * Real.pi + 2) * ‖z‖) / (2 * Real.pi ^ 2 * ‖z‖ ^ 3) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2) := by
            field_simp [Real.pi_pos.ne', hr.ne']
    have hP_abs : |transverseKernelPar ‖z‖| ≤ (Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2) := by
      unfold transverseKernelPar
      rw [abs_div, abs_of_pos (show 0 < Real.pi ^ 2 * ‖z‖ ^ 3 by positivity)]
      have hnum : |-Real.sin (Real.pi * ‖z‖) + sineIntegral (Real.pi * ‖z‖)| ≤ (Real.pi + 1) * ‖z‖ := by
        have h1 : |-Real.sin (Real.pi * ‖z‖)| ≤ 1 := by
          rw [abs_neg]; exact Real.abs_sin_le_one _
        have h2 : |sineIntegral (Real.pi * ‖z‖)| ≤ Real.pi := by
          rw [abs_of_nonneg hSi.1]; exact hSi.2
        have htri : |-Real.sin (Real.pi * ‖z‖) + sineIntegral (Real.pi * ‖z‖)| ≤
            |-Real.sin (Real.pi * ‖z‖)| + |sineIntegral (Real.pi * ‖z‖)| := abs_add_le _ _
        nlinarith [Real.pi_pos]
      calc |-Real.sin (Real.pi * ‖z‖) + sineIntegral (Real.pi * ‖z‖)| / (Real.pi ^ 2 * ‖z‖ ^ 3)
          ≤ ((Real.pi + 1) * ‖z‖) / (Real.pi ^ 2 * ‖z‖ ^ 3) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2) := by
            field_simp [Real.pi_pos.ne', hr.ne']
    have hsum_sq : 2 * transverseKernelA ‖z‖ ^ 2 + transverseKernelPar ‖z‖ ^ 2 ≤
        3 * ((Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2)) ^ 2 := by
      have hA2 : transverseKernelA ‖z‖ ^ 2 ≤ ((Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2)) ^ 2 := by
        rw [← sq_abs (transverseKernelA ‖z‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) hA_abs 2
      have hP2 : transverseKernelPar ‖z‖ ^ 2 ≤ ((Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2)) ^ 2 := by
        rw [← sq_abs (transverseKernelPar ‖z‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) hP_abs 2
      linarith
    have h1r_le : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
    have hinv_ge : (2 * ‖z‖)⁻¹ ^ 2 ≤ (1 + ‖z‖)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) h1r_le) 2
    rw [Real.sqrt_le_left (by positivity)]
    have hconst : 48 * (Real.pi + 1) ^ 2 ≤ 9 * Real.pi ^ 4 := by
      have hpi2_lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
      have hpi4_lo : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 := by nlinarith
      nlinarith
    have hstep1 : 3 * ((Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2)) ^ 2 ≤ (3 * (2 * ‖z‖)⁻¹ ^ 2) ^ 2 := by
      have hL : 3 * ((Real.pi + 1) / (Real.pi ^ 2 * ‖z‖ ^ 2)) ^ 2 =
          (48 * (Real.pi + 1) ^ 2) / (16 * Real.pi ^ 4 * ‖z‖ ^ 4) := by
        field_simp [Real.pi_pos.ne', hr.ne']; ring
      have hR : (3 * (2 * ‖z‖)⁻¹ ^ 2) ^ 2 = (9 * Real.pi ^ 4) / (16 * Real.pi ^ 4 * ‖z‖ ^ 4) := by
        field_simp [Real.pi_pos.ne', hr.ne']; ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_right hconst (by positivity)
    have hstep2 : (3 * (2 * ‖z‖)⁻¹ ^ 2) ^ 2 ≤ (3 * (1 + ‖z‖)⁻¹ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith

/-- Uniform Hilbert–Schmidt decay bound `‖K(z)‖_HS ≤ 4 (1 + ‖z‖)⁻²` (for all `z : Vec3`). -/
theorem transverseKernel_hs_le_four (z : Vec3) :
    Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2) ≤ 4 * (1 + ‖z‖)⁻¹ ^ 2 := by
  refine (transverseKernel_hs_le_three z).trans ?_
  have hnn : 0 ≤ (1 + ‖z‖)⁻¹ ^ 2 := sq_nonneg _
  linarith

/-- Matrix operator norm bound for `K(z)` acting on `Vec3C`:
`‖K(z) v‖ ≤ 4 (1 + ‖z‖)⁻² ‖v‖`. -/
theorem transverseKernel_op_le (z : Vec3) (v : Vec3C) :
    ‖WithLp.toLp 2 (fun i : Fin 3 => ∑ j : Fin 3, transverseKernelInt z i j * v j)‖ ≤
      4 * (1 + ‖z‖)⁻¹ ^ 2 * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 => ∑ j : Fin 3, transverseKernelInt z i j * v j)‖ ^ 2 ≤
      (∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin 3 => ‖transverseKernelInt z i j‖) (fun j : Fin 3 => ‖v j‖)
    have htri : ‖∑ j : Fin 3, transverseKernelInt z i j * v j‖ ≤
        ∑ j : Fin 3, ‖transverseKernelInt z i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    calc ‖∑ j : Fin 3, transverseKernelInt z i j * v j‖ ^ 2
        ≤ (∑ j : Fin 3, ‖transverseKernelInt z i j‖ * ‖v j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2) * (∑ j : Fin 3, ‖v j‖ ^ 2) := hcs
      _ = (∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg v)] at hrt
  exact hrt.trans (mul_le_mul_of_nonneg_right (transverseKernel_hs_le_four z) (norm_nonneg v))

/-! ### 4. Sinc Sampling Basis & Band-Limited Bernstein Inequalities -/

/-- 1D Shannon–Whittaker sampling basis function `sinc_a(x) := sinc(π (x - a))`. -/
def sincBasis1D (a : ℤ) (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x - (a : ℝ)))

/-- 3D Cartesian product sampling basis function `sinc_a(x) = ∏_{j=0}^2 sinc(π (x_j - a_j))`. -/
def sincBasis3D (a : Fin 3 → ℤ) (x : Vec3) : ℝ :=
  ∏ j : Fin 3, sincBasis1D (a j) (x j)

lemma sincBasis1D_int (a b : ℤ) : sincBasis1D a (b : ℝ) = if b = a then 1 else 0 := by
  unfold sincBasis1D
  by_cases h : b = a
  · subst h; simp [Real.sinc_zero]
  · have hne : Real.pi * ((b : ℝ) - (a : ℝ)) ≠ 0 :=
      mul_ne_zero Real.pi_pos.ne' (sub_ne_zero.mpr (Int.cast_injective.ne h))
    rw [Real.sinc_of_ne_zero hne, ite_eq_right_iff.mpr fun hab => absurd hab h]
    have hsin : Real.sin (Real.pi * ((b : ℝ) - (a : ℝ))) = 0 := by
      have heq : Real.pi * ((b : ℝ) - (a : ℝ)) = ((b - a : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [heq, Real.sin_int_mul_pi]
    rw [hsin, zero_div]

/-- Exact 1D inverse Fourier integral for the band `[-π, π]`:
`(2π)⁻¹ ∫_{-π}^π e^{i k x} dk = sinc(π x)`. -/
theorem invFourier1D_Icc_pi (x : ℝ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) =
      (Real.sinc (Real.pi * x) : ℂ) := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one, Real.sinc_zero, Complex.ofReal_one]
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring]
    push_cast
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  · have hftc : ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) =
        (((2 * Real.sin (Real.pi * x) / x : ℝ)) : ℂ) := by
      let F : ℝ → ℂ := fun k => (Complex.I * (x : ℂ))⁻¹ * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))
      have hIx : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
      have hderiv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt F (Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) k := fun k _ => by
        have harg : (fun s : ℝ => Complex.I * ((s * x : ℝ) : ℂ)) = fun s : ℝ => (Complex.I * (x : ℂ)) * (s : ℂ) := by
          ext s; push_cast; ring
        have hlin : HasDerivAt (fun s : ℝ => Complex.I * ((s * x : ℝ) : ℂ)) (Complex.I * (x : ℂ)) k := by
          rw [harg]
          have h1 := (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul (Complex.I * (x : ℂ))
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h1
        have h1 := hlin.cexp.const_mul (Complex.I * (x : ℂ))⁻¹
        have h1' : HasDerivAt F ((Complex.I * (x : ℂ))⁻¹ * (Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) * (Complex.I * (x : ℂ)))) k := h1
        convert h1' using 1
        rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hIx, one_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _)]
      dsimp only [F]
      rw [← mul_sub, show Complex.I * (((-Real.pi) * x : ℝ) : ℂ) = -(Complex.I * ((Real.pi * x : ℝ) : ℂ)) by push_cast; ring]
      have hsinC : Complex.exp (Complex.I * ((Real.pi * x : ℝ) : ℂ)) - Complex.exp (-(Complex.I * ((Real.pi * x : ℝ) : ℂ))) =
          2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
        rw [show Complex.I * ((Real.pi * x : ℝ) : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by ring,
          show -(((Real.pi * x : ℝ) : ℂ) * Complex.I) = (-((Real.pi * x : ℝ) : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
        ring
      rw [hsinC]
      push_cast
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hx]
    rw [hftc, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hx)]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.ofReal_ne_zero.mpr hx]

/-- Exact inverse Fourier representation of `sincBasis1D a x`. -/
theorem sincBasis1D_eq_invFourier (a : ℤ) (x : ℝ) :
    (sincBasis1D a x : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * ((k * (a : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) := by
  unfold sincBasis1D
  rw [← invFourier1D_Icc_pi (x - (a : ℝ))]
  congr 1
  refine intervalIntegral.integral_congr fun k _ => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **3D Ball Bernstein `L^∞` Estimate**:
for any `fhat ∈ L²(B(0, R))` (`R > 0`) and any `x : Vec3`,
`‖(2π)⁻³ ∫_{B(0, R)} fhat(k) e^{i ⟪k, x⟫} dk‖ ≤ √((4/3) π R³ / (2π)³) * √((2π)⁻³ ∫_{B(0, R)} ‖fhat(k)‖² dk)`. -/
theorem bernstein_Linf_ball {R : ℝ} (hR : 0 < R) {fhat : Vec3 → ℂ}
    (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R))) (x : Vec3) :
    ‖((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
        ∫ k in Metric.ball (0 : Vec3) R, fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ ≤
      Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
        Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : IntegrableOn (fun k : Vec3 => ‖fhat k‖) (Metric.ball (0 : Vec3) R) volume :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)).norm
  have h2 : IntegrableOn (fun k : Vec3 => ‖fhat k‖ ^ 2) (Metric.ball (0 : Vec3) R) volume :=
    hf.norm.integrable_sq
  have hcs : (∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖) ^ 2 ≤
      volume.real (Metric.ball (0 : Vec3) R) * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2 := by
    let V := volume.real (Metric.ball (0 : Vec3) R)
    let I1 := ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖
    let I2 := ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2
    have hVpos : 0 < V := by dsimp only [V]; rw [volume_real_ball_vec3 hR]; positivity
    have hq : 0 ≤ ∫ k in Metric.ball (0 : Vec3) R, (V * ‖fhat k‖ - I1) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexpand : ∫ k in Metric.ball (0 : Vec3) R, (V * ‖fhat k‖ - I1) ^ 2 = V ^ 2 * I2 - V * I1 ^ 2 := by
      have heq : (fun k : Vec3 => (V * ‖fhat k‖ - I1) ^ 2) =
          fun k => (V ^ 2 * ‖fhat k‖ ^ 2 - 2 * V * I1 * ‖fhat k‖) + I1 ^ 2 := by
        ext k; ring
      have hsub_int : IntegrableOn (fun k : Vec3 => V ^ 2 * ‖fhat k‖ ^ 2 - 2 * V * I1 * ‖fhat k‖)
          (Metric.ball (0 : Vec3) R) volume :=
        (h2.const_mul (V ^ 2)).sub (h1.const_mul (2 * V * I1))
      rw [heq, integral_add hsub_int (integrableOn_const (hs := measure_ball_lt_top.ne)),
        integral_sub (h2.const_mul (V ^ 2)) (h1.const_mul (2 * V * I1)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      dsimp only [V, I1, I2]; ring
    rw [hexpand] at hq
    nlinarith
  have hnorm_le : ‖∫ k in Metric.ball (0 : Vec3) R, fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ ≤
      ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hfac_norm : ‖((2 * Real.pi) ^ 3 : ℂ)⁻¹‖ = ((2 * Real.pi) ^ 3)⁻¹ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hfac_norm]
  have hrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun _ => norm_nonneg _),
    Real.sqrt_mul (by rw [volume_real_ball_vec3 hR]; positivity), volume_real_ball_vec3 hR] at hrt
  calc ((2 * Real.pi) ^ 3)⁻¹ *
        ‖∫ k in Metric.ball (0 : Vec3) R, fhat k * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))‖
      ≤ ((2 * Real.pi) ^ 3)⁻¹ * (Real.sqrt ((4 / 3 : ℝ) * Real.pi * R ^ 3) *
          Real.sqrt (∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans hrt) (by positivity)
    _ = Real.sqrt (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (2 * Real.pi) ^ 3) *
          Real.sqrt (((2 * Real.pi) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2) := by
        rw [Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ 3)⁻¹), Real.sqrt_inv]
        have hpos : 0 < Real.sqrt ((2 * Real.pi) ^ 3) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hpos.ne', (show (2 * Real.pi) ^ 3 ≠ 0 by positivity)]
        rw [Real.sq_sqrt (by positivity)]; ring

/-- **3D Ball Bernstein Gradient Estimate**:
for any `fhat ∈ L²(B(0, R))` (`R > 0`),
`∫_{B(0, R)} ‖k‖² ‖fhat(k)‖² dk ≤ R² ∫_{B(0, R)} ‖fhat(k)‖² dk`. -/
theorem bernstein_grad_ball {R : ℝ} (_hR : 0 < R) {fhat : Vec3 → ℂ}
    (hf : MemLp fhat 2 (volume.restrict (Metric.ball (0 : Vec3) R))) :
    ∫ k in Metric.ball (0 : Vec3) R, ‖k‖ ^ 2 * ‖fhat k‖ ^ 2 ≤
      R ^ 2 * ∫ k in Metric.ball (0 : Vec3) R, ‖fhat k‖ ^ 2 := by
  have h2 : IntegrableOn (fun k : Vec3 => ‖fhat k‖ ^ 2) (Metric.ball (0 : Vec3) R) volume :=
    hf.norm.integrable_sq
  have h1 : IntegrableOn (fun k : Vec3 => ‖k‖ ^ 2 * ‖fhat k‖ ^ 2) (Metric.ball (0 : Vec3) R) volume := by
    refine (h2.const_mul (R ^ 2)).mono'
      ((continuous_norm.pow 2).aestronglyMeasurable.mul h2.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun k hk => ?_
    have hklt : ‖k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hk
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg k) hklt.le 2) (sq_nonneg _)
  rw [← integral_const_mul]
  refine setIntegral_mono_on h1 (h2.const_mul (R ^ 2)) measurableSet_ball fun k hk => ?_
  have hklt : ‖k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hk
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg k) hklt.le 2) (sq_nonneg _)

end PauliFierzUV.Foundations.Analysis.Fourier
