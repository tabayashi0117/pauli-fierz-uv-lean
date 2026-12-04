import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PauliFierzUV.PaperII.PartI.AngularIntegrals

/-!
# Paper II, Part II: Field Kernels, Schur Tests, and Perturbation Lemmas

This file formalizes the kernel bounds, Schur-test estimates, and perturbation inequalities
used in Sections 8, 9, 10 and Appendices B and F of Paper II (`arXiv:2610.34125`):

1. **Lemma 8.1 (`lem:607N`, Appendix B)**: point-variance kernel
   `κ_S(r) = (1/(2π²r)) ∫₀^π S(k)² sin(kr) dk` satisfies `|κ_S(r)| ≤ min(1/4, (1 + V_S)/(2π²r²))`,
   and its ball integral is `≤ (2(1 + V_S)/π) D`.
2. **Sharp cutoff kernel (Lemma 8.3 Step 1)** and **Coulomb kernel (Theorem 8.4 Step 5)**:
   exact 3D ball integrals `∫_{B(0,D)} |w|⁻² = 4π D`, `∫_{B(0,D)} |w|⁻¹ = 2π D²`,
   `0 ≤ (1 - cos(πr))/(2π²r²) ≤ min(1/4, 1/(π²r²))`, and integral bounds `2D/π` and `D²/2`.
3. **Symmetric Schur's test** (measure-theoretic and finite-sum) for scalar and
   Hilbert-space-valued kernels (used in Lemma 8.1, Lemma 10.1 `lem:Mw`, and
   Proposition 8.1 `prop:Mprime`).
4. **Saturation gradient inequality** (`sec7_proof.tex:30`): `4 u e^{-2u/τ} ≤ 2τ / e`.
5. **Non-commuting vector AM-GM (`thm:gauge` Step 2)** and **Corollary 8.5 (`cor:far`)**
   algebraic bound `κ_η ≤ 8 c ā E_box / μ`.
6. **Lemma F.1 (`lem:Wpm`, Appendix F)**: exact `(W±)` lower and upper quadratic-form
   perturbation bounds and periodization spectral-infimum shift.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace PauliFierzUV.PaperII

open PauliFierzUV.Foundations.Analysis PauliFierzUV.PaperII.PartI

/-! ### 1. Exact 3D ball integrals of `|w|⁻²` and `|w|⁻¹` -/

/-- Exact 3D ball integral `∫_{B(0, D)} 1 / ‖w‖² d³w = 4 π D` for `D > 0`. -/
theorem integral_ball_inv_norm_sq {D : ℝ} (hD : 0 < D) :
    ∫ w in Metric.ball (0 : Vec3) D, (1 / ‖w‖ ^ 2) = 4 * π * D := by
  let Φ : ℝ → ℝ := (Ioo (0 : ℝ) D).indicator (fun r => 1 / r ^ 2)
  have hΦ_m : Measurable Φ :=
    (measurable_const.div (measurable_id.pow_const 2)).indicator measurableSet_Ioo
  have hmul : (fun r : ℝ => r ^ 2 * Φ r) = (Ioo (0 : ℝ) D).indicator (fun _ => (1 : ℝ)) := by
    ext r
    by_cases hr : r ∈ Ioo (0 : ℝ) D
    · have hr0 : r ≠ 0 := hr.1.ne'
      simp only [Φ, Set.indicator_of_mem hr]
      field_simp [hr0]
    · simp [Φ, Set.indicator_of_notMem hr]
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    rw [hmul]
    have hsub : Ioo (0 : ℝ) D ⊆ Ioi (0 : ℝ) := fun r hr => hr.1
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioo]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hset_eq : (∫ w in Metric.ball (0 : Vec3) D, (1 / ‖w‖ ^ 2)) = ∫ w : Vec3, Φ ‖w‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    by_cases hmem : w ∈ Metric.ball (0 : Vec3) D
    · have hnorm : ‖w‖ < D := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      simp [Φ, Set.indicator_of_mem hmem, Set.indicator_of_mem (show ‖w‖ ∈ Ioo 0 D from ⟨hw_pos, hnorm⟩)]
    · have hnorm : ¬ ‖w‖ < D := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      have hnot : ‖w‖ ∉ Ioo (0 : ℝ) D := fun h => hnorm h.2
      simp [Φ, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
  rw [hset_eq, integral_radial_vec3 Φ hΦ_m hΦ_int, hmul]
  have hsub : Ioo (0 : ℝ) D ⊆ Ioi (0 : ℝ) := fun r hr => hr.1
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 hsub,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Exact 3D ball integral `∫_{B(0, D)} 1 / ‖w‖ d³w = 2 π D²` for `D > 0`. -/
theorem integral_ball_inv_norm {D : ℝ} (hD : 0 < D) :
    ∫ w in Metric.ball (0 : Vec3) D, (1 / ‖w‖) = 2 * π * D ^ 2 := by
  let Φ : ℝ → ℝ := (Ioo (0 : ℝ) D).indicator (fun r => 1 / r)
  have hΦ_m : Measurable Φ :=
    (measurable_const.div measurable_id).indicator measurableSet_Ioo
  have hmul : (fun r : ℝ => r ^ 2 * Φ r) = (Ioo (0 : ℝ) D).indicator (fun r => r) := by
    ext r
    by_cases hr : r ∈ Ioo (0 : ℝ) D
    · have hr0 : r ≠ 0 := hr.1.ne'
      simp only [Φ, Set.indicator_of_mem hr]
      field_simp [hr0]
    · simp [Φ, Set.indicator_of_notMem hr]
  have hΦ_int : IntegrableOn (fun r => r ^ 2 * Φ r) (Ioi 0) := by
    rw [hmul]
    have hsub : Ioo (0 : ℝ) D ⊆ Ioi (0 : ℝ) := fun r hr => hr.1
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioo]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
    exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hset_eq : (∫ w in Metric.ball (0 : Vec3) D, (1 / ‖w‖)) = ∫ w : Vec3, Φ ‖w‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    have h0 : ({(0 : Vec3)} : Set Vec3)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : Vec3)
    filter_upwards [h0] with w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    by_cases hmem : w ∈ Metric.ball (0 : Vec3) D
    · have hnorm : ‖w‖ < D := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      simp [Φ, Set.indicator_of_mem hmem, Set.indicator_of_mem (show ‖w‖ ∈ Ioo 0 D from ⟨hw_pos, hnorm⟩)]
    · have hnorm : ¬ ‖w‖ < D := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      have hnot : ‖w‖ ∉ Ioo (0 : ℝ) D := fun h => hnorm h.2
      simp [Φ, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
  rw [hset_eq, integral_radial_vec3 Φ hΦ_m hΦ_int, hmul]
  have hsub : Ioo (0 : ℝ) D ⊆ Ioi (0 : ℝ) := fun r hr => hr.1
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 hsub,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hD.le,
    integral_id]
  ring

/-! ### 2. Point-variance kernel `κ_S` (Paper II, Lemma 8.1 `lem:607N` & Lemma 8.3 Step 1) -/

/-- Radial kernel `κ_S(r) = (1 / (2 π² r)) ∫₀^π S(k)² sin(k r) dk` (Appendix B, Proof of
Lemma 8.1 `lem:607N`). -/
noncomputable def kappaS (S : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 / (2 * π ^ 2 * r) * ∫ k in (0 : ℝ)..π, S k ^ 2 * Real.sin (k * r)

/-- **Paper II, Lemma 8.1 (`lem:607N`), uniform short-distance bound**:
if `|S k| ≤ 1` on `[0, π]`, then `|κ_S(r)| ≤ 1 / 4` for all `r > 0`. -/
theorem abs_kappaS_le_quarter {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Icc 0 π))
    (hS_le : ∀ k ∈ Icc (0 : ℝ) π, |S k| ≤ 1) {r : ℝ} (hr : 0 < r) :
    |kappaS S r| ≤ 1 / 4 := by
  unfold kappaS
  rw [abs_mul, abs_of_pos (show 0 < 1 / (2 * π ^ 2 * r) by positivity)]
  have hint : IntervalIntegrable (fun k => S k ^ 2 * Real.sin (k * r)) volume 0 π := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le Real.pi_pos.le]
    exact (hS_cont.pow 2).mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn
  have hle_int : |∫ k in (0 : ℝ)..π, S k ^ 2 * Real.sin (k * r)| ≤ ∫ k in (0 : ℝ)..π, k * r := by
    calc
      |∫ k in (0 : ℝ)..π, S k ^ 2 * Real.sin (k * r)|
          ≤ ∫ k in (0 : ℝ)..π, |S k ^ 2 * Real.sin (k * r)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ k in (0 : ℝ)..π, k * r := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le hint.abs
              ((continuous_id.mul continuous_const).intervalIntegrable 0 π) fun k hk => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hS2 : S k ^ 2 ≤ 1 := by
              have h1 := hS_le k hk
              rw [← sq_abs]
              nlinarith [abs_nonneg (S k)]
            have hsin : |Real.sin (k * r)| ≤ k * r := by
              have hkr : 0 ≤ k * r := mul_nonneg hk.1 hr.le
              simpa [abs_of_nonneg hkr] using Real.abs_sin_le_abs (x := k * r)
            nlinarith [abs_nonneg (Real.sin (k * r))]
  have heval : ∫ k in (0 : ℝ)..π, k * r = π ^ 2 / 2 * r := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [heval] at hle_int
  have hmul := mul_le_mul_of_nonneg_left hle_int (show 0 ≤ 1 / (2 * π ^ 2 * r) by positivity)
  have hrhs : 1 / (2 * π ^ 2 * r) * (π ^ 2 / 2 * r) = 1 / 4 := by
    field_simp [Real.pi_pos.ne', hr.ne']
    ring
  linarith

/-- **Paper II, Lemma 8.1 (`lem:607N`), inverse-square decay bound**:
if `S` is differentiable on `[0, π]` with continuous derivative `(S²)'`, `S 0 = 1`, `S π = 0`,
and `V_S = ∫₀^π |(S²)'(k)| dk`, then `|κ_S(r)| ≤ (1 + V_S) / (2 π² r²)` for all `r > 0`. -/
theorem abs_kappaS_le_inv_sq {S S2' : ℝ → ℝ}
    (hS0 : S 0 = 1) (hSπ : S π = 0)
    (hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun t => S t ^ 2) (S2' k) k)
    (hS2'_int : IntervalIntegrable S2' volume 0 π)
    {r : ℝ} (hr : 0 < r) :
    |kappaS S r| ≤ (1 + ∫ k in (0 : ℝ)..π, |S2' k|) / (2 * π ^ 2 * r ^ 2) := by
  -- Integration by parts with `u(k) = S(k)²`, `v(k) = -cos(k r) / r`, `v'(k) = sin(k r)`
  have hv_deriv : ∀ k ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt (fun t => -Real.cos (t * r) / r) (Real.sin (k * r)) k := by
    intro k _
    have h1 : HasDerivAt (fun t => t * r) r k := by simpa using (hasDerivAt_id' k).mul_const r
    have h2 : HasDerivAt (fun t => Real.cos (t * r)) (-Real.sin (k * r) * r) k := h1.cos
    have h3 : HasDerivAt (fun t => -Real.cos (t * r) / r) (-(-Real.sin (k * r) * r) / r) k :=
      h2.neg.div_const r
    convert h3 using 1
    field_simp [hr.ne']
  have hv'_int : IntervalIntegrable (fun k => Real.sin (k * r)) volume 0 π :=
    (Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 π
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv hv_deriv hS2'_int hv'_int
  -- Evaluate boundary term `[S(k)² * (-cos(k r) / r)]_0^π = 1 / r`
  have hbdry : S π ^ 2 * (-Real.cos (π * r) / r) - S 0 ^ 2 * (-Real.cos (0 * r) / r) = 1 / r := by
    rw [hSπ, hS0]
    simp
    ring
  rw [hbdry] at hibp
  have hint_bound : |∫ k in (0 : ℝ)..π, S k ^ 2 * Real.sin (k * r)| ≤
      (1 + ∫ k in (0 : ℝ)..π, |S2' k|) / r := by
    rw [hibp]
    have htri : |1 / r - ∫ k in (0 : ℝ)..π, S2' k * (-Real.cos (k * r) / r)| ≤
        |1 / r| + |∫ k in (0 : ℝ)..π, S2' k * (-Real.cos (k * r) / r)| := abs_sub _ _
    have hterm_int : |∫ k in (0 : ℝ)..π, S2' k * (-Real.cos (k * r) / r)| ≤
        (∫ k in (0 : ℝ)..π, |S2' k|) / r := by
      have hint_prod : IntervalIntegrable (fun k => S2' k * (-Real.cos (k * r) / r)) volume 0 π :=
        hS2'_int.mul_continuousOn
          ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).neg.div_const r).continuousOn
      calc
        |∫ k in (0 : ℝ)..π, S2' k * (-Real.cos (k * r) / r)|
            ≤ ∫ k in (0 : ℝ)..π, |S2' k * (-Real.cos (k * r) / r)| :=
              intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ k in (0 : ℝ)..π, |S2' k| / r := by
              refine intervalIntegral.integral_mono_on Real.pi_pos.le hint_prod.abs
                (hS2'_int.abs.div_const r) fun k _ => ?_
              rw [abs_mul, abs_div, abs_neg, abs_of_pos hr, div_eq_mul_inv]
              have hcos : |Real.cos (k * r)| ≤ 1 := Real.abs_cos_le_one _
              have h1 := mul_le_mul_of_nonneg_left hcos (abs_nonneg (S2' k))
              calc
                |S2' k| * (|Real.cos (k * r)| * r⁻¹) = (|S2' k| * |Real.cos (k * r)|) * r⁻¹ := by ring
                _ ≤ (|S2' k| * 1) * r⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hr.le)
                _ = |S2' k| * r⁻¹ := by ring
        _ = (∫ k in (0 : ℝ)..π, |S2' k|) / r := intervalIntegral.integral_div r _
    rw [abs_of_pos (div_pos one_pos hr)] at htri
    linarith [show 1 / r + (∫ k in (0 : ℝ)..π, |S2' k|) / r =
      (1 + ∫ k in (0 : ℝ)..π, |S2' k|) / r by ring]
  unfold kappaS
  rw [abs_mul, abs_of_pos (show 0 < 1 / (2 * π ^ 2 * r) by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hint_bound (show 0 ≤ 1 / (2 * π ^ 2 * r) by positivity)
  have hrhs : 1 / (2 * π ^ 2 * r) * ((1 + ∫ k in (0 : ℝ)..π, |S2' k|) / r) =
      (1 + ∫ k in (0 : ℝ)..π, |S2' k|) / (2 * π ^ 2 * r ^ 2) := by
    field_simp [Real.pi_pos.ne', hr.ne']
  linarith

/-- **Paper II, Lemma 8.1 (`lem:607N`), ball integral bound**:
`∫_{B(0, D)} (1 + V_S) / (2 π² |w|²) d³w = (2 (1 + V_S) / π) D`. -/
theorem lemma_607N_ball_integral (V_S : ℝ) {D : ℝ} (hD : 0 < D) :
    ∫ w in Metric.ball (0 : Vec3) D, (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2) =
      2 * (1 + V_S) / π * D := by
  have hrew : (fun w : Vec3 => (1 + V_S) / (2 * π ^ 2 * ‖w‖ ^ 2)) =
      fun w => ((1 + V_S) / (2 * π ^ 2)) * (1 / ‖w‖ ^ 2) := by
    ext w; ring
  rw [hrew, integral_const_mul, integral_ball_inv_norm_sq hD]
  field_simp [Real.pi_pos.ne']
  ring

/-- **Paper II, Lemma 8.3 (`lem:trace`), Step 1 sharp-cutoff kernel**:
`κ_sharp(r) = (1 - cos(π r)) / (2 π² r²)` satisfies `0 ≤ κ_sharp(r) ≤ min (1/4) (1/(π² r²))`. -/
lemma sharp_cutoff_kernel_bounds {r : ℝ} (hr : 0 < r) :
    0 ≤ (1 - Real.cos (π * r)) / (2 * π ^ 2 * r ^ 2) ∧
    (1 - Real.cos (π * r)) / (2 * π ^ 2 * r ^ 2) ≤ 1 / 4 ∧
    (1 - Real.cos (π * r)) / (2 * π ^ 2 * r ^ 2) ≤ 1 / (π ^ 2 * r ^ 2) := by
  have hden : 0 < 2 * π ^ 2 * r ^ 2 := by positivity
  have hcos1 : Real.cos (π * r) ≤ 1 := Real.cos_le_one _
  have hcos_neg1 : -1 ≤ Real.cos (π * r) := Real.neg_one_le_cos _
  have hnn : 0 ≤ (1 - Real.cos (π * r)) / (2 * π ^ 2 * r ^ 2) :=
    div_nonneg (by linarith) hden.le
  have hle_inv : (1 - Real.cos (π * r)) / (2 * π ^ 2 * r ^ 2) ≤ 1 / (π ^ 2 * r ^ 2) := by
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith
  have hle_quarter : (1 - Real.cos (π * r)) / (2 * π ^ 2 * r ^ 2) ≤ 1 / 4 := by
    have hhalf : 1 - Real.cos (π * r) = 2 * Real.sin (π * r / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (π * r / 2)
      have harg : 2 * (π * r / 2) = π * r := by ring
      rw [harg] at h2
      linarith [Real.sin_sq_add_cos_sq (π * r / 2)]
    have hsin : |Real.sin (π * r / 2)| ≤ π * r / 2 := by
      have hpos : 0 ≤ π * r / 2 := by positivity
      simpa [abs_of_nonneg hpos] using Real.abs_sin_le_abs (x := π * r / 2)
    have hsin_sq : Real.sin (π * r / 2) ^ 2 ≤ (π * r / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [hhalf, div_le_iff₀ hden]
    nlinarith
  exact ⟨hnn, hle_quarter, hle_inv⟩

/-- **Paper II, Lemma 8.3 (`lem:trace`), Step 1 ball integral**:
`∫_{B(0, D/2)} 1 / (π² |w|²) d³w = 2 D / π`. -/
theorem lemma_trace_step1_ball_integral {D : ℝ} (hD : 0 < D) :
    ∫ w in Metric.ball (0 : Vec3) (D / 2), 1 / (π ^ 2 * ‖w‖ ^ 2) = 2 * D / π := by
  have hrew : (fun w : Vec3 => 1 / (π ^ 2 * ‖w‖ ^ 2)) = fun w => (1 / π ^ 2) * (1 / ‖w‖ ^ 2) := by
    ext w; ring
  rw [hrew, integral_const_mul, integral_ball_inv_norm_sq (half_pos hD)]
  field_simp [Real.pi_pos.ne']
  ring

/-- **Paper II, Theorem 8.4 (`thm:gauge`), Step 5 Coulomb kernel ball integral**:
`∫_{B(0, D)} 1 / (4 π |w|) d³w = D² / 2`. -/
theorem thm_gauge_step5_coulomb_integral {D : ℝ} (hD : 0 < D) :
    ∫ w in Metric.ball (0 : Vec3) D, 1 / (4 * π * ‖w‖) = D ^ 2 / 2 := by
  have hrew : (fun w : Vec3 => 1 / (4 * π * ‖w‖)) = fun w => (1 / (4 * π)) * (1 / ‖w‖) := by
    ext w; ring
  rw [hrew, integral_const_mul, integral_ball_inv_norm hD]
  field_simp [Real.pi_pos.ne']
  ring

/-! ### 3. Symmetric Schur's test (finite-sum and Hilbert-space integral) -/

/-- Finite symmetric Schur's test for quadratic forms with nonnegative weights:
if `K i j = K j i ≥ 0` and `∀ i ∈ s, ∑ j ∈ s, K i j ≤ M`, then
`∑ i ∈ s, ∑ j ∈ s, |a i| * K i j * |a j| ≤ M * ∑ i ∈ s, a i ^ 2`. -/
theorem schur_test_finset {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ) (a : ι → ℝ) {M : ℝ}
    (hK_nn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hK_symm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hK_row : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ M) :
    ∑ i ∈ s, ∑ j ∈ s, |a i| * K i j * |a j| ≤ M * ∑ i ∈ s, a i ^ 2 := by
  have ham : ∀ i ∈ s, ∀ j ∈ s, |a i| * K i j * |a j| ≤
      (a i ^ 2 * K i j + K i j * a j ^ 2) / 2 := by
    intro i hi j hj
    have h1 : 2 * (|a i| * |a j|) ≤ a i ^ 2 + a j ^ 2 := by
      have : 0 ≤ (|a i| - |a j|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    have hK := hK_nn i hi j hj
    nlinarith
  have hsum1 : ∑ i ∈ s, ∑ j ∈ s, |a i| * K i j * |a j| ≤
      ∑ i ∈ s, ∑ j ∈ s, (a i ^ 2 * K i j + K i j * a j ^ 2) / 2 :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ham i hi j hj
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, (a i ^ 2 * K i j + K i j * a j ^ 2) / 2 =
      (1 / 2) * (∑ i ∈ s, a i ^ 2 * ∑ j ∈ s, K i j) +
      (1 / 2) * (∑ j ∈ s, a j ^ 2 * ∑ i ∈ s, K j i) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i ^ 2 * K i j + K i j * a j ^ 2) / 2 =
        (1 / 2) * (a i ^ 2 * ∑ j ∈ s, K i j) + (1 / 2) * (∑ j ∈ s, K i j * a j ^ 2) := by
      intro i _
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hK_symm i hi j hj]
    ring
  have hbound : ∑ i ∈ s, a i ^ 2 * ∑ j ∈ s, K i j ≤ M * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hK_row i hi) (sq_nonneg _)
  linarith

/-- Hilbert-space finite Schur's test: for vectors `v : ι → E` in a real inner product space,
if `∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ M`, then
`‖∑ i ∈ s, a i • v i‖² ≤ M * ∑ i ∈ s, a i ^ 2`. -/
theorem hilbert_schur_test_finset {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (v : ι → E) (a : ι → ℝ) {M : ℝ}
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ M) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ M * ∑ i ∈ s, a i ^ 2 := by
  have hexp : ‖∑ i ∈ s, a i • v i‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, a i * ⟪v i, v j⟫_ℝ * a j := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp]
  calc
    ∑ i ∈ s, ∑ j ∈ s, a i * ⟪v i, v j⟫_ℝ * a j
        ≤ ∑ i ∈ s, ∑ j ∈ s, |a i| * |⟪v i, v j⟫_ℝ| * |a j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc
            a i * ⟪v i, v j⟫_ℝ * a j ≤ |a i * ⟪v i, v j⟫_ℝ * a j| := le_abs_self _
            _ = |a i| * |⟪v i, v j⟫_ℝ| * |a j| := by rw [abs_mul, abs_mul]
    _ ≤ M * ∑ i ∈ s, a i ^ 2 :=
          schur_test_finset s (fun i j => |⟪v i, v j⟫_ℝ|) a
            (fun _ _ _ _ => abs_nonneg _)
            (fun _ _ _ _ => by rw [real_inner_comm])
            hrow

/-! ### 4. Saturation gradient inequality (`sec7_proof.tex:30`, `sec6_shell.tex:54`) -/

/-- **Paper II, Lemma 10.1 (`lem:Mw`) & Proposition 9.1 Step 2**:
`4 u exp(-2 u / τ) ≤ 2 τ / e` for all `u ≥ 0` and `τ > 0`.
This gives `|∂_A sat_τ(u'_Q / |Q|)|² ≤ 2 τ / (e |Q|)`. -/
theorem sat_grad_sq_le {τ u : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) :
    4 * u * Real.exp (-2 * u / τ) ≤ 2 * τ / Real.exp 1 := by
  set t : ℝ := 2 * u / τ
  have ht : 0 ≤ t := by positivity
  have hexp : t ≤ Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1)
    linarith
  have hprod : t * Real.exp (-t) ≤ (Real.exp 1)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t)).le
    have h2 : Real.exp (t - 1) * Real.exp (-t) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_add, show t - 1 + -t = -1 by ring, Real.exp_neg]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * τ by positivity)
  have hlhs : 2 * τ * (t * Real.exp (-t)) = 4 * u * Real.exp (-2 * u / τ) := by
    dsimp only [t]
    have he : -(2 * u / τ) = -2 * u / τ := by ring
    rw [he]
    field_simp [hτ.ne']
    ring
  have hrhs : 2 * τ * (Real.exp 1)⁻¹ = 2 * τ / Real.exp 1 := by rw [div_eq_mul_inv]
  linarith

/-! ### 5. Surgery vector AM-GM (`thm:gauge` Step 2) and Corollary 8.5 (`cor:far`) -/

/-- **Paper II, Theorem 8.4 (`thm:gauge`) Step 2**:
in any real or complex inner product space (hence for non-commuting operators applied to a vector),
for every `η ∈ (0, 1)`, `‖a + b‖² ≥ (1 - η) ‖a‖² - (η⁻¹ - 1) ‖b‖²`. -/
theorem norm_add_sq_ge_amgm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {η : ℝ} (hη0 : 0 < η) (a b : E) :
    (1 - η) * ‖a‖ ^ 2 - (η⁻¹ - 1) * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have hsq_nn : 0 ≤ ‖(Real.sqrt η : ℂ) • a + ((Real.sqrt η : ℂ))⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hη0.le,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hη0).ne'), one_mul] at hsq_nn
  have hadd : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re ⟪a, b⟫_ℂ + ‖b‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) a b
  linarith

/-- **Paper II, Corollary 8.5 (`cor:far`), coupling constant bound**:
with `η = μ / (16 E_box)` and `0 < μ ≤ E_box`, `κ_η = (c ā / 2) (η⁻¹ - 1) ≤ 8 c ā E_box / μ`. -/
theorem cor_far_kappa_eta_le {c aBar Ebox μ : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ aBar) (_hE : 0 < Ebox) (_hμ : 0 < μ) :
    let η := μ / (16 * Ebox)
    c * aBar / 2 * (η⁻¹ - 1) ≤ 8 * c * aBar * Ebox / μ := by
  intro η
  have hη_inv : η⁻¹ = 16 * Ebox / μ := by
    dsimp only [η]; rw [inv_div]
  rw [hη_inv]
  have h1 : 16 * Ebox / μ - 1 ≤ 16 * Ebox / μ := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c * aBar / 2 by positivity)
  have heq : c * aBar / 2 * (16 * Ebox / μ) = 8 * c * aBar * Ebox / μ := by ring
  linarith

/-! ### 6. Lemma F.1 (`lem:Wpm`, Appendix F): `(W±)` quadratic-form perturbation -/

/-- **Paper II, Appendix F Lemma F.1 (`lem:Wpm`)**:
if the magnetic kinetic form satisfies `(1 - δ) T - (C_W / δ) B² ≤ T_pert ≤ (1 + δ) T + C_W (1 + δ⁻¹) B²`
and `|V_pert - V| ≤ t' F Lip * B` with `0 ≤ V` and `0 < σ`, then the shifted form
`h_tilde = T + V + σ` satisfies `(W±)` with `C'_W = C_W + (t' F Lip)² / (4 σ)`. -/
theorem lemma_Wpm_form_bounds {T T_pert V V_pert σ B C_W t' F Lip δ : ℝ}
    (hV : 0 ≤ V) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT_lo : (1 - δ) * T - C_W / δ * B ^ 2 ≤ T_pert)
    (hT_hi : T_pert ≤ (1 + δ) * T + C_W * (1 + δ⁻¹) * B ^ 2)
    (hV_lip : |V_pert - V| ≤ t' * F * Lip * B) :
    let C'_W := C_W + (t' * F * Lip) ^ 2 / (4 * σ)
    (1 - δ) * (T + V + σ) - C'_W / δ * B ^ 2 ≤ T_pert + V_pert + σ ∧
    T_pert + V_pert + σ ≤ (1 + δ) * (T + V + σ) + C'_W * (1 + δ⁻¹) * B ^ 2 := by
  intro C'_W
  have hamgm : t' * F * Lip * B ≤ δ * σ + (t' * F * Lip) ^ 2 / (4 * δ * σ) * B ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (δ * σ) - t' * F * Lip * B / (2 * Real.sqrt (δ * σ))) ^ 2 :=
      sq_nonneg _
    have hds : 0 < δ * σ := mul_pos hδ0 hσ
    have hs_pos : 0 < Real.sqrt (δ * σ) := Real.sqrt_pos.2 hds
    have hexp : (Real.sqrt (δ * σ) - t' * F * Lip * B / (2 * Real.sqrt (δ * σ))) ^ 2 =
        δ * σ - t' * F * Lip * B + (t' * F * Lip) ^ 2 / (4 * δ * σ) * B ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hds.le, div_pow, mul_pow, mul_pow (2 : ℝ), Real.sq_sqrt hds.le]
      field_simp [hs_pos.ne', hds.ne']
      ring
    linarith
  have hV_lo : V - δ * σ - (t' * F * Lip) ^ 2 / (4 * δ * σ) * B ^ 2 ≤ V_pert := by
    have := (abs_le.1 hV_lip).1; linarith
  have hV_hi : V_pert ≤ V + δ * σ + (t' * F * Lip) ^ 2 / (4 * δ * σ) * B ^ 2 := by
    have := (abs_le.1 hV_lip).2; linarith
  have hC'_div : C'_W / δ = C_W / δ + (t' * F * Lip) ^ 2 / (4 * δ * σ) := by
    dsimp only [C'_W]; field_simp [hδ0.ne', hσ.ne']
  have hC'_mul : (t' * F * Lip) ^ 2 / (4 * δ * σ) * B ^ 2 ≤
      ((t' * F * Lip) ^ 2 / (4 * σ)) * (1 + δ⁻¹) * B ^ 2 := by
    have h1 : (t' * F * Lip) ^ 2 / (4 * δ * σ) = ((t' * F * Lip) ^ 2 / (4 * σ)) * δ⁻¹ := by
      field_simp [hδ0.ne', hσ.ne']
    rw [h1]
    have hnn : 0 ≤ (t' * F * Lip) ^ 2 / (4 * σ) * B ^ 2 := by positivity
    nlinarith
  constructor
  · have hδV : 0 ≤ δ * V := mul_nonneg hδ0.le hV
    rw [hC'_div]
    linarith
  · dsimp only [C'_W]
    have hδV : 0 ≤ δ * V := mul_nonneg hδ0.le hV
    linarith

/-- **Paper II, Appendix F Lemma F.1 (`lem:Wpm`), spectral-infimum shift**:
if `E_inf + σ ≥ ((1 - δ) / (1 + δ)) (E_L + σ) - δ`, then
`E_inf ≥ ((1 - δ) / (1 + δ)) E_L - δ - (2 δ / (1 + δ)) σ`. -/
theorem lemma_Wpm_inf_shift {E_inf E_L σ δ : ℝ} (hδ : -1 < δ)
    (h : (1 - δ) / (1 + δ) * (E_L + σ) - δ ≤ E_inf + σ) :
    (1 - δ) / (1 + δ) * E_L - δ - 2 * δ / (1 + δ) * σ ≤ E_inf := by
  have h1 : 1 + δ ≠ 0 := by linarith
  have hident : (1 - δ) / (1 + δ) * (E_L + σ) - δ - σ =
      (1 - δ) / (1 + δ) * E_L - δ - 2 * δ / (1 + δ) * σ := by
    field_simp [h1]
    ring
  linarith

end PauliFierzUV.PaperII
