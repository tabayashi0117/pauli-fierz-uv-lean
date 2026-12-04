import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.AnalyticExtension
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.PaperI.FiniteModeModel
import PauliFierzUV.PaperI.NonConcentrationAlg
import PauliFierzUV.PaperI.NonConcentrationH
import PauliFierzUV.PaperI.NeumannLower.ReflectionSpectral

/-!
# Paper I, Theorem 7.3 (`thm:sup`): Band-Limited Non-Concentration Inequality on Cubes

Paper I is arXiv:2610.34122. This module proves the complete analytic Theorem 7.3 (`thm:sup`):
there exists an absolute constant `C₁ ≥ 2` such that for every `1 ≤ s ≤ L`, `Υ ≥ 0`, cube center
`c ∈ ℝ³`, and real band-limited torus vector field `B : ℝ³ → ℝ³` with frequencies in `{|κ| < π}`
and weighted gradient bound
`∫_{(0,L)³} w_Q(x) |∇ B(x)|² dx ≤ Υ u'_Q` (`u'_Q = ‖P_div B‖²_{L²(Q)}`),
every integer `D ≥ C₁ (1 + s + log(1 + Υ))` satisfies
`‖curl B‖_{L²(Q)} ≤ (34 D⁶ / s) √u'_Q`.

## Architecture
1. **Section 1 — 1D Smooth Band-Limited Reproducing Kernel**:
   Using a `C^∞` bump `η ∈ ContDiffBump (0 : ℝ)` with `rIn = 1/2` and `rOut = 1/√3` (corresponding
   to frequency support in `(-2π/√3, 2π/√3)` and `η ≡ 1` on `[-π, π]` in angular frequency `κ`),
   we form `kernel1D (z : ℂ) := ∫ t : ℝ, exp(2π i t z) η(t) dt`. Five-fold 1D integration by parts
   yields `|kernel1D (u + iv)| ≤ C₁ (1 + |u|)⁻⁵ exp((2π/√3) |v|)` and the matching derivative bound.
   Mathlib's 1D Fourier inversion gives reproducing at real `x`, and a 1D ODE in `v = Im w` lifts
   reproducing to every `w ∈ ℂ` and `|κ| ≤ π` without invoking 3D Schwartz theory.
2. **Section 2 — `BandLimitedTorusField`, Entire Extension, Periodic Image Sum & Polydisc Bound**:
   - Step (i): tiling `ℝ³` by `L`-translates of `openCube c L` and applying Tonelli together with
     `NonConcentrationAlg.tsum_imageWeight_le_Cim_torusWeight` yields
     `∫_{ℝ³} imageWeight c y * ‖∇ B y‖² dy ≤ C_im * ∫_{(0,L)³} torusWeight L y (c - s/2) s * ‖∇ B y‖² dy`.
   - Step (ii): Cauchy–Schwarz on `curlExt w i = ∫_{ℝ³} kernel3D (w - y) * ϖ_i(y) dy` against
     `imageWeight c y` produces the exact polydisc supremum bound
     `‖curlExt w i‖ ≤ A_c exp(2π√3 s) (1 + √3 s)¹⁰ √(Υ u'_Q)` on `closedPolydisc3 (vecToComplex 3 c) s`.
3. **Section 3 — Steps (iii)–(v) Assembly (`paperI_theorem_7_3_nonConcentration`) & `torusPhysField`**:
   Wires `AnalyticExtension.polydisc_taylor_approx_openCube_re`, `ReflectionSpectral.qInvCube_cauchy_schwarz_dirichlet`,
   `NonConcentrationH.nonConc_step_iv_H_variational`, `ReflectionSpectral.qInvCube_sub_sqrt_le`,
   `ReflectionSpectral.paperI_reflection_and_L6_cube`, and `NonConcentrationAlg.{nonConc_step_v_assembly,exists_nonConc_C1}`,
   and provides the concrete constructor `bandLimitedTorusField_of_torusPhysField` for `FiniteModeModel.torusPhysField`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff InnerProductSpace ComplexConjugate ENNReal FourierTransform

noncomputable section

namespace PauliFierzUV.PaperI.NeumannLower

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Analysis.Polynomials
open PauliFierzUV.PaperI

/-! ### Section 1: 1D Reproducing Kernel, 5-Fold IBP Decay, and Complex Reproducing Formula -/

section OneDKernel

/-- 1D smooth bump function `η` equal to `1` on `[-1/2, 1/2]` and supported in `(-1/√3, 1/√3)`. -/
def nonConcBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1 / Real.sqrt 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : Real.sqrt 3 < 2 := by
      have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    exact one_div_lt_one_div_of_lt hsq3 hlt

/-- Exact integrability and value `∫_{-∞}^∞ (1 + |t|)⁻² dt = 2`. -/
private lemma integrable_and_integral_inv_one_add_abs_sq :
    Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) volume ∧
      ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹ = 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(1 + t)⁻¹) (((1 + x) ^ 2)⁻¹) x := by
    intro x hx
    have hpos : (1 : ℝ) + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 := (h1.fun_inv hpos).fun_neg
    exact h2.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hpos_int : IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := 1) (a := 0)
      (b := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop ?_
    · intro n
      have hcont : ContinuousOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Icc (0 : ℝ) (n : ℝ)) :=
        (continuousOn_const.add continuousOn_id |>.pow 2).inv₀ fun t ht => by
          have : (0 : ℝ) ≤ t := ht.1; change (1 + t) ^ 2 ≠ 0; positivity
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine Eventually.of_forall fun n => ?_
      have hcont : ContinuousOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Set.uIcc 0 (n : ℝ)) := by
        rw [Set.uIcc_of_le (Nat.cast_nonneg n)]
        exact (continuousOn_const.add continuousOn_id |>.pow 2).inv₀ fun t ht => by
          have : (0 : ℝ) ≤ t := ht.1; change (1 + t) ^ 2 ≠ 0; positivity
      have hnorm : ∫ t in (0 : ℝ)..(n : ℝ), ‖((1 + t) ^ 2)⁻¹‖ =
          ∫ t in (0 : ℝ)..(n : ℝ), ((1 + t) ^ 2)⁻¹ :=
        intervalIntegral.integral_congr fun t _ => Real.norm_of_nonneg (by positivity)
      rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (by rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at ht; exact ht.1))
        (hcont.intervalIntegrable)]
      have hnn : 0 ≤ (1 + (n : ℝ))⁻¹ := by positivity
      linarith
  have htend : Tendsto (fun t : ℝ => -(1 + t)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ => (1 : ℝ) + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have hval_pos : ∫ t in Ioi (0 : ℝ), ((1 + t) ^ 2)⁻¹ = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hpos_int htend]
    norm_num
  have hpos_abs : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) (Ioi (0 : ℝ)) volume := by
    refine hpos_int.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hval_pos_abs : ∫ t in Ioi (0 : ℝ), ((1 + |t|) ^ 2)⁻¹ = 1 := by
    trans (∫ t in Ioi (0 : ℝ), ((1 + t) ^ 2)⁻¹)
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    · exact hval_pos
  have hneg_abs : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) (Iio (0 : ℝ)) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun t : ℝ => -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext t; simp [Set.mem_Iio]
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hpos_abs
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
  have hval_neg_abs : ∫ t in Iio (0 : ℝ), ((1 + |t|) ^ 2)⁻¹ = 1 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun t : ℝ => -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext t; simp [Set.mem_Iio]
    have hstep := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) (Ioi (0 : ℝ))
    rw [hpre, hval_pos_abs] at hstep
    simpa only [abs_neg] using hstep
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub : (Set.univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ⊆ ({0} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, true_and,
        not_or, not_lt] at hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.2 hx.1)
    exact measure_mono_null hsub (measure_singleton 0)
  have hint_all : Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) volume := by
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae hunion]
    exact hneg_abs.union hpos_abs
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
    setIntegral_union (s := Iio (0 : ℝ)) (t := Ioi (0 : ℝ))
      (Set.disjoint_left.mpr fun t ht1 ht2 => lt_asymm (Set.mem_Iio.mp ht1) (Set.mem_Ioi.mp ht2))
      measurableSet_Ioi hneg_abs hpos_abs, hval_neg_abs, hval_pos_abs]
  norm_num

private lemma integrable_inv_one_add_abs_pow {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun t : ℝ => ((1 + |t|) ^ k)⁻¹) volume := by
  have h2 := integrable_and_integral_inv_one_add_abs_sq.1
  have hcont : Continuous (fun t : ℝ => ((1 + |t|) ^ k)⁻¹) :=
    ((continuous_const.add continuous_abs).pow k).inv₀ fun t => by
      change (1 + |t|) ^ k ≠ 0; positivity
  refine h2.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [abs_nonneg t]) hk)

/-- 1D reproducing kernel `k₁(z) = ∫_ℝ exp(2π i t z) η(t) dt`. -/
noncomputable def kernel1D (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * (nonConcBump1D t : ℂ)

/-- Complex derivative `k₁'(z) = ∫_ℝ (2π i t) exp(2π i t z) η(t) dt`. -/
noncomputable def kernel1DDeriv (z : ℂ) : ℂ :=
  ∫ t : ℝ, (2 * Real.pi * Complex.I * (t : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * (nonConcBump1D t : ℂ)

private lemma sqrt3_inv_lt_one : 1 / Real.sqrt 3 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact (div_lt_one (by positivity)).mpr h1

/-- General 5-fold IBP decay lemma: for any `φ ∈ C⁵(ℝ; ℂ)` vanishing on `{|t| ≥ 1/√3}`,
`‖∫_ℝ exp(2π i t z) φ(t) dt‖ ≤ C (1 + |Re z|)⁻⁵ exp((2π/√3) |Im z|)`. -/
private lemma fourier_compact_decay_pow5 {φ : ℝ → ℂ} (hφ : ContDiff ℝ 5 φ)
    (hsupp : ∀ t : ℝ, 1 / Real.sqrt 3 ≤ |t| → φ t = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ ≤
        C * ((1 + |z.re|) ^ 5)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
  let R : ℝ := 1 / Real.sqrt 3
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_lt1 : R < 1 := sqrt3_inv_lt_one
  have hderiv_zero_out : ∀ (k : ℕ) (t : ℝ), R < |t| → iteratedDeriv k φ t = 0 := by
    intro k t ht
    have hopen : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : φ =ᶠ[𝓝 t] 0 :=
      Filter.mem_of_superset (hopen.mem_nhds ht) fun s hs => hsupp s (le_of_lt hs)
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  have hderiv_pm1 : ∀ k : ℕ, iteratedDeriv k φ (-1) = 0 ∧ iteratedDeriv k φ 1 = 0 := fun k =>
    ⟨hderiv_zero_out k (-1) (by simpa using hR_lt1),
     hderiv_zero_out k 1 (by simpa using hR_lt1)⟩
  have hcont_k : ∀ k : ℕ, k ≤ 5 → Continuous (iteratedDeriv k φ) := fun k hk =>
    hφ.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hhasDeriv_k : ∀ k : ℕ, k < 5 → ∀ t : ℝ,
      HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ t) t := fun k hk t => by
    rw [iteratedDeriv_succ]
    exact (hφ.differentiable_iteratedDeriv k (by exact_mod_cast hk) t).hasDerivAt
  -- Rewrite full-line integral as interval integral on `[-1, 1]`.
  have hint_eq_Icc : ∀ z : ℂ,
      ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t =
        ∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t := fun z => by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hge : R ≤ |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hsupp t hge, mul_zero]
  -- Pointwise norm bound on `exp(2π i t z) * iteratedDeriv k φ t` for ALL `t ∈ ℝ`!
  have hexp_norm : ∀ (t : ℝ) (z : ℂ),
      ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z)‖ =
        Real.exp (-(2 * Real.pi * t * z.im)) := fun t z => by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
  have hbound_k : ∀ k : ℕ, k ≤ 5 → ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
          iteratedDeriv k φ t‖ ≤
        2 * M * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
    intro k hk
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_k k hk).continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun z => ?_⟩
    have hle : ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
        iteratedDeriv k φ t‖ ≤
        (max M0 0 * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|)) * |(1 : ℝ) - (-1)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht
      by_cases htR : |t| ≤ R
      · rw [norm_mul, hexp_norm]
        have hM : ‖iteratedDeriv k φ t‖ ≤ max M0 0 :=
          (hM0 t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _)
        have hexp_le : Real.exp (-(2 * Real.pi * t * z.im)) ≤
            Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
          apply Real.exp_le_exp.mpr
          have h1 : -(2 * Real.pi * t * z.im) ≤ |2 * Real.pi * t * z.im| :=
            neg_le_abs _
          have h2 : |2 * Real.pi * t * z.im| = 2 * Real.pi * |t| * |z.im| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          have h3 : 2 * Real.pi * |t| * |z.im| ≤ 2 * Real.pi * R * |z.im| := by
            gcongr
          have h4 : 2 * Real.pi * R * |z.im| = (2 * Real.pi / Real.sqrt 3) * |z.im| := by
            dsimp only [R]; ring
          linarith
        calc Real.exp (-(2 * Real.pi * t * z.im)) * ‖iteratedDeriv k φ t‖
            ≤ Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) * max M0 0 :=
              mul_le_mul hexp_le hM (norm_nonneg _) (Real.exp_pos _).le
          _ = max M0 0 * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := mul_comm _ _
      · push Not at htR
        rw [hderiv_zero_out k t htR, mul_zero, norm_zero]
        positivity
    refine hle.trans_eq ?_
    norm_num; ring
  -- 1-step IBP on `[-1, 1]` for `z ≠ 0`.
  have hibp : ∀ (k : ℕ), k < 5 → ∀ (z : ℂ), z ≠ 0 →
      ∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
          iteratedDeriv k φ t =
        -(2 * Real.pi * Complex.I * z)⁻¹ *
          ∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
            iteratedDeriv (k + 1) φ t := by
    intro k hk z hz
    set c : ℂ := 2 * Real.pi * Complex.I * z
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero) hz
    have hu : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ t) t := fun t _ => hhasDeriv_k k hk t
    have hv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun r : ℝ => Complex.exp (c * (r : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun r : ℝ => c * (r : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h2
    have hcont_u' : Continuous (iteratedDeriv (k + 1) φ) := hcont_k (k + 1) (by omega)
    have hcont_v' : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (hcont_u'.intervalIntegrable _ _) (hcont_v'.intervalIntegrable _ _)
    have hL : (∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
          iteratedDeriv k φ t) =
        ∫ t in (-1 : ℝ)..1, iteratedDeriv k φ t * Complex.exp (c * (t : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by
        dsimp only [c]; rw [mul_comm]; congr 2; ring
    have hR : (∫ t in (-1 : ℝ)..1, iteratedDeriv (k + 1) φ t * (Complex.exp (c * (t : ℂ)) / c)) =
        c⁻¹ * ∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
          iteratedDeriv (k + 1) φ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hexp : c * (t : ℂ) = 2 * Real.pi * Complex.I * (t : ℂ) * z := by dsimp only [c]; ring
      rw [hexp, div_eq_mul_inv]; ring
    rw [hL, hstep, (hderiv_pm1 k).1, (hderiv_pm1 k).2, zero_mul, zero_mul, sub_self, zero_sub, hR]
    ring
  obtain ⟨M0, hM0_nn, hM0⟩ := hbound_k 0 (by omega)
  obtain ⟨M5, hM5_nn, hM5⟩ := hbound_k 5 (by omega)
  let C : ℝ := 32 * (2 * M0 + 2 * M5 / (2 * Real.pi) ^ 5 + 1)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun z => ?_⟩
  rw [hint_eq_Icc z]
  have hI0 : ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ ≤
      2 * M0 * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
    simpa only [iteratedDeriv_zero] using hM0 z
  have hI5 : |z.re| ^ 5 *
      ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ ≤
      (2 * M5 / (2 * Real.pi) ^ 5) * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
    by_cases hz : z = 0
    · subst hz; simp only [Complex.zero_re, abs_zero, zero_pow (by norm_num : 5 ≠ 0), zero_mul]; positivity
    · have h5 := hibp 0 (by omega) z hz
      rw [hibp 1 (by omega) z hz, hibp 2 (by omega) z hz, hibp 3 (by omega) z hz,
        hibp 4 (by omega) z hz] at h5
      simp only [iteratedDeriv_zero] at h5
      have hnorm5 : ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ =
          ((2 * Real.pi * ‖z‖) ^ 5)⁻¹ *
            ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
              iteratedDeriv 5 φ t‖ := by
        rw [h5]
        simp only [norm_mul, norm_neg, norm_inv, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
        ring
      have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have hre5 : |z.re| ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hre_le 5
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hpi : 0 < 2 * Real.pi := by positivity
      calc |z.re| ^ 5 * ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖
          = |z.re| ^ 5 * (((2 * Real.pi * ‖z‖) ^ 5)⁻¹ *
              ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
                iteratedDeriv 5 φ t‖) := by rw [hnorm5]
        _ ≤ ‖z‖ ^ 5 * (((2 * Real.pi * ‖z‖) ^ 5)⁻¹ *
              (2 * M5 * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|))) := by
              gcongr; exact hM5 z
        _ = (2 * M5 / (2 * Real.pi) ^ 5) * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
              rw [mul_pow, mul_inv]; field_simp [hzn.ne', hpi.ne']
  have hpow_le : (1 + |z.re|) ^ 5 ≤ 32 * (1 + |z.re| ^ 5) := by
    have ha : 0 ≤ |z.re| := abs_nonneg _
    rcases le_total |z.re| 1 with hle | hge
    · have h1 : (1 + |z.re|) ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h2 : (0 : ℝ) ≤ |z.re| ^ 5 := by positivity
      linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
    · have h1 : (1 + |z.re|) ^ 5 ≤ (2 * |z.re|) ^ 5 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 5
      rw [mul_pow] at h1
      linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
  have hcomb : (1 + |z.re|) ^ 5 *
      ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ ≤
      C * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
    calc (1 + |z.re|) ^ 5 *
          ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖
        ≤ (32 * (1 + |z.re| ^ 5)) *
            ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ :=
          mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = 32 * (‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖ +
            |z.re| ^ 5 *
              ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖) := by
          ring
      _ ≤ 32 * (2 * M0 * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) +
            (2 * M5 / (2 * Real.pi) ^ 5) * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|)) := by
          gcongr
      _ ≤ C * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
          dsimp only [C]; nlinarith [Real.exp_pos ((2 * Real.pi / Real.sqrt 3) * |z.im|)]
  have hden_pos : 0 < (1 + |z.re|) ^ 5 := by positivity
  calc ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖
      = ((1 + |z.re|) ^ 5)⁻¹ *
          ((1 + |z.re|) ^ 5 *
            ‖∫ t in (-1 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * φ t‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
    _ ≤ ((1 + |z.re|) ^ 5)⁻¹ * (C * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = C * ((1 + |z.re|) ^ 5)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by ring

/-- 5th-order horizontal decay and exponential vertical growth of `kernel1D`. -/
lemma kernel1D_decay :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ z : ℂ,
      ‖kernel1D z‖ ≤ C₁ * ((1 + |z.re|) ^ 5)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
  have hφ : ContDiff ℝ 5 (fun t : ℝ => (nonConcBump1D t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (nonConcBump1D.contDiff (n := (5 : ℕ)))
  have hsupp : ∀ t : ℝ, 1 / Real.sqrt 3 ≤ |t| → (nonConcBump1D t : ℂ) = 0 := fun t ht => by
    have h0 : nonConcBump1D t = 0 :=
      nonConcBump1D.zero_of_le_dist (by simpa [nonConcBump1D, Real.dist_eq] using ht)
    simp [h0]
  exact fourier_compact_decay_pow5 hφ hsupp

/-- 5th-order horizontal decay and exponential vertical growth of `kernel1DDeriv`. -/
lemma kernel1DDeriv_decay :
    ∃ C₁' : ℝ, 0 < C₁' ∧ ∀ z : ℂ,
      ‖kernel1DDeriv z‖ ≤
        C₁' * ((1 + |z.re|) ^ 5)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |z.im|) := by
  have hφ : ContDiff ℝ 5 (fun t : ℝ => (2 * Real.pi * Complex.I * (t : ℂ)) * (nonConcBump1D t : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      (Complex.ofRealCLM.contDiff.comp (nonConcBump1D.contDiff (n := (5 : ℕ))))
  have hsupp : ∀ t : ℝ, 1 / Real.sqrt 3 ≤ |t| →
      (2 * Real.pi * Complex.I * (t : ℂ)) * (nonConcBump1D t : ℂ) = 0 := fun t ht => by
    have h0 : nonConcBump1D t = 0 :=
      nonConcBump1D.zero_of_le_dist (by simpa [nonConcBump1D, Real.dist_eq] using ht)
    simp [h0]
  obtain ⟨C, hC, hbd⟩ := fourier_compact_decay_pow5 hφ hsupp
  refine ⟨C, hC, fun z => ?_⟩
  have heq : kernel1DDeriv z =
      ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) *
        ((2 * Real.pi * Complex.I * (t : ℂ)) * (nonConcBump1D t : ℂ)) := by
    unfold kernel1DDeriv
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [heq]
  exact hbd z

/-- `kernel1D` is entire with complex derivative `kernel1DDeriv`. -/
lemma hasDerivAt_kernel1D (z₀ : ℂ) : HasDerivAt kernel1D (kernel1DDeriv z₀) z₀ := by
  let F : ℂ → ℝ → ℂ := fun z t =>
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * (nonConcBump1D t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (2 * Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z) * (nonConcBump1D t : ℂ)
  let bound : ℝ → ℝ := fun t =>
    2 * Real.pi * Real.exp (2 * Real.pi * (‖z₀‖ + 1)) * nonConcBump1D t
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z =>
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp nonConcBump1D.continuous)
  have hF'_cont : Continuous (F' z₀) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
      (Complex.continuous_ofReal.comp nonConcBump1D.continuous)
  have hF_supp : HasCompactSupport (F z₀) :=
    (nonConcBump1D.hasCompactSupport.comp_left (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero).mul_left
  have hbound_int : Integrable bound volume :=
    (nonConcBump1D.continuous.integrable_of_hasCompactSupport
      nonConcBump1D.hasCompactSupport).const_mul _
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
    ((hF_cont z₀).integrable_of_hasCompactSupport hF_supp)
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun t z hz => ?_)
    hbound_int
    (Eventually.of_forall fun t z _ => ?_)
  · exact hres.2
  · by_cases ht : |t| < 1 / Real.sqrt 3
    · have ht1 : |t| ≤ 1 := ht.le.trans sqrt3_inv_lt_one.le
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
        have htri := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at htri
        linarith
      have hre_le : (2 * Real.pi * Complex.I * (t : ℂ) * z).re ≤ 2 * Real.pi * (‖z₀‖ + 1) := by
        calc (2 * Real.pi * Complex.I * (t : ℂ) * z).re
            ≤ ‖2 * Real.pi * Complex.I * (t : ℂ) * z‖ := Complex.re_le_norm _
          _ = 2 * Real.pi * |t| * ‖z‖ := by
              simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos Real.pi_pos]
          _ ≤ 2 * Real.pi * 1 * (‖z₀‖ + 1) := by
              have : 0 ≤ 2 * Real.pi := by positivity
              gcongr
          _ = 2 * Real.pi * (‖z₀‖ + 1) := by ring
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
        Real.norm_of_nonneg nonConcBump1D.nonneg, mul_one]
      have hexp_le := Real.exp_le_exp.mpr hre_le
      have hmul1 : 2 * Real.pi * |t| * Real.exp (2 * Real.pi * Complex.I * (t : ℂ) * z).re ≤
          2 * Real.pi * 1 * Real.exp (2 * Real.pi * (‖z₀‖ + 1)) := by
        gcongr
      nlinarith [nonConcBump1D.nonneg (x := t)]
    · push Not at ht
      have h0 : nonConcBump1D t = 0 :=
        nonConcBump1D.zero_of_le_dist (by simpa [nonConcBump1D, Real.dist_eq] using ht)
      simp [F', bound, h0]
  · have h1 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * (t : ℂ) * w)
        (2 * Real.pi * Complex.I * (t : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (t : ℂ))
    have h2 := h1.cexp.mul_const (nonConcBump1D t : ℂ)
    convert h2 using 1
    ring

lemma continuous_kernel1D : Continuous kernel1D :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_kernel1D z).continuousAt

/-- 1D real reproducing identity for `|κ| ≤ π` via Mathlib's 1D Fourier inversion. -/
lemma kernel1D_reproducing_real {κ : ℝ} (hκ : |κ| ≤ Real.pi) (x : ℝ) :
    ∫ y : ℝ, kernel1D ((x : ℂ) - (y : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)) =
      Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ)) := by
  let f : ℝ → ℂ := fun t => (nonConcBump1D t : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp nonConcBump1D.continuous
  have hf_supp : HasCompactSupport f :=
    nonConcBump1D.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hker_eq_inv : ∀ u : ℝ, kernel1D (u : ℂ) = 𝓕⁻ f u := fun u => by
    rw [Real.fourierInv_eq']
    unfold kernel1D
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 2; ring
  have hFf_eq : ∀ u : ℝ, 𝓕 f u = kernel1D ((-u : ℝ) : ℂ) := fun u => by
    rw [hker_eq_inv, Real.fourierInv_eq_fourier_neg, neg_neg]
  obtain ⟨C₁, hC₁, hdec⟩ := kernel1D_decay
  have hFf_int : Integrable (𝓕 f) volume := by
    have hcont : Continuous (𝓕 f) := by
      have : 𝓕 f = fun u => kernel1D ((-u : ℝ) : ℂ) := funext hFf_eq
      rw [this]
      exact continuous_kernel1D.comp (Complex.continuous_ofReal.comp continuous_neg)
    refine ((integrable_inv_one_add_abs_pow (k := 5) (by omega)).const_mul C₁).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [hFf_eq u]
    have hbd := hdec ((-u : ℝ) : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_neg, abs_zero, mul_zero,
      Real.exp_zero, mul_one] at hbd
    exact hbd
  have hinv := congrFun (hf_cont.fourier_fourierInv_eq hf_int hFf_int) (κ / (2 * Real.pi))
  have hf_one : f (κ / (2 * Real.pi)) = 1 := by
    dsimp only [f]
    have hmem : κ / (2 * Real.pi) ∈ Metric.closedBall (0 : ℝ) nonConcBump1D.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      dsimp only [nonConcBump1D]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    simp [nonConcBump1D.one_of_mem_closedBall hmem]
  have hker_int1 : ∫ u : ℝ, Complex.exp (-Complex.I * (κ : ℂ) * (u : ℂ)) * kernel1D (u : ℂ) = 1 := by
    rw [← hf_one, ← hinv, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← hker_eq_inv u, smul_eq_mul]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp [hpi]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun u : ℝ => kernel1D (u : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * ((x : ℂ) - (u : ℂ))))
    (volume : Measure ℝ) x
  have hrew1 : (fun y : ℝ => kernel1D ((x : ℂ) - (y : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) =
      fun y => kernel1D (((x - y : ℝ) : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * ((x : ℂ) - ((x - y : ℝ) : ℂ))) := by
    ext y; push_cast; congr 2; ring
  have hrew2 : (fun u : ℝ => kernel1D (u : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * ((x : ℂ) - (u : ℂ)))) =
      fun u : ℝ => Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ)) *
        (Complex.exp (-Complex.I * (κ : ℂ) * (u : ℂ)) * kernel1D (u : ℂ)) := by
    ext u
    rw [mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    have hneg : -(Complex.I * (κ : ℂ) * (u : ℂ)) = -Complex.I * (κ : ℂ) * (u : ℂ) := by ring
    rw [hneg]; ring
  rw [hrew1, hsub, hrew2, integral_const_mul, hker_int1, mul_one]

/-- **1D Complex Reproducing Formula**: for every `|κ| ≤ π` and EVERY `w ∈ ℂ`,
`∫_ℝ kernel1D (w - y) exp(i κ y) dy = exp(i κ w)`. -/
lemma kernel1D_reproducing_complex {κ : ℝ} (hκ : |κ| ≤ Real.pi) (w : ℂ) :
    ∫ y : ℝ, kernel1D (w - (y : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)) =
      Complex.exp (Complex.I * (κ : ℂ) * w) := by
  obtain ⟨C₁, hC₁, hdec⟩ := kernel1D_decay
  obtain ⟨C₁', hC₁', hdec'⟩ := kernel1DDeriv_decay
  let x : ℝ := w.re
  let H : ℝ → ℂ := fun v =>
    ∫ y : ℝ, kernel1D ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)) *
      Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))
  have hint_shift : Integrable (fun y : ℝ => ((1 + |x - y|) ^ 5)⁻¹) volume := by
    have h5 := integrable_inv_one_add_abs_pow (k := 5) (by omega)
    exact h5.comp_sub_left x
  -- Step 1: `HasDerivAt H (-(κ : ℂ) * H v) v` for every `v : ℝ`.
  have hH_deriv : ∀ v : ℝ, HasDerivAt H (-(κ : ℂ) * H v) v := by
    intro v₀
    let z₀ : ℂ := (x : ℂ) + (v₀ : ℂ) * Complex.I
    let G : ℝ → ℝ → ℂ := fun v y =>
      kernel1D ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))
    let G' : ℝ → ℝ → ℂ := fun v y =>
      Complex.I * kernel1DDeriv ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))
    have hG_cont : ∀ v : ℝ, Continuous (G v) := fun v =>
      (continuous_kernel1D.comp (continuous_const.sub Complex.continuous_ofReal)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hG_int : ∀ v : ℝ, Integrable (G v) volume := fun v => by
      refine (hint_shift.const_mul (C₁ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |v|))).mono'
        (hG_cont v).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      dsimp only [G]
      rw [norm_mul, show Complex.I * (κ : ℂ) * (y : ℂ) = Complex.I * ((κ * y : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      have hbd := hdec ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ))
      have hre : ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)).re = x - y := by simp
      have him : ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)).im = v := by simp
      rw [hre, him] at hbd
      linarith
    have hG'_cont : Continuous (G' v₀) := by
      have hcd : Continuous kernel1DDeriv := by
        have hdiff : Differentiable ℂ kernel1D := fun z => (hasDerivAt_kernel1D z).differentiableAt
        have hcd2 : ContDiff ℂ 1 kernel1D := hdiff.contDiff
        have heq : kernel1DDeriv = deriv kernel1D := funext fun z => (hasDerivAt_kernel1D z).deriv.symm
        rw [heq]
        exact hcd2.continuous_deriv (by norm_num)
      exact (continuous_const.mul (hcd.comp (continuous_const.sub Complex.continuous_ofReal))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    let C_bnd : ℝ := C₁' * Real.exp ((2 * Real.pi / Real.sqrt 3) * (|v₀| + 1))
    let bnd : ℝ → ℝ := fun y => C_bnd * ((1 + |x - y|) ^ 5)⁻¹
    have hderiv_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := bnd) (s := Metric.ball v₀ 1) (Metric.ball_mem_nhds v₀ one_pos)
      (Eventually.of_forall fun v => (hG_cont v).aestronglyMeasurable)
      (hG_int v₀)
      hG'_cont.aestronglyMeasurable
      (Eventually.of_forall fun y v hv => ?_)
      (hint_shift.const_mul C_bnd)
      (Eventually.of_forall fun y v _ => ?_)
    · -- IBP in `y` on `ℝ`: `∫ y, (-kernel1DDeriv(z₀ - y) + i κ kernel1D(z₀ - y)) e^{iκy} = 0`!
      have hG'_int : Integrable (G' v₀) volume := hderiv_param.1
      have hkd_int : Integrable (fun y : ℝ => kernel1DDeriv (z₀ - (y : ℂ)) *
          Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) volume := by
        have hrew : (fun y : ℝ => kernel1DDeriv (z₀ - (y : ℂ)) *
            Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) = fun y => (-Complex.I) * G' v₀ y := by
          ext y; dsimp only [G', z₀]; ring_nf; simp [Complex.I_sq]
        rw [hrew]; exact hG'_int.const_mul (-Complex.I)
      have hibp_int : Integrable (fun y : ℝ =>
          (-kernel1DDeriv (z₀ - (y : ℂ)) + Complex.I * (κ : ℂ) * kernel1D (z₀ - (y : ℂ))) *
            Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) volume := by
        have hrew : (fun y : ℝ =>
            (-kernel1DDeriv (z₀ - (y : ℂ)) + Complex.I * (κ : ℂ) * kernel1D (z₀ - (y : ℂ))) *
              Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) =
            fun y : ℝ => -(kernel1DDeriv (z₀ - (y : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) +
              (Complex.I * (κ : ℂ)) * G v₀ y := by
          ext y; dsimp only [G, z₀]; ring
        rw [hrew]; exact hkd_int.neg.add ((hG_int v₀).const_mul _)
      have hdy : ∀ y : ℝ, HasDerivAt (G v₀)
          ((-kernel1DDeriv (z₀ - (y : ℂ)) + Complex.I * (κ : ℂ) * kernel1D (z₀ - (y : ℂ))) *
            Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) y := fun y => by
        have ha : HasDerivAt (fun r : ℝ => z₀ - (r : ℂ)) (-1 : ℂ) y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_sub z₀
        have hb : HasDerivAt (fun r : ℝ => kernel1D (z₀ - (r : ℂ)))
            (kernel1DDeriv (z₀ - (y : ℂ)) * (-1)) y := by
          have hcomp := ((hasDerivAt_kernel1D (z₀ - (y : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y ha
          have hcomp' : HasDerivAt (fun r : ℝ => kernel1D (z₀ - (r : ℂ)))
              ((-1 : ℂ) * kernel1DDeriv (z₀ - (y : ℂ))) y := hcomp
          exact hcomp'.congr_deriv (by ring)
        have hc1 : HasDerivAt (fun r : ℝ => Complex.I * (κ : ℂ) * (r : ℂ))
            (Complex.I * (κ : ℂ)) y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (κ : ℂ))
        have hc : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ)))
            (Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)) * (Complex.I * (κ : ℂ))) y := hc1.cexp
        exact (hb.mul hc).congr_deriv (by ring)
      have htend_zero : ∀ {l : Filter ℝ}, Tendsto (fun y : ℝ => |x - y|) l atTop →
          Tendsto (G v₀) l (𝓝 0) := fun {l} hl => by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun y : ℝ =>
            (C₁ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |v₀|)) * ((1 + |x - y|) ^ 5)⁻¹)
            l (𝓝 0) := by
          have h1 : Tendsto (fun y : ℝ => (1 + |x - y|) ^ 5) l atTop :=
            (tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp (tendsto_atTop_add_const_left l 1 hl)
          simpa using (tendsto_inv_atTop_zero.comp h1).const_mul _
        refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hdom
        dsimp only [G]
        rw [norm_mul, show Complex.I * (κ : ℂ) * (y : ℂ) = Complex.I * ((κ * y : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        have hbd := hdec ((x : ℂ) + (v₀ : ℂ) * Complex.I - (y : ℂ))
        have hre : ((x : ℂ) + (v₀ : ℂ) * Complex.I - (y : ℂ)).re = x - y := by simp
        have him : ((x : ℂ) + (v₀ : ℂ) * Complex.I - (y : ℂ)).im = v₀ := by simp
        rw [hre, him] at hbd; linarith
      have htop : Tendsto (G v₀) atTop (𝓝 0) := htend_zero <| by
        refine tendsto_atTop_mono (f := fun y : ℝ => y - x)
          (fun y => by rw [abs_sub_comm]; exact le_abs_self (y - x)) ?_
        exact (tendsto_atTop_add_const_right atTop (-x) tendsto_id).congr fun y => (sub_eq_add_neg y x).symm
      have hbot : Tendsto (G v₀) atBot (𝓝 0) := htend_zero <| by
        refine tendsto_atTop_mono (fun y => le_abs_self (x - y)) ?_
        exact tendsto_atTop_add_const_left atBot x tendsto_neg_atBot_atTop
      have hibp0 := integral_of_hasDerivAt_of_tendsto hdy hibp_int hbot htop
      rw [sub_self] at hibp0
      have hsplit : (∫ y : ℝ, (-kernel1DDeriv (z₀ - (y : ℂ)) + Complex.I * (κ : ℂ) * kernel1D (z₀ - (y : ℂ))) *
            Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) =
          -(∫ y : ℝ, kernel1DDeriv (z₀ - (y : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) +
            (Complex.I * (κ : ℂ)) * H v₀ := by
        have hrew : (fun y : ℝ =>
            (-kernel1DDeriv (z₀ - (y : ℂ)) + Complex.I * (κ : ℂ) * kernel1D (z₀ - (y : ℂ))) *
              Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) =
            fun y : ℝ => -(kernel1DDeriv (z₀ - (y : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) +
              (Complex.I * (κ : ℂ)) * G v₀ y := by
          ext y; dsimp only [G, z₀]; ring
        have hkd_neg : Integrable (fun y : ℝ => -(kernel1DDeriv (z₀ - (y : ℂ)) *
            Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)))) volume := hkd_int.neg
        rw [hrew, integral_add hkd_neg ((hG_int v₀).const_mul _), integral_neg,
          integral_const_mul]
      rw [hsplit] at hibp0
      have hval_G' : ∫ y : ℝ, G' v₀ y = -(κ : ℂ) * H v₀ := by
        have hrew : (fun y : ℝ => G' v₀ y) =
            fun y : ℝ => Complex.I * (kernel1DDeriv (z₀ - (y : ℂ)) *
              Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ))) := by
          ext y; dsimp only [G', z₀]; ring
        rw [hrew, integral_const_mul]
        have hkd_eq : ∫ y : ℝ, kernel1DDeriv (z₀ - (y : ℂ)) *
            Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)) = Complex.I * (κ : ℂ) * H v₀ := by
          linear_combination -hibp0
        rw [hkd_eq]
        calc Complex.I * (Complex.I * (κ : ℂ) * H v₀)
            = (Complex.I * Complex.I) * ((κ : ℂ) * H v₀) := by ring
          _ = -(κ : ℂ) * H v₀ := by rw [Complex.I_mul_I]; ring
      simpa only [hval_G'] using hderiv_param.2
    · -- Domination of `‖G' v y‖` on `ball v₀ 1`
      dsimp only [G', bnd]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul,
        show Complex.I * (κ : ℂ) * (y : ℂ) = Complex.I * ((κ * y : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      have hbd := hdec' ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ))
      have hre : ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)).re = x - y := by simp
      have him : ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ)).im = v := by simp
      rw [hre, him] at hbd
      have hv_abs : |v| ≤ |v₀| + 1 := by
        have hdist : |v - v₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
        have := abs_add_le (v - v₀) v₀
        rw [sub_add_cancel] at this; linarith
      have hexp := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hv_abs (by positivity : (0 : ℝ) ≤ 2 * Real.pi / Real.sqrt 3))
      calc ‖kernel1DDeriv ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ))‖
          ≤ C₁' * ((1 + |x - y|) ^ 5)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |v|) := hbd
        _ ≤ C₁' * ((1 + |x - y|) ^ 5)⁻¹ * Real.exp ((2 * Real.pi / Real.sqrt 3) * (|v₀| + 1)) := by
            gcongr
        _ = (C₁' * Real.exp ((2 * Real.pi / Real.sqrt 3) * (|v₀| + 1))) * ((1 + |x - y|) ^ 5)⁻¹ := by
            ring
    · -- Derivative of `v ↦ G v y`
      have ha : HasDerivAt (fun r : ℝ => (x : ℂ) + (r : ℂ) * Complex.I - (y : ℂ)) Complex.I v := by
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I v := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I
        simpa using (h1.const_add (x : ℂ)).sub_const (y : ℂ)
      have hcomp := ((hasDerivAt_kernel1D ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v ha
      have hb1 : HasDerivAt (fun r : ℝ => kernel1D ((x : ℂ) + (r : ℂ) * Complex.I - (y : ℂ)))
          (Complex.I * kernel1DDeriv ((x : ℂ) + (v : ℂ) * Complex.I - (y : ℂ))) v := hcomp
      exact hb1.mul_const (Complex.exp (Complex.I * (κ : ℂ) * (y : ℂ)))
  -- Step 2: `d/dv [exp(κ v) H(v)] = 0` ⇒ `H(w.im) = exp(-κ w.im) H(0) = exp(i κ w)`.
  let Q : ℝ → ℂ := fun v => Complex.exp ((κ : ℂ) * (v : ℂ)) * H v
  have hQ_deriv : ∀ v : ℝ, HasDerivAt Q 0 v := fun v => by
    have h0 : HasDerivAt (fun r : ℝ => (κ : ℂ) * (r : ℂ)) (κ : ℂ) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (κ : ℂ)
    have h1 : HasDerivAt (fun r : ℝ => Complex.exp ((κ : ℂ) * (r : ℂ)))
        (Complex.exp ((κ : ℂ) * (v : ℂ)) * (κ : ℂ)) v := h0.cexp
    convert h1.mul (hH_deriv v) using 1; ring
  have hQ_eq : Q w.im = Q 0 :=
    is_const_of_deriv_eq_zero (fun v => (hQ_deriv v).differentiableAt)
      (fun v => (hQ_deriv v).deriv) w.im 0
  have hH0 : H 0 = Complex.exp (Complex.I * (κ : ℂ) * (x : ℂ)) := by
    simpa only [H, Complex.ofReal_zero, zero_mul, add_zero] using kernel1D_reproducing_real hκ x
  have hH_im : H w.im = Complex.exp (Complex.I * (κ : ℂ) * w) := by
    dsimp only [Q] at hQ_eq
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hH0] at hQ_eq
    have hmul := congrArg (fun z => Complex.exp (-((κ : ℂ) * (w.im : ℂ))) * z) hQ_eq
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
      ← Complex.exp_add] at hmul
    refine hmul.trans ?_
    congr 1
    have hw : w = (x : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    conv_rhs => rw [hw]
    ring_nf; simp [Complex.I_sq]
  have hw_eq : (x : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
  simpa only [H, hw_eq] using hH_im

end OneDKernel

/-! ### Section 2: `BandLimitedTorusField`, Entire Extension, Periodic Image Sum & Polydisc Bound -/

section BandLimitedAndPolydisc

/-- A real band-limited trigonometric polynomial vector field `B : ℝ³ → ℝ³` on the `L`-torus
`𝕋_L = (ℝ / L ℤ)³` whose Fourier frequencies all satisfy `‖κ‖ < π`. -/
structure BandLimitedTorusField (L : ℝ) (B : Vec3 → Vec3) where
  freqs : Finset (Fin 3 → ℤ)
  coeff : (Fin 3 → ℤ) → Vec3C
  freq_lt_pi : ∀ m ∈ freqs, ‖(2 * Real.pi / L) • intVec m‖ < Real.pi
  repr : ∀ x : Vec3, vecToComplex 3 (B x) =
    ∑ m ∈ freqs, Complex.exp (Complex.I * (⟪(2 * Real.pi / L) • intVec m, x⟫_ℝ : ℂ)) • coeff m

namespace BandLimitedTorusField

/-- Wavevector `κ_m = (2π / L) m` for `m ∈ ℤ³`. -/
def waveVec (L : ℝ) (m : Fin 3 → ℤ) : Vec3 :=
  (2 * Real.pi / L) • intVec m

/-- Entire analytic extension of `ϖ = curl B` to `ℂ³`. -/
def curlExt {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B) (w : Vec3C) : Vec3C :=
  ∑ m ∈ hB.freqs,
    Complex.exp (Complex.I * ∑ j : Fin 3, (waveVec L m j : ℂ) * w j) •
      (Complex.I • crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m))

lemma contDiff_vec {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B) :
    ContDiff ℝ ∞ (fun x => vecToComplex 3 (B x)) := by
  have heq : (fun x => vecToComplex 3 (B x)) = fun x =>
      ∑ m ∈ hB.freqs, Complex.exp (Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ)) • hB.coeff m :=
    funext hB.repr
  rw [heq]
  refine ContDiff.sum fun m _ => ?_
  have hlin : ContDiff ℝ ∞ (fun x : Vec3 => Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id))
  exact (Complex.contDiff_exp.comp hlin).smul contDiff_const

lemma contDiff_real {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B) :
    ContDiff ℝ ∞ B := by
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => B x i) := fun i => by
    have heq : (fun x => B x i) = fun x => (vecToComplex 3 (B x) i).re := by
      ext x; simp [vecToComplex_apply]
    rw [heq]
    exact Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hB.contDiff_vec)
  have hpi : ContDiff ℝ ∞ (fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => B x i) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hcomp)
  exact hpi

lemma periodic {L : ℝ} (hL : 0 < L) {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (n : Fin 3 → ℤ) (x : Vec3) :
    B (x + L • intVec n) = B x := by
  apply (vecToComplex 3).injective
  rw [hB.repr, hB.repr]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hshift : Complex.I * (⟪waveVec L m, x + L • intVec n⟫_ℝ : ℂ) =
      Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ) +
        ((∑ j : Fin 3, m j * n j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [inner_add_right, inner_smul_right, Complex.ofReal_add, Complex.ofReal_mul]
    have hdot : L * ⟪waveVec L m, intVec n⟫_ℝ = 2 * Real.pi * ((∑ j : Fin 3, m j * n j : ℤ) : ℝ) := by
      rw [waveVec, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [conj_trivial, dotProduct, star_trivial, intVec_apply, Int.cast_sum, Int.cast_mul]
      field_simp [hL.ne']
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← Complex.ofReal_mul, hdot, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast]
    ring
  change Complex.exp (Complex.I * (⟪waveVec L m, x + L • intVec n⟫_ℝ : ℂ)) =
    Complex.exp (Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ))
  rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma periodic_fderiv {L : ℝ} (hL : 0 < L) {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (n : Fin 3 → ℤ) (x : Vec3) (α i : Fin 3) :
    fderiv ℝ (fun y => B y i) (x + L • intVec n) (stdBasis α) =
      fderiv ℝ (fun y => B y i) x (stdBasis α) := by
  have hcd : ContDiff ℝ 1 (fun y => B y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hB.contDiff_real.of_le (by simp))
  have hshift : (fun y => B (y + L • intVec n) i) = fun y => B y i :=
    funext fun y => congrArg (fun v : Vec3 => v i) (hB.periodic hL n y)
  have hd1 : HasFDerivAt (fun y : Vec3 => y + L • intVec n) (ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).add_const (L • intVec n)
  have hd2 := ((hcd.differentiable (by norm_num) (x + L • intVec n)).hasFDerivAt).comp x hd1
  have hcomp : (fun y => B y i) ∘ (fun y => y + L • intVec n) = fun y => B y i := hshift
  rw [hcomp] at hd2
  simpa using congrArg (fun L : Vec3 →L[ℝ] ℝ => L (stdBasis α)) hd2.fderiv.symm

lemma gradCComplex_apply_eq {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (x : Vec3) (i j : Fin 3) :
    gradCComplex (fun y => vecToComplex 3 (B y) i) x j =
      ∑ m ∈ hB.freqs,
        (Complex.I * (waveVec L m j : ℂ)) *
          Complex.exp (Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ)) * hB.coeff m i := by
  have heq : (fun y => vecToComplex 3 (B y) i) = fun y =>
      ∑ m ∈ hB.freqs, Complex.exp (Complex.I * (⟪waveVec L m, y⟫_ℝ : ℂ)) * hB.coeff m i := by
    ext y; rw [hB.repr y]; simp [WithLp.ofLp_sum, Finset.sum_apply, waveVec]
  have hd : HasDerivAt (fun t : ℝ => vecToComplex 3 (B (x + t • stdBasis j)) i)
      (∑ m ∈ hB.freqs, (Complex.I * (waveVec L m j : ℂ)) *
        Complex.exp (Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ)) * hB.coeff m i) 0 := by
    have heq' : (fun t : ℝ => vecToComplex 3 (B (x + t • stdBasis j)) i) = fun t =>
        ∑ m ∈ hB.freqs, Complex.exp (Complex.I * (⟪waveVec L m, x + t • stdBasis j⟫_ℝ : ℂ)) * hB.coeff m i :=
      funext fun t => congrFun heq (x + t • stdBasis j)
    rw [heq']
    refine HasDerivAt.fun_sum fun m _ => ?_
    have hlin : ∀ t : ℝ, ⟪waveVec L m, x + t • stdBasis j⟫_ℝ =
        ⟪waveVec L m, x⟫_ℝ + t * waveVec L m j := fun t => by
      rw [inner_add_right, inner_smul_right, real_inner_comm]
      simp [stdBasis, PiLp.inner_apply]
    simp_rw [hlin]
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((⟪waveVec L m, x⟫_ℝ + t * waveVec L m j : ℝ) : ℂ))
        (Complex.I * (waveVec L m j : ℂ)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => ⟪waveVec L m, x⟫_ℝ + t * waveVec L m j) (waveVec L m j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (waveVec L m j)).const_add ⟪waveVec L m, x⟫_ℝ
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha).const_mul Complex.I
    have h2 := h1.cexp.mul_const (hB.coeff m i)
    refine h2.congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  have hcd : ContDiff ℝ 1 (fun y => vecToComplex 3 (B y) i) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp (hB.contDiff_vec.of_le (by simp))
  have hd_line : HasDerivAt (fun t : ℝ => vecToComplex 3 (B (x + t • stdBasis j)) i)
      (gradCComplex (fun y => vecToComplex 3 (B y) i) x j) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • stdBasis j) (stdBasis j) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis j)).const_add x
    have hfd : HasFDerivAt (fun y => vecToComplex 3 (B y) i)
        (fderiv ℝ (fun y => vecToComplex 3 (B y) i) x) (x + (0 : ℝ) • stdBasis j) := by
      simpa using (hcd.differentiable (by norm_num) x).hasFDerivAt
    rw [gradCComplex_apply]
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  exact hd_line.unique hd

private lemma fin3_cases' (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | _, h⟩
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

/-- On real vectors `vecToComplex 3 x`, `curlExt` agrees identically with `curlSmooth (vecToComplex 3 ∘ B)`. -/
lemma curlExt_real {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B) (x : Vec3) :
    hB.curlExt (vecToComplex 3 x) = curlSmooth (fun y => vecToComplex 3 (B y)) x := by
  have hexp_eq : ∀ m : Fin 3 → ℤ,
      Complex.exp (Complex.I * ∑ j : Fin 3, (waveVec L m j : ℂ) * vecToComplex 3 x j) =
        Complex.exp (Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ)) := fun m => by
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, vecToComplex_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  ext k
  have hk_L : hB.curlExt (vecToComplex 3 x) k =
      ∑ m ∈ hB.freqs, Complex.exp (Complex.I * (⟪waveVec L m, x⟫_ℝ : ℂ)) *
        (Complex.I * crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m) k) := by
    simp only [curlExt, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hexp_eq]
  rw [hk_L]
  rcases fin3_cases' k with rfl | rfl | rfl
  · simp only [curlSmooth, curlC_apply_0, hB.gradCComplex_apply_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [crossC_apply_0, vecToComplex_apply]; ring
  · simp only [curlSmooth, curlC_apply_1, hB.gradCComplex_apply_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [crossC_apply_1, vecToComplex_apply]; ring
  · simp only [curlSmooth, curlC_apply_2, hB.gradCComplex_apply_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [crossC_apply_2, vecToComplex_apply]; ring

/-- `curlSmooth (vecToComplex 3 ∘ B)` is strictly real-valued. -/
lemma curlSmooth_im_eq_zero {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (x : Vec3) (i : Fin 3) :
    (curlSmooth (fun y => vecToComplex 3 (B y)) x i).im = 0 := by
  have hg_im : ∀ a j : Fin 3, (gradCComplex (fun y => vecToComplex 3 (B y) a) x j).im = 0 := fun a j => by
    have hcd : ContDiff ℝ 1 (fun y => B y a) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hB.contDiff_real.of_le (by simp))
    have hd : HasFDerivAt (fun y => (B y a : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y => B y a) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hcd.differentiable (by norm_num) x).hasFDerivAt
    have hfun : (fun y => vecToComplex 3 (B y) a) = fun y => (B y a : ℂ) := by
      ext y; simp [vecToComplex_apply]
    rw [gradCComplex_apply, hfun, hd.fderiv]
    simp
  rcases fin3_cases' i with rfl | rfl | rfl <;>
    simp only [curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, Complex.sub_im, hg_im, sub_self]

lemma curlSmooth_norm_sq_le_two_grad {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (x : Vec3) :
    ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2 ≤
      2 * ∑ α : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y => B y i) x (stdBasis α)) ^ 2 := by
  have hg_eq : ∀ a j : Fin 3,
      gradCComplex (fun y => vecToComplex 3 (B y) a) x j =
        (fderiv ℝ (fun y => B y a) x (stdBasis j) : ℂ) := fun a j => by
    have hcd : ContDiff ℝ 1 (fun y => B y a) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hB.contDiff_real.of_le (by simp))
    have hd : HasFDerivAt (fun y => (B y a : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y => B y a) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hcd.differentiable (by norm_num) x).hasFDerivAt
    have hfun : (fun y => vecToComplex 3 (B y) a) = fun y => (B y a : ℂ) := by
      ext y; simp [vecToComplex_apply]
    rw [gradCComplex_apply, hfun, hd.fderiv]; rfl
  let d : Fin 3 → Fin 3 → ℝ := fun α i => fderiv ℝ (fun y => B y i) x (stdBasis α)
  rw [norm_sq_vecC, Fin.sum_univ_three]
  simp only [curlSmooth, curlC_apply_0, curlC_apply_1, curlC_apply_2, hg_eq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (d 1 2 - d 2 1) ^ 2 + (d 2 0 - d 0 2) ^ 2 + (d 0 1 - d 1 0) ^ 2 ≤
    2 * ∑ α : Fin 3, ∑ i : Fin 3, (d α i) ^ 2
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (d 1 2 + d 2 1), sq_nonneg (d 2 0 + d 0 2), sq_nonneg (d 0 1 + d 1 0),
    sq_nonneg (d 0 0), sq_nonneg (d 1 1), sq_nonneg (d 2 2)]

lemma curlExt_continuous {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B) (i : Fin 3) :
    Continuous (fun w : Vec3C => hB.curlExt w i) := by
  have heq : (fun w : Vec3C => hB.curlExt w i) = fun w =>
      ∑ m ∈ hB.freqs,
        Complex.exp (Complex.I * ∑ j : Fin 3, (waveVec L m j : ℂ) * w j) *
          (Complex.I * crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m) i) := by
    ext w; simp [curlExt, WithLp.ofLp_sum]
  rw [heq]
  refine continuous_finsetSum _ fun m _ => ?_
  refine (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) j).continuous))).mul continuous_const

lemma curlExt_differentiable_0 {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (i : Fin 3) (z1 z2 : ℂ) :
    Differentiable ℂ (fun z0 : ℂ => hB.curlExt (mkVec3C z0 z1 z2) i) := by
  have heq : (fun z0 : ℂ => hB.curlExt (mkVec3C z0 z1 z2) i) = fun z0 =>
      ∑ m ∈ hB.freqs,
        Complex.exp (Complex.I * ((waveVec L m 0 : ℂ) * z0 + (waveVec L m 1 : ℂ) * z1 +
            (waveVec L m 2 : ℂ) * z2)) *
          (Complex.I * crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m) i) := by
    ext z0
    simp only [curlExt, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, mkVec3C, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [heq]
  exact Differentiable.fun_sum fun m _ =>
    (((((differentiable_id.const_mul _).add_const _).add_const _).const_mul _).cexp).mul_const _

lemma curlExt_differentiable_1 {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (i : Fin 3) (z0 z2 : ℂ) :
    Differentiable ℂ (fun z1 : ℂ => hB.curlExt (mkVec3C z0 z1 z2) i) := by
  have heq : (fun z1 : ℂ => hB.curlExt (mkVec3C z0 z1 z2) i) = fun z1 =>
      ∑ m ∈ hB.freqs,
        Complex.exp (Complex.I * ((waveVec L m 0 : ℂ) * z0 + (waveVec L m 1 : ℂ) * z1 +
            (waveVec L m 2 : ℂ) * z2)) *
          (Complex.I * crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m) i) := by
    ext z1
    simp only [curlExt, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, mkVec3C, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [heq]
  exact Differentiable.fun_sum fun m _ =>
    (((((differentiable_id.const_mul _).const_add _).add_const _).const_mul _).cexp).mul_const _

lemma curlExt_differentiable_2 {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (i : Fin 3) (z0 z1 : ℂ) :
    Differentiable ℂ (fun z2 : ℂ => hB.curlExt (mkVec3C z0 z1 z2) i) := by
  have heq : (fun z2 : ℂ => hB.curlExt (mkVec3C z0 z1 z2) i) = fun z2 =>
      ∑ m ∈ hB.freqs,
        Complex.exp (Complex.I * ((waveVec L m 0 : ℂ) * z0 + (waveVec L m 1 : ℂ) * z1 +
            (waveVec L m 2 : ℂ) * z2)) *
          (Complex.I * crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m) i) := by
    ext z2
    simp only [curlExt, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, mkVec3C, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [heq]
  exact Differentiable.fun_sum fun m _ =>
    (((((differentiable_id.const_mul _).const_add _)).const_mul _).cexp).mul_const _

/-- 3D product reproducing kernel `K(w) = ∏_{j=0}^2 k₁(w_j)`. -/
def kernel3D (w : Vec3C) : ℂ :=
  ∏ j : Fin 3, kernel1D (w j)

/-- **3D Complex Reproducing Identity** for `curlExt`: for every `w : Vec3C` and `i : Fin 3`,
`curlExt w i = ∫_{ℝ³} kernel3D (w - y) * curlSmooth B y i dy`. -/
lemma curlExt_reproducing {L : ℝ} {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
    (w : Vec3C) (i : Fin 3) :
    hB.curlExt w i =
      ∫ y : Vec3, kernel3D (w - vecToComplex 3 y) * curlSmooth (fun z => vecToComplex 3 (B z)) y i := by
  obtain ⟨C₁, hC₁, hdec⟩ := kernel1D_decay
  -- For each mode `m ∈ hB.freqs`, `∫_{ℝ³} K(w - y) e^{i κ_m · y} dy = e^{i ∑_j κ_m j w_j}`!
  have hmode : ∀ m ∈ hB.freqs,
      Integrable (fun y : Vec3 =>
          kernel3D (w - vecToComplex 3 y) *
            Complex.exp (Complex.I * (⟪waveVec L m, y⟫_ℝ : ℂ))) volume ∧
        ∫ y : Vec3, kernel3D (w - vecToComplex 3 y) *
            Complex.exp (Complex.I * (⟪waveVec L m, y⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin 3, (waveVec L m j : ℂ) * w j) := by
    intro m hm
    have hprod_eq : (fun y : Vec3 => kernel3D (w - vecToComplex 3 y) *
          Complex.exp (Complex.I * (⟪waveVec L m, y⟫_ℝ : ℂ))) =
        (fun u : Fin 3 → ℝ => ∏ j : Fin 3,
          (kernel1D (w j - (u j : ℂ)) * Complex.exp (Complex.I * (waveVec L m j : ℂ) * (u j : ℂ)))) ∘
          vecMeasurableEquivPi 3 := by
      ext y
      simp only [Function.comp_apply, kernel3D, Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [PiLp.sub_apply, vecToComplex_apply, vecMeasurableEquivPi, PiLp.homeomorph]
      · rw [← Complex.exp_sum]
        congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [vecMeasurableEquivPi, PiLp.homeomorph]; ring
    have h1d_int : ∀ j : Fin 3, Integrable (fun t : ℝ =>
        kernel1D (w j - (t : ℂ)) * Complex.exp (Complex.I * (waveVec L m j : ℂ) * (t : ℂ))) volume := by
      intro j
      have hcont : Continuous (fun t : ℝ =>
          kernel1D (w j - (t : ℂ)) * Complex.exp (Complex.I * (waveVec L m j : ℂ) * (t : ℂ))) :=
        (continuous_kernel1D.comp (continuous_const.sub Complex.continuous_ofReal)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      have h5 := (integrable_inv_one_add_abs_pow (k := 5) (by omega)).comp_sub_left (w j).re
      refine (h5.const_mul (C₁ * Real.exp ((2 * Real.pi / Real.sqrt 3) * |(w j).im|))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_mul, show Complex.I * (waveVec L m j : ℂ) * (t : ℂ) =
          Complex.I * ((waveVec L m j * t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      have hbd := hdec (w j - (t : ℂ))
      have hre : (w j - (t : ℂ)).re = (w j).re - t := by simp
      have him : (w j - (t : ℂ)).im = (w j).im := by simp
      rw [hre, him] at hbd; linarith
    have hpi_int : Integrable (fun u : Fin 3 → ℝ => ∏ j : Fin 3,
        (kernel1D (w j - (u j : ℂ)) * Complex.exp (Complex.I * (waveVec L m j : ℂ) * (u j : ℂ))))
        volume :=
      Integrable.fintype_prod fun j => h1d_int j
    have hmp := measurePreserving_vecMeasurableEquivPi 3
    refine ⟨?_, ?_⟩
    · rw [hprod_eq]
      exact (hmp.integrable_comp_emb (vecMeasurableEquivPi 3).measurableEmbedding).mpr hpi_int
    · rw [hprod_eq]
      refine (hmp.integral_comp (vecMeasurableEquivPi 3).measurableEmbedding
        (fun u : Fin 3 → ℝ => ∏ j : Fin 3,
          (kernel1D (w j - (u j : ℂ)) * Complex.exp (Complex.I * (waveVec L m j : ℂ) * (u j : ℂ))))).trans ?_
      rw [integral_fintype_prod_volume_eq_prod
        (fun j (t : ℝ) => kernel1D (w j - (t : ℂ)) * Complex.exp (Complex.I * (waveVec L m j : ℂ) * (t : ℂ)))]
      have hκ_le : ∀ j : Fin 3, |waveVec L m j| ≤ Real.pi := fun j => by
        have hlt := hB.freq_lt_pi m hm
        have hcoord : |waveVec L m j| ≤ ‖waveVec L m‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (waveVec L m) j
        exact hcoord.trans hlt.le
      simp_rw [fun j => kernel1D_reproducing_complex (hκ_le j) (w j)]
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_eq : (fun y : Vec3 => kernel3D (w - vecToComplex 3 y) *
        curlSmooth (fun z => vecToComplex 3 (B z)) y i) =
      fun y => ∑ m ∈ hB.freqs,
        (Complex.I * crossC (vecToComplex 3 (waveVec L m)) (hB.coeff m) i) *
          (kernel3D (w - vecToComplex 3 y) *
            Complex.exp (Complex.I * (⟪waveVec L m, y⟫_ℝ : ℂ))) := by
    ext y
    rw [← hB.curlExt_real y]
    simp only [curlExt, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp_eq : Complex.exp (Complex.I * ∑ j : Fin 3, (waveVec L m j : ℂ) * vecToComplex 3 y j) =
        Complex.exp (Complex.I * (⟪waveVec L m, y⟫_ℝ : ℂ)) := by
      congr 2
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, vecToComplex_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp_eq]; ring
  rw [hsum_eq, integral_finsetSum hB.freqs fun m hm => (hmode m hm).1.const_mul _]
  simp only [curlExt, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_const_mul, (hmode m hm).2, mul_comm]

end BandLimitedTorusField

/-! #### Step (i): Periodic Image Tiling Integral on `ℝ³` -/

private lemma wrapMod_add_int_mul {L : ℝ} (hL : 0 < L) (x : ℝ) (k : ℤ) :
    wrapMod L (x + (k : ℝ) * L) = wrapMod L x := by
  unfold wrapMod
  have hdiv : (x + (k : ℝ) * L) / L + 1 / 2 = (x / L + 1 / 2) + (k : ℝ) := by
    field_simp [hL.ne']; ring
  rw [hdiv, Int.floor_add_intCast, Int.cast_add]
  ring

private lemma torusDist1D_add_int_mul {L : ℝ} (hL : 0 < L) (a b : ℝ) (k : ℤ) :
    torusDist1D L (a + (k : ℝ) * L) b = torusDist1D L a b := by
  unfold torusDist1D
  have h : a + (k : ℝ) * L - b = (a - b) + (k : ℝ) * L := by ring
  rw [h, wrapMod_add_int_mul hL]

private lemma torusWeight_periodic {L : ℝ} (hL : 0 < L) (q0 : Fin 3 → ℝ) (s : ℝ)
    (m : Fin 3 → ℤ) (y : Vec3) :
    torusWeight L (fun j => (y + L • intVec m) j) q0 s = torusWeight L (fun j => y j) q0 s := by
  have harc : ∀ j : Fin 3,
      torusArcDist1D L ((y + L • intVec m) j) (q0 j) s = torusArcDist1D L (y j) (q0 j) s := fun j => by
    unfold torusArcDist1D
    congr 1; ext r; simp only [Set.mem_image, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]
    refine exists_congr fun z => and_congr_right fun _ => ?_
    have h : y j + L * (m j : ℝ) = y j + (m j : ℝ) * L := by ring
    rw [h, torusDist1D_add_int_mul hL]
  unfold torusWeight cubeDistTorus
  simp_rw [harc]

/-- `L`-periodicity shifts an open `L`-cube integral to `openOriginCube L`. -/
private lemma setIntegral_openCube_eq_openOriginCube_periodic {L : ℝ} (hL : 0 < L) (c : Vec3)
    {f : Vec3 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ a : Fin 3 → ℝ, ∃ M : ℝ, ∀ x ∈ openBox a (fun j => a j + L), ‖f x‖ ≤ M)
    (hper : ∀ (m : Fin 3 → ℤ) (x : Vec3), f (x + L • intVec m) = f x) :
    ∫ x in openCube c L, f x = ∫ x in openOriginCube L, f x := by
  have h1d : ∀ (a : ℝ) (g : ℝ → ℝ), (∀ t, g (t + L) = g t) →
      ∫ t in Ioo a (a + L), g t = ∫ t in Ioo (0 : ℝ) L, g t := fun a g hg => by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + L),
      ← intervalIntegral.integral_of_le hL.le]
    simpa using Function.Periodic.intervalIntegral_add_eq hg a 0
  have hbox_eq : ∀ (a : Fin 3 → ℝ),
      ∫ x in openBox a (fun j => a j + L), f x =
        ∫ x0 in Ioo (a 0) (a 0 + L), ∫ x1 in Ioo (a 1) (a 1 + L), ∫ x2 in Ioo (a 2) (a 2 + L),
          f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, x2]) := fun a => by
    obtain ⟨M, hM⟩ := hf_bdd a
    have hpre : openBox a (fun j => a j + L) =
        (vecMeasurableEquivPi 3) ⁻¹' Set.univ.pi (fun j : Fin 3 => Ioo (a j) (a j + L)) := by
      ext x; simp [openBox, vecMeasurableEquivPi, PiLp.homeomorph]
    have hcomp : ∀ x : Vec3, f x = f ((vecMeasurableEquivPi 3).symm (vecMeasurableEquivPi 3 x)) := fun x => by simp
    conv_lhs => rw [hpre]; arg 2; ext x; rw [hcomp x]
    rw [(measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding
      (fun u : Fin 3 → ℝ => f ((vecMeasurableEquivPi 3).symm u))]
    let μi : Fin 3 → Measure ℝ := fun j => volume.restrict (Ioo (a j) (a j + L))
    have : ∀ j : Fin 3, IsFiniteMeasure (μi j) := fun j =>
      ⟨by simp [μi, Real.volume_Ioo]⟩
    have hsplit1 : (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
          (Set.univ.pi fun j : Fin 3 => Ioo (a j) (a j + L)) = Measure.pi μi :=
      (Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ))
        (fun j : Fin 3 => Ioo (a j) (a j + L)))
    change ∫ u, f ((vecMeasurableEquivPi 3).symm u) ∂((Measure.pi fun _ : Fin 3 => volume).restrict _) = _
    rw [hsplit1]
    have hf_pi : Integrable (fun u : Fin 3 → ℝ => f ((vecMeasurableEquivPi 3).symm u)) (Measure.pi μi) := by
      rw [← hsplit1]
      have : IsFiniteMeasure ((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
          (Set.univ.pi fun j : Fin 3 => Ioo (a j) (a j + L))) := by
        rw [hsplit1]; infer_instance
      refine MemLp.integrable one_le_two (MemLp.of_bound
        (hf_meas.comp (vecMeasurableEquivPi 3).symm.measurable).aestronglyMeasurable (max M 0)
        (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun u hu => ?_))
      have hmem : (vecMeasurableEquivPi 3).symm u ∈ openBox a (fun j => a j + L) := by
        rw [hpre, Set.mem_preimage, (vecMeasurableEquivPi 3).apply_symm_apply]; exact hu
      exact (hM _ hmem).trans (le_max_left _ _)
    have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove μi 0
    have hmp2 := MeasureTheory.measurePreserving_piFinTwo (fun j : Fin 2 => μi (Fin.succAbove 0 j))
    have hf_prod1 : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        f ((vecMeasurableEquivPi 3).symm ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm z)))
        ((μi 0).prod (Measure.pi fun j : Fin 2 => μi (Fin.succAbove 0 j))) :=
      (hmp1.symm.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurableEmbedding).mpr hf_pi
    have h1 := hmp1.symm.integral_comp' (g := fun u : Fin 3 → ℝ => f ((vecMeasurableEquivPi 3).symm u))
    rw [← h1, MeasureTheory.integral_prod _ hf_prod1]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x0 hx0 => ?_)
    have h2 := hmp2.symm.integral_comp' (g := fun v : Fin 2 → ℝ =>
      f ((vecMeasurableEquivPi 3).symm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (x0, v))))
    have hpt_eq : (fun p : ℝ × ℝ =>
        f ((vecMeasurableEquivPi 3).symm
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
            (x0, (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm p)))) =
        fun p => f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, p.1, p.2]) := by
      funext ⟨x1, x2⟩
      congr 1; ext j
      fin_cases j <;> rfl
    have hf_prod2 : Integrable (fun p : ℝ × ℝ =>
        f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, p.1, p.2])) ((μi 1).prod (μi 2)) := by
      have hmeas_p : Measurable (fun p : ℝ × ℝ =>
          f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, p.1, p.2])) := by
        rw [← hpt_eq]
        exact (hf_meas.comp (vecMeasurableEquivPi 3).symm.measurable).comp
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurable.comp
            (measurable_const.prodMk (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm.measurable))
      have hrest : (μi 1).prod (μi 2) =
          (volume.prod volume).restrict (Ioo (a 1) (a 1 + L) ×ˢ Ioo (a 2) (a 2 + L)) := by
        simp [μi, Measure.prod_restrict]
      rw [hrest]
      have : IsFiniteMeasure ((volume.prod volume).restrict
          (Ioo (a 1) (a 1 + L) ×ˢ Ioo (a 2) (a 2 + L))) := by
        rw [← hrest]; infer_instance
      refine MemLp.integrable one_le_two (MemLp.of_bound hmeas_p.aestronglyMeasurable (max M 0)
        (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_))
      have hmem : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, p.1, p.2] : Vec3) ∈
          openBox a (fun j => a j + L) := by
        intro j; fin_cases j
        · exact hx0
        · exact hp.1
        · exact hp.2
      exact (hM _ hmem).trans (le_max_left _ _)
    dsimp only
    rw [← h2, hpt_eq]
    exact MeasureTheory.integral_prod _ hf_prod2
  have hQ_eq : openCube c L = openBox (fun j => c j - L / 2) (fun j => (c j - L / 2) + L) := by
    ext x; simp only [openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo]
    exact forall_congr' fun j => by ring_nf
  have hO_eq : openOriginCube L = openBox (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ) + L) := by
    ext x; simp [openOriginCube, openOriginCubeD, openBox]
  rw [hQ_eq, hO_eq, hbox_eq, hbox_eq]
  have hper_coord : ∀ (j : Fin 3) (x : Vec3), f (x + L • stdBasis j) = f x := fun j x => by
    let m : Fin 3 → ℤ := fun k => if k = j then 1 else 0
    have heq : intVec m = stdBasis j := by
      ext k; simp [intVec, stdBasis, m]
    rw [← heq]; exact hper m x
  -- Shift x0, x1, x2 one by one using `h1d`!
  have step2 : ∀ x0 x1 : ℝ,
      ∫ x2 in Ioo (c 2 - L / 2) (c 2 - L / 2 + L), f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, x2]) =
        ∫ x2 in Ioo (0 : ℝ) (0 + L), f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, x2]) := fun x0 x1 => by
    rw [zero_add]
    refine h1d (c 2 - L / 2) _ fun t => ?_
    have heq : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, t + L] : Vec3) =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, t] + L • stdBasis 2 := by
      ext j; fin_cases j <;> simp [stdBasis]
    rw [heq]; exact hper_coord 2 _
  simp_rw [step2]
  have step1 : ∀ x0 : ℝ,
      ∫ x1 in Ioo (c 1 - L / 2) (c 1 - L / 2 + L),
          (∫ x2 in Ioo (0 : ℝ) (0 + L), f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, x2])) =
        ∫ x1 in Ioo (0 : ℝ) (0 + L),
          (∫ x2 in Ioo (0 : ℝ) (0 + L), f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, x2])) := fun x0 => by
    rw [zero_add]
    refine h1d (c 1 - L / 2) _ fun t => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x2 _ => ?_
    have heq : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, t + L, x2] : Vec3) =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, t, x2] + L • stdBasis 1 := by
      ext j; fin_cases j <;> simp [stdBasis]
    rw [heq]; exact hper_coord 1 _
  simp_rw [step1]
  rw [zero_add]
  refine h1d (c 0 - L / 2) _ fun t => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun x1 _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun x2 _ => ?_
  have heq : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![t + L, x1, x2] : Vec3) =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![t, x1, x2] + L • stdBasis 0 := by
    ext j; fin_cases j <;> simp [stdBasis]
  rw [heq]; exact hper_coord 0 _

/-- **Theorem 7.3 (`thm:sup`) Step (i) Integral Form**: for `1 ≤ s ≤ L` and any continuous
nonnegative `L`-periodic function `g : Vec3 → ℝ`, `y ↦ imageWeight c y * g y` is integrable on `ℝ³`
and `∫_{ℝ³} imageWeight c y * g y dy ≤ C_im * ∫_{(0,L)³} torusWeight L y (c - s/2) s * g y dy`. -/
lemma integral_imageWeight_mul_periodic_le {L s : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L) (c : Vec3)
    {g : Vec3 → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_per : ∀ (m : Fin 3 → ℤ) (x : Vec3), g (x + L • intVec m) = g x) :
    Integrable (fun y : Vec3 => imageWeight (fun j => c j) (fun j => y j) * g y) volume ∧
      ∫ y : Vec3, imageWeight (fun j => c j) (fun j => y j) * g y ≤
        C_im * ∫ y in openOriginCube L,
          torusWeight L (fun j => y j) (fun j => c j - s / 2) s * g y := by
  have hL_pos : 0 < L := by linarith
  have hs_pos : 0 < s := by linarith
  let W : Vec3 → ℝ := fun y => imageWeight (fun j => c j) (fun j => y j)
  let wQ : Vec3 → ℝ := fun y => torusWeight L (fun j => y j) (fun j => c j - s / 2) s
  have hW_cont : Continuous W := by
    have hsum : Continuous (fun y : Vec3 => ∑ j : Fin 3, (y j - c j) ^ 2) :=
      continuous_finsetSum _ fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).pow 2
    exact ((continuous_const.add (Real.continuous_sqrt.comp hsum)).pow 8).inv₀ fun y => by
      change (1 + Real.sqrt _) ^ 8 ≠ 0; positivity
  have hwQ_meas : Measurable wQ := by
    have harc_cont : ∀ (a : ℝ), Continuous (fun z : ℝ => torusArcDist1D L z a s) := fun a => by
      refine Metric.continuous_iff.mpr fun z ε hε => ⟨ε, hε, fun z' hz' => ?_⟩
      rw [Real.dist_eq] at hz' ⊢
      have h1 : ∀ u v : ℝ, torusArcDist1D L u a s ≤ torusArcDist1D L v a s + |u - v| := fun u v => by
        have hle : ∀ y ∈ Set.Icc a (a + s), torusArcDist1D L u a s - |u - v| ≤ torusDist1D L v y := fun y hy => by
          have htri := torusDist1D_triangle hL_pos u v y
          have huv := torusDist1D_le_abs_sub hL_pos u v
          have hinf : torusArcDist1D L u a s ≤ torusDist1D L u y :=
            csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact torusDist1D_nonneg L u w⟩ ⟨y, hy, rfl⟩
          linarith
        linarith [le_torusArcDist1D hs_pos.le hle]
      rw [abs_lt]
      have h1' := h1 z' z
      have h2' := h1 z z'
      rw [abs_sub_comm] at h2'
      exact ⟨by linarith, by linarith⟩
    have hdist_cont : Continuous (fun y : Vec3 => cubeDistTorus L (fun j => y j) (fun j => c j - s / 2) s) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
        ((harc_cont (c j - s / 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow 2)
    exact (((continuous_const.add (hdist_cont.div_const s)).pow 4).inv₀ fun y => by
      have : 0 ≤ cubeDistTorus L (fun j => y j) (fun j => c j - s / 2) s := Real.sqrt_nonneg _
      change (1 + cubeDistTorus L (fun j => y j) (fun j => c j - s / 2) s / s) ^ 4 ≠ 0
      positivity).measurable
  -- Tile `ℝ³` by `S m := openCube (c + L • intVec m) L` (`m : Fin 3 → ℤ`).
  let S : (Fin 3 → ℤ) → Set Vec3 := fun m => openCube (c + L • intVec m) L
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m => measurableSet_openCube _ _
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    funext j
    have h1 := hy₁ j
    have h2 := hy₂ j
    change y j ∈ Ioo ((c + L • intVec m₁) j - L / 2) ((c + L • intVec m₁) j + L / 2) at h1
    change y j ∈ Ioo ((c + L • intVec m₂) j - L / 2) ((c + L • intVec m₂) j + L / 2) at h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, Set.mem_Ioo] at h1 h2
    have hlt1 : (m₁ j : ℝ) - (m₂ j : ℝ) < 1 := by nlinarith
    have hlt2 : (m₂ j : ℝ) - (m₁ j : ℝ) < 1 := by nlinarith
    have hZ1 : m₁ j - m₂ j < 1 := by exact_mod_cast hlt1
    have hZ2 : m₂ j - m₁ j < 1 := by exact_mod_cast hlt2
    omega
  have hS_cover : (⋃ m : Fin 3 → ℤ, S m) =ᵐ[volume] (Set.univ : Set Vec3) := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub : (Set.univ : Set Vec3) \ (⋃ m : Fin 3 → ℤ, S m) ⊆
        ⋃ j : Fin 3, ⋃ k : ℤ, {y : Vec3 | y j = c j + (k : ℝ) * L - L / 2} := by
      intro y hy
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, true_and, not_exists] at hy
      let m : Fin 3 → ℤ := fun j => ⌊(y j - c j) / L + 1 / 2⌋
      have hnot := hy m
      simp only [S, openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, intVec_apply, not_forall, not_and_or, not_lt] at hnot
      rcases hnot with ⟨j, hj⟩
      have hfl1 : (m j : ℝ) ≤ (y j - c j) / L + 1 / 2 := Int.floor_le _
      have hfl2 : (y j - c j) / L + 1 / 2 < (m j : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : c j + L * (m j : ℝ) - L / 2 ≤ y j := by
        have := mul_le_mul_of_nonneg_right hfl1 hL_pos.le
        have hrew : ((y j - c j) / L + 1 / 2) * L = y j - c j + L / 2 := by field_simp [hL_pos.ne']
        linarith
      have hhi : y j < c j + L * (m j : ℝ) + L / 2 := by
        have := mul_lt_mul_of_pos_right hfl2 hL_pos
        have hrew : ((y j - c j) / L + 1 / 2) * L = y j - c j + L / 2 := by field_simp [hL_pos.ne']
        linarith
      rcases hj with hj1 | hj2
      · refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨m j, ?_⟩⟩
        change y j = c j + (m j : ℝ) * L - L / 2
        linarith
      · linarith
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]; intro j
    rw [measure_iUnion_null_iff]; intro k
    exact volume_hyperplane_eq_zero j _
  -- Tonelli via `lintegral`: `∫⁻_{ℝ³} W g = ∫⁻_{openCube c L} (∑'_m W(y + m L)) g(y) ≤ C_im ∫⁻_{openCube c L} wQ g`!
  have hlint : ∫⁻ y : Vec3, ENNReal.ofReal (W y * g y) ≤
      ENNReal.ofReal C_im * ∫⁻ y in openCube c L, ENNReal.ofReal (wQ y * g y) := by
    calc ∫⁻ y : Vec3, ENNReal.ofReal (W y * g y)
        = ∫⁻ y in (Set.univ : Set Vec3), ENNReal.ofReal (W y * g y) := by rw [Measure.restrict_univ]
      _ = ∫⁻ y in (⋃ m : Fin 3 → ℤ, S m), ENNReal.ofReal (W y * g y) :=
          (setLIntegral_congr hS_cover).symm
      _ = ∑' m : Fin 3 → ℤ, ∫⁻ y in S m, ENNReal.ofReal (W y * g y) :=
          lintegral_iUnion hS_meas hS_disj _
      _ = ∑' m : Fin 3 → ℤ, ∫⁻ y in openCube c L, ENNReal.ofReal (W (y + L • intVec m) * g y) := by
          congr 1; funext m
          have hpre : (fun y : Vec3 => y + L • intVec m) ⁻¹' S m = openCube c L := by
            ext y
            simp only [Set.mem_preimage, S, openCube, openCubeD, openBox, mem_ofPred_eq, mem_Ioo,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            exact forall_congr' fun j => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
              fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
          have hstep := (measurePreserving_add_right (volume : Measure Vec3) (L • intVec m)).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.addRight (L • intVec m)).measurableEmbedding
            (fun z => ENNReal.ofReal (W z * g z)) (S m)
          rw [hpre] at hstep
          rw [← hstep]
          refine setLIntegral_congr_fun (measurableSet_openCube c L) fun y _ => ?_
          rw [hg_per m y]
      _ = ∫⁻ y in openCube c L, ∑' m : Fin 3 → ℤ, ENNReal.ofReal (W (y + L • intVec m) * g y) := by
          symm
          refine lintegral_tsum fun m => ?_
          exact ((hW_cont.comp (continuous_id.add continuous_const)).mul hg_cont).measurable.ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ y in openCube c L, ENNReal.ofReal C_im * ENNReal.ofReal (wQ y * g y) := by
          refine setLIntegral_mono_ae' (measurableSet_openCube c L) (Eventually.of_forall fun y hy => ?_)
          have hy_bd : ∀ j : Fin 3, |y j - c j| ≤ L / 2 := fun j => by
            have hj := hy j
            change y j ∈ Ioo (c j - L / 2) (c j + L / 2) at hj
            exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
          have hsumm := summable_imageWeight_shift hs hsL (fun j => c j) (fun j => y j) hy_bd
          have htsum_le := tsum_imageWeight_le_Cim_torusWeight hs hsL (fun j => c j) (fun j => y j) hy_bd
          have hpt : (fun m : Fin 3 → ℤ => ENNReal.ofReal (W (y + L • intVec m) * g y)) =
              fun m => ENNReal.ofReal (imageWeight (fun j => c j) (fun j => y j + (m j : ℝ) * L)) *
                ENNReal.ofReal (g y) := by
            funext m
            have hW_arg : W (y + L • intVec m) =
                imageWeight (fun j => c j) (fun j => y j + (m j : ℝ) * L) := by
              dsimp only [W]; congr 1; funext j
              simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]; ring
            rw [hW_arg, ENNReal.ofReal_mul (imageWeight_nonneg _ _)]
          rw [hpt, ENNReal.tsum_mul_right,
            ← ENNReal.ofReal_tsum_of_nonneg (fun m => imageWeight_nonneg _ _) hsumm,
            ← ENNReal.ofReal_mul (tsum_nonneg fun _ => imageWeight_nonneg _ _),
            ← ENNReal.ofReal_mul C_im_pos.le]
          apply ENNReal.ofReal_le_ofReal
          have hmul := mul_le_mul_of_nonneg_right htsum_le (hg_nn y)
          linarith
      _ = ENNReal.ofReal C_im * ∫⁻ y in openCube c L, ENNReal.ofReal (wQ y * g y) :=
          lintegral_const_mul _ (hwQ_meas.mul hg_cont.measurable).ennreal_ofReal
  -- RHS is integrable (bounded by `sup g` on compact `closure (openCube c L)`)!
  have hcl : IsCompact (closure (openCube c L)) :=
    (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal (openBox_subset_closedBox _ _) (isClosed_closedBox _ _))
  obtain ⟨Mg, hMg⟩ := hcl.exists_bound_of_continuousOn hg_cont.continuousOn
  have hwQ_le1 : ∀ y : Vec3, wQ y ≤ 1 := fun y => by
    unfold wQ torusWeight
    have hd : 0 ≤ cubeDistTorus L (fun j => y j) (fun j => c j - s / 2) s / s :=
      div_nonneg (Real.sqrt_nonneg _) hs_pos.le
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hrhs_int : Integrable (fun y => wQ y * g y) (volume.restrict (openCube c L)) := by
    have : IsFiniteMeasure (volume.restrict (openCube c L)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top c L⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound
      (hwQ_meas.mul hg_cont.measurable).aestronglyMeasurable (max Mg 0)
      (ae_restrict_of_forall_mem (measurableSet_openCube c L) fun y hy => ?_))
    have hw_nn : 0 ≤ wQ y := by unfold wQ torusWeight; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn (hg_nn y))]
    calc wQ y * g y ≤ 1 * g y := mul_le_mul_of_nonneg_right (hwQ_le1 y) (hg_nn y)
      _ = g y := one_mul _
      _ ≤ ‖g y‖ := le_abs_self _
      _ ≤ max Mg 0 := (hMg y (subset_closure hy)).trans (le_max_left _ _)
  have hW_int : Integrable (fun y => W y * g y) volume := by
    refine ⟨(hW_cont.mul hg_cont).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
      mul_nonneg (imageWeight_nonneg _ _) (hg_nn y))]
    refine hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
      mul_nonneg (by unfold wQ torusWeight; positivity) (hg_nn y))).mp hrhs_int.hasFiniteIntegral
  refine ⟨hW_int, ?_⟩
  have hreal_le : ∫ y : Vec3, W y * g y ≤ C_im * ∫ y in openCube c L, wQ y * g y := by
    have hL_eq : ENNReal.ofReal (∫ y : Vec3, W y * g y) =
        ∫⁻ y : Vec3, ENNReal.ofReal (W y * g y) :=
      ofReal_integral_eq_lintegral_ofReal hW_int
        (Eventually.of_forall fun y => mul_nonneg (imageWeight_nonneg _ _) (hg_nn y))
    have hR_eq : ENNReal.ofReal (C_im * ∫ y in openCube c L, wQ y * g y) =
        ENNReal.ofReal C_im * ∫⁻ y in openCube c L, ENNReal.ofReal (wQ y * g y) := by
      rw [ENNReal.ofReal_mul C_im_pos.le,
        ofReal_integral_eq_lintegral_ofReal hrhs_int
          (Eventually.of_forall fun y => mul_nonneg (by unfold wQ torusWeight; positivity) (hg_nn y))]
    rw [← hL_eq, ← hR_eq] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C_im_pos.le
      (integral_nonneg fun y => mul_nonneg (by unfold wQ torusWeight; positivity) (hg_nn y)))).mp hlint
  have hshift := setIntegral_openCube_eq_openOriginCube_periodic hL_pos c (f := fun y => wQ y * g y)
    (hwQ_meas.mul hg_cont.measurable)
    (fun a => by
      have hcla : IsCompact (closure (openBox a (fun j => a j + L))) :=
        (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
          (closure_minimal (openBox_subset_closedBox _ _) (isClosed_closedBox _ _))
      obtain ⟨Ma, hMa⟩ := hcla.exists_bound_of_continuousOn hg_cont.continuousOn
      refine ⟨max Ma 0, fun y hy => ?_⟩
      have hw_nn : 0 ≤ wQ y := by unfold wQ torusWeight; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hw_nn (hg_nn y))]
      calc wQ y * g y ≤ 1 * g y := mul_le_mul_of_nonneg_right (hwQ_le1 y) (hg_nn y)
        _ = g y := one_mul _
        _ ≤ ‖g y‖ := le_abs_self _
        _ ≤ max Ma 0 := (hMa y (subset_closure hy)).trans (le_max_left _ _))
    (fun m y => by dsimp only [wQ]; rw [torusWeight_periodic hL_pos, hg_per m y])
  rwa [hshift] at hreal_le

/-! #### Step (ii): Polydisc Supremum Bound for `curlExt` -/

/-- Absolute constant `A_c > 0` for the polydisc supremum bound of Theorem 7.3 Step (ii). -/
lemma exists_polydisc_sup_bound :
    ∃ A_c : ℝ, 0 < A_c ∧
      ∀ {L s Υ u'Q : ℝ} (_hs : 1 ≤ s) (_hsL : s ≤ L) (_hΥ : 0 ≤ Υ) (_hu : 0 ≤ u'Q)
        (c : Vec3) {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B),
        (∫ x in openOriginCube L,
            torusWeight L (fun j => x j) (fun j => c j - s / 2) s *
              ∑ α : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y => B y i) x (stdBasis α)) ^ 2 ≤
          Υ * u'Q) →
        ∀ (w : Vec3C), w ∈ closedPolydisc3 (vecToComplex 3 c) s → ∀ i : Fin 3,
          ‖hB.curlExt w i‖ ≤
            A_c * Real.exp (2 * Real.pi * Real.sqrt 3 * s) *
              (1 + Real.sqrt 3 * s) ^ 10 * Real.sqrt (Υ * u'Q) := by
  obtain ⟨C₁, hC₁, hdec⟩ := kernel1D_decay
  let A_c : ℝ := 4 * C₁ ^ 3 * Real.sqrt C_im
  refine ⟨A_c, by dsimp only [A_c]; have := C_im_pos; positivity, ?_⟩
  intro L s Υ u'Q hs hsL hΥ hu c B hB hgrad w hw i
  have hs_pos : 0 < s := by linarith
  have hL_pos : 0 < L := by linarith
  let W : Vec3 → ℝ := fun y => imageWeight (fun j => c j) (fun j => y j)
  let g : Vec3 → ℝ := fun y => ∑ α : Fin 3, ∑ k : Fin 3, (fderiv ℝ (fun z => B z k) y (stdBasis α)) ^ 2
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun k _ => ?_
    have hcd : ContDiff ℝ 1 (fun z => B z k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (hB.contDiff_real.of_le (by simp))
    exact (((hcd.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_per : ∀ (m : Fin 3 → ℤ) (y : Vec3), g (y + L • intVec m) = g y := fun m y => by
    dsimp only [g]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hB.periodic_fderiv hL_pos m y α k]
  obtain ⟨hWg_int, hWg_le⟩ := integral_imageWeight_mul_periodic_le hs hsL c hg_cont hg_nn hg_per
  -- Bound `∫_{ℝ³} W(y) ‖ϖ_i(y)‖² dy ≤ 2 C_im Υ u'Q`.
  let ϖi : Vec3 → ℂ := fun y => curlSmooth (fun z => vecToComplex 3 (B z)) y i
  have hϖ_cont : Continuous ϖi := by
    have heq : ϖi = fun y => hB.curlExt (vecToComplex 3 y) i := funext fun y => (hB.curlExt_real y).symm ▸ rfl
    rw [heq]; exact (hB.curlExt_continuous i).comp (vecToComplex 3).continuous
  have hWϖ_int : Integrable (fun y : Vec3 => W y * ‖ϖi y‖ ^ 2) volume := by
    have hW_cont : Continuous W := by
      have hsum : Continuous (fun y : Vec3 => ∑ j : Fin 3, (y j - c j) ^ 2) :=
        continuous_finsetSum _ fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).pow 2
      exact ((continuous_const.add (Real.continuous_sqrt.comp hsum)).pow 8).inv₀ fun y => by
        change (1 + Real.sqrt _) ^ 8 ≠ 0; positivity
    refine (hWg_int.const_mul 2).mono' (hW_cont.mul (hϖ_cont.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (imageWeight_nonneg _ _) (sq_nonneg _))]
    have h1 : ‖ϖi y‖ ^ 2 ≤ ‖curlSmooth (fun z => vecToComplex 3 (B z)) y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
    have h2 := hB.curlSmooth_norm_sq_le_two_grad y
    have hWnn : 0 ≤ W y := imageWeight_nonneg _ _
    nlinarith
  have hWϖ_le : ∫ y : Vec3, W y * ‖ϖi y‖ ^ 2 ≤ 2 * C_im * (Υ * u'Q) := by
    calc ∫ y : Vec3, W y * ‖ϖi y‖ ^ 2
        ≤ ∫ y : Vec3, 2 * (W y * g y) := by
          refine integral_mono hWϖ_int (hWg_int.const_mul 2) fun y => ?_
          have h1 : ‖ϖi y‖ ^ 2 ≤ ‖curlSmooth (fun z => vecToComplex 3 (B z)) y‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
          have h2 := hB.curlSmooth_norm_sq_le_two_grad y
          nlinarith [imageWeight_nonneg (fun j => c j) (fun j => y j)]
      _ = 2 * ∫ y : Vec3, W y * g y := integral_const_mul _ _
      _ ≤ 2 * (C_im * ∫ y in openOriginCube L,
            torusWeight L (fun j => y j) (fun j => c j - s / 2) s * g y) :=
          mul_le_mul_of_nonneg_left hWg_le (by norm_num)
      _ ≤ 2 * (C_im * (Υ * u'Q)) := by
          gcongr; exact C_im_pos.le
      _ = 2 * C_im * (Υ * u'Q) := by ring
  -- Bound `∫_{ℝ³} ‖K(w - y)‖² W(y)⁻¹ dy ≤ 8 C₁⁶ exp(4π√3 s) (1 + √3 s)⁸`!
  have hw_coord : ∀ j : Fin 3, |(w j).re - c j| ≤ s ∧ |(w j).im| ≤ s := fun j => by
    have hj : ‖w j - (c j : ℂ)‖ ≤ s := by
      simpa [closedPolydisc3, Metric.mem_closedBall, Complex.dist_eq, vecToComplex_apply] using hw j
    constructor
    · calc |(w j).re - c j| = |(w j - (c j : ℂ)).re| := by simp
        _ ≤ ‖w j - (c j : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ s := hj
    · calc |(w j).im| = |(w j - (c j : ℂ)).im| := by simp
        _ ≤ ‖w j - (c j : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ s := hj
  have hK_pt : ∀ y : Vec3,
      ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)‖ ^ 2 * (W y)⁻¹ ≤
        C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 *
          ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 2)⁻¹ := by
    intro y
    -- 1. `‖K(w - y)‖² ≤ C₁⁶ exp(4π√3 s) ∏_j (1 + |Re w_j - y_j|)⁻¹⁰`
    have hK_bd : ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)‖ ≤
        C₁ ^ 3 * Real.exp (2 * Real.pi * Real.sqrt 3 * s) *
          ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 5)⁻¹ := by
      unfold BandLimitedTorusField.kernel3D
      rw [norm_prod]
      calc ∏ j : Fin 3, ‖kernel1D ((w - vecToComplex 3 y) j)‖
          ≤ ∏ j : Fin 3, (C₁ * ((1 + |(w j).re - y j|) ^ 5)⁻¹ *
              Real.exp ((2 * Real.pi / Real.sqrt 3) * s)) := by
            gcongr with j _
            have h1 := hdec ((w - vecToComplex 3 y) j)
            have hre : ((w - vecToComplex 3 y) j).re = (w j).re - y j := by
              simp [PiLp.sub_apply, vecToComplex_apply]
            have him : ((w - vecToComplex 3 y) j).im = (w j).im := by
              simp [PiLp.sub_apply, vecToComplex_apply]
            rw [hre, him] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw_coord j).2 (by positivity)))
              (by positivity))
        _ = C₁ ^ 3 * Real.exp (2 * Real.pi * Real.sqrt 3 * s) *
              ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 5)⁻¹ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hexp3 : (Real.exp ((2 * Real.pi / Real.sqrt 3) * s)) ^ 3 =
                Real.exp (2 * Real.pi * Real.sqrt 3 * s) := by
              rw [← Real.exp_nat_mul]
              congr 1
              have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
              have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
              field_simp [hs3ne]; rw [hsq3]; ring
            rw [hexp3]; ring
    have hK_sq : ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)‖ ^ 2 ≤
        C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) *
          ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 10)⁻¹ := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hK_bd 2
      refine hp.trans_eq ?_
      rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Real.exp_nat_mul]
      have hpow10 : ∀ j : Fin 3, (((1 + |(w j).re - y j|) ^ 5)⁻¹) ^ 2 =
          ((1 + |(w j).re - y j|) ^ 10)⁻¹ := fun j => by rw [inv_pow, ← pow_mul]
      simp_rw [hpow10]
      ring_nf
    -- 2. `(W y)⁻¹ = (1 + √(∑_j (y_j - c_j)²))⁸ ≤ (1 + √3 s)⁸ ∏_j (1 + |Re w_j - y_j|)⁸`
    have hWinv : (W y)⁻¹ ≤ (1 + Real.sqrt 3 * s) ^ 8 * ∏ j : Fin 3, (1 + |(w j).re - y j|) ^ 8 := by
      have hbase : 1 + Real.sqrt (∑ j : Fin 3, (y j - c j) ^ 2) ≤
          (1 + Real.sqrt 3 * s) * ∏ j : Fin 3, (1 + |(w j).re - y j|) := by
        have htri_y : Real.sqrt (∑ j : Fin 3, (y j - c j) ^ 2) ≤
            Real.sqrt 3 * s + ∑ j : Fin 3, |(w j).re - y j| := by
          have hv : Real.sqrt (∑ j : Fin 3, (y j - c j) ^ 2) = ‖y - c‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (y - c)), norm_sq_vec]; rfl
          let wRe : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j => (w j).re
          have h1 : ‖wRe - c‖ ≤ Real.sqrt 3 * s := by
            have hsq : ‖wRe - c‖ ^ 2 ≤ (Real.sqrt 3 * s) ^ 2 := by
              rw [norm_sq_vec, mul_pow, Real.sq_sqrt (by norm_num)]
              have hc : ∀ j : Fin 3, ((wRe - c) j) ^ 2 ≤ s ^ 2 := fun j => by
                change ((w j).re - c j) ^ 2 ≤ s ^ 2
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hw_coord j).1 2
              calc ∑ j : Fin 3, ((wRe - c) j) ^ 2 ≤ ∑ _j : Fin 3, s ^ 2 :=
                    Finset.sum_le_sum fun j _ => hc j
                _ = 3 * s ^ 2 := by simp
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
          have h2 : ‖y - wRe‖ ≤ ∑ j : Fin 3, |(w j).re - y j| := by
            have hsq : ‖y - wRe‖ ^ 2 ≤ (∑ j : Fin 3, |(w j).re - y j|) ^ 2 := by
              rw [norm_sq_vec, Fin.sum_univ_three, Fin.sum_univ_three]
              simp only [PiLp.sub_apply, wRe, WithLp.equiv_symm_apply]
              have hsqa : ∀ j : Fin 3, (y j - (w j).re) ^ 2 = |(w j).re - y j| ^ 2 := fun j => by
                rw [sq_abs]; ring
              rw [hsqa 0, hsqa 1, hsqa 2]
              nlinarith [abs_nonneg ((w 0).re - y 0), abs_nonneg ((w 1).re - y 1),
                abs_nonneg ((w 2).re - y 2)]
            nlinarith [norm_nonneg (y - wRe),
              Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg ((w j).re - y j)]
          have htri := norm_add_le (y - wRe) (wRe - c)
          rw [sub_add_sub_cancel] at htri
          rw [hv]; linarith
        have hprod_ge : 1 + ∑ j : Fin 3, |(w j).re - y j| ≤ ∏ j : Fin 3, (1 + |(w j).re - y j|) := by
          rw [Fin.sum_univ_three, Fin.prod_univ_three]
          have h0 := abs_nonneg ((w 0).re - y 0)
          have h1 := abs_nonneg ((w 1).re - y 1)
          have h2 := abs_nonneg ((w 2).re - y 2)
          have h01 := mul_nonneg h0 h1
          have h02 := mul_nonneg h0 h2
          have h12 := mul_nonneg h1 h2
          have h012 := mul_nonneg h01 h2
          linarith
        have hsum_nn : 0 ≤ ∑ j : Fin 3, |(w j).re - y j| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc 1 + Real.sqrt (∑ j : Fin 3, (y j - c j) ^ 2)
            ≤ (1 + Real.sqrt 3 * s) + ∑ j : Fin 3, |(w j).re - y j| := by linarith
          _ ≤ (1 + Real.sqrt 3 * s) * (1 + ∑ j : Fin 3, |(w j).re - y j|) := by
              have hmul_nn : 0 ≤ (Real.sqrt 3 * s) * ∑ j : Fin 3, |(w j).re - y j| :=
                mul_nonneg (by positivity) hsum_nn
              linarith
          _ ≤ (1 + Real.sqrt 3 * s) * ∏ j : Fin 3, (1 + |(w j).re - y j|) :=
              mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      have hW_eq : (W y)⁻¹ = (1 + Real.sqrt (∑ j : Fin 3, (y j - c j) ^ 2)) ^ 8 := by
        dsimp only [W, imageWeight]; rw [inv_inv]
      rw [hW_eq, Finset.prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase 8
    calc ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)‖ ^ 2 * (W y)⁻¹
        ≤ (C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) *
            ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 10)⁻¹) *
          ((1 + Real.sqrt 3 * s) ^ 8 * ∏ j : Fin 3, (1 + |(w j).re - y j|) ^ 8) :=
          mul_le_mul hK_sq hWinv (inv_nonneg.mpr (imageWeight_nonneg _ _)) (by positivity)
      _ = C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 *
            ∏ j : Fin 3, (((1 + |(w j).re - y j|) ^ 10)⁻¹ * (1 + |(w j).re - y j|) ^ 8) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 *
            ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 2)⁻¹ := by
          congr 1; refine Finset.prod_congr rfl fun j _ => ?_
          have hpos : (1 + |(w j).re - y j|) ≠ 0 := by positivity
          field_simp [hpos]
  -- Integrate `hK_pt` over `ℝ³`!
  have hprod_int_val :
      Integrable (fun y : Vec3 => ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 2)⁻¹) volume ∧
      ∫ y : Vec3, (∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 2)⁻¹) = 8 := by
    have hcomp : (fun y : Vec3 => ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 2)⁻¹) =
        (fun u : Fin 3 → ℝ => ∏ j : Fin 3, ((1 + |(w j).re - u j|) ^ 2)⁻¹) ∘ vecMeasurableEquivPi 3 := by
      ext y; rfl
    have h1d : ∀ j : Fin 3,
        Integrable (fun t : ℝ => ((1 + |(w j).re - t|) ^ 2)⁻¹) volume ∧
        ∫ t : ℝ, ((1 + |(w j).re - t|) ^ 2)⁻¹ = 2 := fun j =>
      ⟨integrable_and_integral_inv_one_add_abs_sq.1.comp_sub_left (w j).re, by
        rw [MeasureTheory.integral_sub_left_eq_self (fun t => ((1 + |t|) ^ 2)⁻¹)]
        exact integrable_and_integral_inv_one_add_abs_sq.2⟩
    have hmp := measurePreserving_vecMeasurableEquivPi 3
    have hpi_prod : Integrable (fun u : Fin 3 → ℝ => ∏ j : Fin 3, ((1 + |(w j).re - u j|) ^ 2)⁻¹)
        volume :=
      Integrable.fintype_prod fun j => (h1d j).1
    rw [hcomp]
    refine ⟨(hmp.integrable_comp_emb (vecMeasurableEquivPi 3).measurableEmbedding).mpr hpi_prod, ?_⟩
    refine (hmp.integral_comp (vecMeasurableEquivPi 3).measurableEmbedding
      (fun u : Fin 3 → ℝ => ∏ j : Fin 3, ((1 + |(w j).re - u j|) ^ 2)⁻¹)).trans ?_
    rw [integral_fintype_prod_volume_eq_prod (fun j (t : ℝ) => ((1 + |(w j).re - t|) ^ 2)⁻¹)]
    simp_rw [fun j => (h1d j).2]
    norm_num
  let K_sq_W : Vec3 → ℝ := fun y =>
    ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)‖ ^ 2 * (W y)⁻¹
  have hKW_cont : Continuous K_sq_W := by
    have hK_cont : Continuous (fun y : Vec3 => BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)) :=
      continuous_finsetProd _ fun j _ =>
        continuous_kernel1D.comp (continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp (vecToComplex 3).continuous))
    have hW_inv_cont : Continuous (fun y : Vec3 => (W y)⁻¹) := by
      have heq : (fun y : Vec3 => (W y)⁻¹) = fun y => (1 + Real.sqrt (∑ j : Fin 3, (y j - c j) ^ 2)) ^ 8 := by
        ext y; dsimp only [W, imageWeight]; rw [inv_inv]
      rw [heq]
      exact (continuous_const.add (Real.continuous_sqrt.comp
        (continuous_finsetSum _ fun j _ =>
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).pow 2))).pow 8
    exact (hK_cont.norm.pow 2).mul hW_inv_cont
  have hKW_int : Integrable K_sq_W volume :=
    (hprod_int_val.1.const_mul _).mono' hKW_cont.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (imageWeight_nonneg _ _)))]
        exact hK_pt y)
  have hKW_le : ∫ y : Vec3, K_sq_W y ≤
      8 * C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 := by
    calc ∫ y : Vec3, K_sq_W y
        ≤ ∫ y : Vec3, C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 *
            ∏ j : Fin 3, ((1 + |(w j).re - y j|) ^ 2)⁻¹ :=
          integral_mono hKW_int (hprod_int_val.1.const_mul _) hK_pt
      _ = C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 * 8 := by
          rw [integral_const_mul, hprod_int_val.2]
      _ = 8 * C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8 := by
          ring
  -- Cauchy–Schwarz via quadratic discriminant `∀ t : ℝ, 0 ≤ ∫ (t a - b)²`!
  let fa : Vec3 → ℝ := fun y => ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y)‖ * (Real.sqrt (W y))⁻¹
  let fb : Vec3 → ℝ := fun y => Real.sqrt (W y) * ‖ϖi y‖
  have hfa_sq : (fun y => fa y ^ 2) = K_sq_W := by
    ext y; dsimp only [fa, K_sq_W]
    rw [mul_pow, inv_pow, Real.sq_sqrt (imageWeight_nonneg _ _)]
  have hfb_sq : (fun y => fb y ^ 2) = fun y => W y * ‖ϖi y‖ ^ 2 := by
    ext y; dsimp only [fb]
    rw [mul_pow, Real.sq_sqrt (imageWeight_nonneg _ _)]
  have hprod_eq : ∀ y : Vec3, ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y) * ϖi y‖ = fa y * fb y := by
    intro y
    have hWpos : 0 < W y := by dsimp only [W, imageWeight]; positivity
    have hrt_ne : Real.sqrt (W y) ≠ 0 := (Real.sqrt_pos.mpr hWpos).ne'
    rw [norm_mul]; dsimp only [fa, fb]
    field_simp [hrt_ne]
  have hfab_int : Integrable (fun y => fa y * fb y) volume := by
    have hcont : Continuous (fun y => fa y * fb y) := by
      have heq : (fun y => fa y * fb y) = fun y => ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y) * ϖi y‖ :=
        funext fun y => (hprod_eq y).symm
      rw [heq]
      exact ((continuous_finsetProd _ fun j _ =>
        continuous_kernel1D.comp (continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp (vecToComplex 3).continuous))).mul hϖ_cont).norm
    refine (hKW_int.add hWϖ_int).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hfa_nn : 0 ≤ fa y := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hfb_nn : 0 ≤ fb y := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg hfa_nn hfb_nn), ← hfa_sq, ← hfb_sq]
    change fa y * fb y ≤ fa y ^ 2 + fb y ^ 2
    nlinarith [sq_nonneg (fa y - fb y)]
  have hCS : ∫ y : Vec3, fa y * fb y ≤
      Real.sqrt (∫ y : Vec3, K_sq_W y) * Real.sqrt (∫ y : Vec3, W y * ‖ϖi y‖ ^ 2) := by
    set Ia : ℝ := ∫ y : Vec3, K_sq_W y
    set Ib : ℝ := ∫ y : Vec3, W y * ‖ϖi y‖ ^ 2
    set Iab : ℝ := ∫ y : Vec3, fa y * fb y
    have hIa_nn : 0 ≤ Ia := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (imageWeight_nonneg _ _))
    have hIb_nn : 0 ≤ Ib := integral_nonneg fun y => mul_nonneg (imageWeight_nonneg _ _) (sq_nonneg _)
    have hIab_nn : 0 ≤ Iab := integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Ia - 2 * t * Iab + Ib := fun t => by
      have hnn : 0 ≤ ∫ y : Vec3, (t * fa y - fb y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun y : Vec3 => (t * fa y - fb y) ^ 2) =
          fun y => (t ^ 2 * K_sq_W y - 2 * t * (fa y * fb y)) + W y * ‖ϖi y‖ ^ 2 := by
        ext y
        have ha2 : fa y ^ 2 = K_sq_W y := congrFun hfa_sq y
        have hb2 : fb y ^ 2 = W y * ‖ϖi y‖ ^ 2 := congrFun hfb_sq y
        nlinarith
      have hi1 : Integrable (fun y : Vec3 => t ^ 2 * K_sq_W y - 2 * t * (fa y * fb y)) volume :=
        (hKW_int.const_mul (t ^ 2)).sub (hfab_int.const_mul (2 * t))
      rw [hexp, integral_add hi1 hWϖ_int,
        integral_sub (hKW_int.const_mul _) (hfab_int.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hsq : Iab ^ 2 ≤ Ia * Ib := by
      by_cases hIa0 : Ia = 0
      · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * Iab + Ib := fun t => by
          have := hquad t; rw [hIa0, mul_zero, zero_sub] at this; linarith
        by_contra hgt
        push Not at hgt
        rw [hIa0, zero_mul] at hgt
        have hpos : 0 < Iab := by nlinarith
        have := h0 ((Ib + 1) / (2 * Iab))
        have heq : -2 * ((Ib + 1) / (2 * Iab)) * Iab + Ib = -1 := by field_simp [hpos.ne']; ring
        linarith
      · have hIa_pos : 0 < Ia := lt_of_le_of_ne hIa_nn (Ne.symm hIa0)
        have hmin := hquad (Iab / Ia)
        have heq : (Iab / Ia) ^ 2 * Ia - 2 * (Iab / Ia) * Iab + Ib = (Ia * Ib - Iab ^ 2) / Ia := by
          field_simp [hIa_pos.ne']; ring
        rw [heq, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hIab_nn, Real.sqrt_mul hIa_nn] at hrt
  -- Assemble the exact final bound!
  rw [hB.curlExt_reproducing w i]
  calc ‖∫ y : Vec3, BandLimitedTorusField.kernel3D (w - vecToComplex 3 y) * ϖi y‖
      ≤ ∫ y : Vec3, ‖BandLimitedTorusField.kernel3D (w - vecToComplex 3 y) * ϖi y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : Vec3, fa y * fb y := integral_congr_ae (Eventually.of_forall hprod_eq)
    _ ≤ Real.sqrt (∫ y : Vec3, K_sq_W y) * Real.sqrt (∫ y : Vec3, W y * ‖ϖi y‖ ^ 2) := hCS
    _ ≤ Real.sqrt (8 * C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8) *
          Real.sqrt (2 * C_im * (Υ * u'Q)) :=
        mul_le_mul (Real.sqrt_le_sqrt hKW_le) (Real.sqrt_le_sqrt hWϖ_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = A_c * Real.exp (2 * Real.pi * Real.sqrt 3 * s) *
          (1 + Real.sqrt 3 * s) ^ 4 * Real.sqrt (Υ * u'Q) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsq_eq : (8 * C₁ ^ 6 * Real.exp (4 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 8) *
              (2 * C_im * (Υ * u'Q)) =
            (4 * C₁ ^ 3 * Real.exp (2 * Real.pi * Real.sqrt 3 * s) * (1 + Real.sqrt 3 * s) ^ 4) ^ 2 *
              (C_im * (Υ * u'Q)) := by
          have hexp2 : (Real.exp (2 * Real.pi * Real.sqrt 3 * s)) ^ 2 =
              Real.exp (4 * Real.pi * Real.sqrt 3 * s) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [mul_pow, mul_pow, mul_pow, hexp2]; ring
        rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul C_im_pos.le]
        dsimp only [A_c]; ring
    _ ≤ A_c * Real.exp (2 * Real.pi * Real.sqrt 3 * s) *
          (1 + Real.sqrt 3 * s) ^ 10 * Real.sqrt (Υ * u'Q) := by
        have hge1 : 1 ≤ 1 + Real.sqrt 3 * s := by nlinarith [Real.sqrt_nonneg 3]
        have hpow : (1 + Real.sqrt 3 * s) ^ 4 ≤ (1 + Real.sqrt 3 * s) ^ 10 :=
          pow_le_pow_right₀ hge1 (by omega)
        have hAc_nn : 0 ≤ A_c := by dsimp only [A_c]; have := C_im_pos; positivity
        gcongr

end BandLimitedAndPolydisc

/-! ### Section 3: Paper I Theorem 7.3 (`thm:sup`) and `torusPhysField` Specialization -/

section MainNonConcentration

/-- **Paper I, Theorem 7.3 (`thm:sup`) — Full Analytic Non-Concentration Inequality on Cubes**:
There exists an absolute constant `C₁ ≥ 2` such that for every `1 ≤ s ≤ L`, `Υ ≥ 0`, cube center
`c ∈ ℝ³`, and real band-limited torus vector field `B : ℝ³ → ℝ³` with frequencies in `{|κ| < π}`
satisfying `∫_{(0,L)³} w_Q(x) |∇ B(x)|² dx ≤ Υ u'_Q`, every integer
`D ≥ C₁ (1 + s + log(1 + Υ))` satisfies
`‖curl B‖_{L²(openCube c s)} ≤ (34 D⁶ / s) √u'_Q`. -/
theorem paperI_theorem_7_3_nonConcentration :
    ∃ C₁ : ℝ, 2 ≤ C₁ ∧
      ∀ {L s Υ : ℝ} (hs : 1 ≤ s) (hsL : s ≤ L) (hΥ : 0 ≤ Υ)
        (c : Vec3) {B : Vec3 → Vec3} (hB : BandLimitedTorusField L B)
        (hB_mem : MemLp (fun x => vecToComplex 3 (B x)) 2 (volume.restrict (openCubeD c s))),
        let u'_Q : ℝ := ‖divFreeProjCube c (by linarith) (hB_mem.toLp _)‖ ^ 2
        (∫ x in openOriginCube L,
            torusWeight L (fun j => x j) (fun j => c j - s / 2) s *
              ∑ α : Fin 3, ∑ i : Fin 3, (fderiv ℝ (fun y => B y i) x (stdBasis α)) ^ 2 ≤
          Υ * u'_Q) →
        ∀ D : ℕ, C₁ * (1 + s + Real.log (1 + Υ)) ≤ (D : ℝ) →
          Real.sqrt (∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2) ≤
            (34 * (D : ℝ) ^ 6 / s) * Real.sqrt u'_Q := by
  obtain ⟨A_c, hAc_pos, hsup_bd⟩ := exists_polydisc_sup_bound
  have hA0_pos : 0 < 144 * Real.sqrt 6 / Real.pi * A_c := by positivity
  obtain ⟨C₁, hC₁_ge2, hDcond_all⟩ := exists_nonConc_C1 hA0_pos
  refine ⟨C₁, hC₁_ge2, ?_⟩
  intro L s Υ hs hsL hΥ c B hB hB_mem u'_Q hgrad D hD_ge
  have hs_pos : 0 < s := by linarith
  have hu_nn : 0 ≤ u'_Q := sq_nonneg _
  have hD_ge2 : 2 ≤ D := by
    have hlog_nn : 0 ≤ Real.log (1 + Υ) := Real.log_nonneg (by linarith)
    have hreal : (2 : ℝ) ≤ (D : ℝ) := by nlinarith
    exact_mod_cast hreal
  -- Step (ii) polydisc supremum bound on `closedPolydisc3 (vecToComplex 3 c) s`.
  set M : ℝ := A_c * Real.exp (2 * Real.pi * Real.sqrt 3 * s) *
    (1 + Real.sqrt 3 * s) ^ 10 * Real.sqrt (Υ * u'_Q)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hM_bd : ∀ (w : Vec3C), w ∈ closedPolydisc3 (vecToComplex 3 c) s → ∀ i : Fin 3,
      ‖hB.curlExt w i‖ ≤ M := hsup_bd hs hsL hΥ hu_nn c hB hgrad
  -- Case 1: `u'_Q = 0` ⇒ `M = 0` ⇒ `curlSmooth B = 0` everywhere on `openCube c s`!
  by_cases hu0 : u'_Q = 0
  · have hM0 : M = 0 := by simp [M, hu0]
    have hzero : ∀ x ∈ openCube c s, curlSmooth (fun y => vecToComplex 3 (B y)) x = 0 := fun x hx => by
      have hw : vecToComplex 3 x ∈ closedPolydisc3 (vecToComplex 3 c) s := fun j => by
        rw [Metric.mem_closedBall, Complex.dist_eq, vecToComplex_apply, vecToComplex_apply,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hj := hx j
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      ext i
      rw [← hB.curlExt_real x]
      have h0 : ‖hB.curlExt (vecToComplex 3 x) i‖ ≤ 0 := hM0 ▸ hM_bd _ hw i
      exact norm_le_zero_iff.mp h0
    have hint0 : ∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2 = 0 := by
      calc ∫ x in openCube c s, ‖curlSmooth (fun y => vecToComplex 3 (B y)) x‖ ^ 2
          = ∫ _x in openCube c s, (0 : ℝ) :=
            setIntegral_congr_fun (measurableSet_openCube c s) fun x hx => by rw [hzero x hx]; simp
        _ = 0 := integral_zero _ _
    rw [hint0, Real.sqrt_zero, hu0, Real.sqrt_zero, mul_zero]
  -- Case 2: `0 < u'_Q`! Run Steps (iii)–(v) cleanly.
  have hu_pos : 0 < u'_Q := lt_of_le_of_ne hu_nn (Ne.symm hu0)
  have hDcond := hDcond_all s Υ hs hΥ D hD_ge
  let ϖ : Vec3 → Vec3C := curlSmooth (fun y => vecToComplex 3 (B y))
  -- Apply Lemma 7.2 (`paperI_reflection_and_L6_cube`) on `openCube c s`!
  obtain ⟨_, _, a', _, _, _, _, _, ha'_u', hqInv_eq, hgap, _, _⟩ :=
    paperI_reflection_and_L6_cube c hs_pos (hB.contDiff_real.of_le (by simp))
  have ha'_eq_u' : ∫ x in openCube c s, ‖a' x‖ ^ 2 = u'_Q := ha'_u' hB_mem
  rw [ha'_eq_u'] at hqInv_eq hgap
  -- Step (iii): Degree-`≤ D - 1` real polynomial approximation `P i` for each `i : Fin 3`!
  let P : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i =>
    mvPolyRe (polydiscTaylorPoly (fun w => hB.curlExt w i) (vecToComplex 3 c) s D)
  have hP_deg : ∀ (i j : Fin 3), (P i).degreeOf j ≤ D - 1 := fun i j =>
    (mvPolyRe_degreeOf_le _ j).trans
      (polydiscTaylorPoly_degreeOf_le (fun w => hB.curlExt w i) (vecToComplex 3 c) s D j)
  have hP_approx : ∀ (i : Fin 3) {x : Vec3}, x ∈ openCube c s →
      ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ≤ 6 * ((D : ℝ) + 2) ^ 2 * ((2 : ℝ) ^ D)⁻¹ * M := by
    intro i x hx
    have hreal_diff : ϖ x i - (evalPoly3 (P i) x : ℂ) =
        (((hB.curlExt (vecToComplex 3 x) i).re - evalPoly3 (P i) x : ℝ) : ℂ) := by
      have hre : ϖ x i = ((ϖ x i).re : ℂ) :=
        (Complex.re_add_im (ϖ x i)).symm.trans (by rw [hB.curlSmooth_im_eq_zero x i]; simp)
      rw [hre]; dsimp only [ϖ]; rw [← hB.curlExt_real x]; push_cast; rfl
    rw [hreal_diff, Complex.norm_real, Real.norm_eq_abs]
    have h1 := polydisc_taylor_approx_openCube_re D hs_pos hM_nn
      (hB.curlExt_continuous i).continuousOn
      (fun z hz => hM_bd z hz i)
      (fun z1 _ z2 _ => (hB.curlExt_differentiable_0 i z1 z2).differentiableOn)
      (fun z0 _ z2 _ => (hB.curlExt_differentiable_1 i z0 z2).differentiableOn)
      (fun z0 _ z1 _ => (hB.curlExt_differentiable_2 i z0 z1).differentiableOn)
      hx
    exact h1
  -- Compactness + `MemLp` of `ϖ i` and `evalPoly3 (P i)` on `openCube c s`.
  have hclQ : IsCompact (closure (openCube c s)) :=
    (isCompact_closedBox _ _).of_isClosed_subset isClosed_closure
      (closure_minimal (openBox_subset_closedBox _ _) (isClosed_closedBox _ _))
  have hfinQ : IsFiniteMeasure (volume.restrict (openCube c s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_openCube_lt_top c s⟩
  have hϖ_mem : ∀ i : Fin 3, MemLp (fun x => ϖ x i) 2 (volume.restrict (openCube c s)) := fun i => by
    have hcont : Continuous (fun x => ϖ x i) := by
      have heq : (fun x => ϖ x i) = fun x => hB.curlExt (vecToComplex 3 x) i :=
        funext fun x => (hB.curlExt_real x).symm ▸ rfl
      rw [heq]; exact (hB.curlExt_continuous i).comp (vecToComplex 3).continuous
    obtain ⟨K, hK⟩ := hclQ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable K
      (ae_restrict_of_forall_mem (measurableSet_openCube c s) fun x hx => hK x (subset_closure hx))
  have hP_cont : ∀ i : Fin 3, Continuous (evalPoly3 (P i)) := fun i =>
    (contDiff_evalPoly3 (P i)).continuous
  have hP_mem : ∀ i : Fin 3, MemLp (fun x => (evalPoly3 (P i) x : ℂ)) 2 (volume.restrict (openCube c s)) := fun i => by
    have hcont : Continuous (fun x => (evalPoly3 (P i) x : ℂ)) :=
      Complex.continuous_ofReal.comp (hP_cont i)
    obtain ⟨K, hK⟩ := hclQ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable K
      (ae_restrict_of_forall_mem (measurableSet_openCube c s) fun x hx => hK x (subset_closure hx))
  -- Define `ϖ_norm`, `P_norm`, `eps` matching `NonConcentrationAlg.nonConc_step_v_assembly`!
  set ϖ_norm : ℝ := Real.sqrt (∫ x in openCube c s, ‖ϖ x‖ ^ 2)
  set P_norm : ℝ := Real.sqrt (∑ i : Fin 3, ∫ x in openCube c s, (evalPoly3 (P i) x) ^ 2)
  set eps : ℝ := Real.sqrt (∑ i : Fin 3, ∫ x in openCube c s, ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ^ 2)
  -- Check `eps ≤ 6 √3 (D + 2)² s^(3/2) 2^(-D) M`!
  have heps_le : eps ≤ 6 * Real.sqrt 3 * ((D : ℝ) + 2) ^ 2 * s ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ D)⁻¹ * M := by
    let B_pt : ℝ := 6 * ((D : ℝ) + 2) ^ 2 * ((2 : ℝ) ^ D)⁻¹ * M
    have hB_nn : 0 ≤ B_pt := by dsimp only [B_pt]; positivity
    have hterm : ∀ i : Fin 3,
        ∫ x in openCube c s, ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ^ 2 ≤ s ^ 3 * B_pt ^ 2 := fun i => by
      calc ∫ x in openCube c s, ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ^ 2
          ≤ ∫ _x in openCube c s, B_pt ^ 2 :=
            setIntegral_mono_on ((hϖ_mem i).sub (hP_mem i)).norm.integrable_sq
              (integrableOn_const (hs := (volume_openCube_lt_top c s).ne))
              (measurableSet_openCube c s) fun x hx =>
                pow_le_pow_left₀ (norm_nonneg _) (hP_approx i hx) 2
        _ = s ^ 3 * B_pt ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_openCube c hs_pos.le,
              ENNReal.toReal_ofReal (pow_nonneg hs_pos.le 3)]
    have hsum_le : ∑ i : Fin 3, ∫ x in openCube c s, ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ^ 2 ≤
        (Real.sqrt 3 * s ^ (3 / 2 : ℝ) * B_pt) ^ 2 := by
      calc ∑ i : Fin 3, ∫ x in openCube c s, ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ^ 2
          ≤ ∑ _i : Fin 3, s ^ 3 * B_pt ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = 3 * s ^ 3 * B_pt ^ 2 := by simp; ring
        _ = (Real.sqrt 3 * s ^ (3 / 2 : ℝ) * B_pt) ^ 2 := by
            symm
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (s ^ (3 / 2 : ℝ)) 2,
              ← Real.rpow_mul hs_pos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
              Real.rpow_natCast]
    have hrt := Real.sqrt_le_sqrt hsum_le
    rw [Real.sqrt_sq (by positivity)] at hrt
    refine hrt.trans_eq ?_; dsimp only [B_pt]; ring
  -- Check `ϖ_norm - eps ≤ P_norm` via `L²(Q; ℂ³)` triangle inequality!
  have htri : ϖ_norm - eps ≤ P_norm := by
    let P_vec : Vec3 → Vec3C := fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i => (evalPoly3 (P i) x : ℂ)
    have hϖ_v : MemLp ϖ 2 (volume.restrict (openCube c s)) := by
      have hcont : Continuous ϖ := by
        have heq : ϖ = fun x => hB.curlExt (vecToComplex 3 x) := funext fun x => (hB.curlExt_real x).symm
        rw [heq]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
          (continuous_pi fun i => (hB.curlExt_continuous i).comp (vecToComplex 3).continuous)
      obtain ⟨K, hK⟩ := hclQ.exists_bound_of_continuousOn hcont.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable K
        (ae_restrict_of_forall_mem (measurableSet_openCube c s) fun x hx => hK x (subset_closure hx))
    have hP_v : MemLp P_vec 2 (volume.restrict (openCube c s)) := by
      have hcont : Continuous P_vec :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
          (continuous_pi fun i => Complex.continuous_ofReal.comp (hP_cont i))
      obtain ⟨K, hK⟩ := hclQ.exists_bound_of_continuousOn hcont.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable K
        (ae_restrict_of_forall_mem (measurableSet_openCube c s) fun x hx => hK x (subset_closure hx))
    let fLp := hϖ_v.toLp ϖ
    let gLp := hP_v.toLp P_vec
    have hnorm_lp : ∀ {F : Vec3 → Vec3C} (hF : MemLp F 2 (volume.restrict (openCube c s))),
        ‖hF.toLp F‖ = Real.sqrt (∫ x in openCube c s, ‖F x‖ ^ 2) := fun {F} hF => by
      have hsq : ‖hF.toLp F‖ ^ 2 = ∫ x in openCube c s, ‖F x‖ ^ 2 := by
        have h1 : ‖hF.toLp F‖ ^ 2 = (⟪hF.toLp F, hF.toLp F⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) (hF.toLp F)).symm
        rw [h1, L2.inner_def]
        change Complex.reCLM (∫ a in openCube c s, ⟪(hF.toLp F : Vec3 → Vec3C) a, (hF.toLp F : Vec3 → Vec3C) a⟫_ℂ) = _
        rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        filter_upwards [hF.coeFn_toLp] with x hx
        rw [hx]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (F x)
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hf_eq : ‖fLp‖ = ϖ_norm := hnorm_lp hϖ_v
    have hg_eq : ‖gLp‖ = P_norm := by
      rw [hnorm_lp hP_v]
      congr 1
      have hpt : (fun x => ‖P_vec x‖ ^ 2) = fun x => ∑ i : Fin 3, (evalPoly3 (P i) x) ^ 2 := by
        ext x; rw [norm_sq_vecC]
        refine Finset.sum_congr rfl fun i _ => by
          simp [P_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hiP : ∀ i : Fin 3, Integrable (fun x => (evalPoly3 (P i) x) ^ 2)
          (volume.restrict (openCube c s)) := fun i =>
        (((hP_cont i).pow 2).continuousOn.integrableOn_compact hclQ).mono_set subset_closure
      rw [hpt, integral_finsetSum Finset.univ fun i _ => hiP i]
    have hdiff_eq : ‖fLp - gLp‖ = eps := by
      have hdiff_mem : MemLp (fun x => ϖ x - P_vec x) 2 (volume.restrict (openCube c s)) := hϖ_v.sub hP_v
      have hsub_eq : fLp - gLp = hdiff_mem.toLp (fun x => ϖ x - P_vec x) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub fLp gLp, hϖ_v.coeFn_toLp, hP_v.coeFn_toLp,
          hdiff_mem.coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
      rw [hsub_eq, hnorm_lp hdiff_mem]
      congr 1
      have hpt : (fun x => ‖ϖ x - P_vec x‖ ^ 2) = fun x => ∑ i : Fin 3, ‖ϖ x i - (evalPoly3 (P i) x : ℂ)‖ ^ 2 := by
        ext x; rw [norm_sq_vecC]
        refine Finset.sum_congr rfl fun i _ => by simp [P_vec, PiLp.sub_apply]
      rw [hpt]
      exact integral_finsetSum Finset.univ fun i _ =>
        ((hϖ_mem i).sub (hP_mem i)).norm.integrable_sq
    have hnorm_tri := norm_sub_le fLp gLp
    have htri' : ‖fLp‖ - ‖fLp - gLp‖ ≤ ‖gLp‖ := by
      have := norm_add_le (fLp - gLp) gLp
      rw [sub_add_cancel] at this; linarith
    linarith [hf_eq, hg_eq, hdiff_eq, htri']
  -- Step (iv): Apply `nonConc_step_iv_H_variational` + `qInvCube_cauchy_schwarz_dirichlet` + `qInvCube_sub_sqrt_le`!
  have hH_each : ∀ i : Fin 3,
      (s / nonConcGamman (D - 1)) ^ 2 * ∫ x in openCube c s, (evalPoly3 (P i) x) ^ 2 ≤
        qInvCube c s i (fun x => (evalPoly3 (P i) x : ℂ)) := fun i => by
    let δ : ℝ := s / (8 * nonConcDn (D - 1) ^ 2)
    have hδ_pos : 0 < δ := by dsimp only [δ]; unfold nonConcDn; positivity
    let w : Vec3 → ℝ := fun x => dirichletCutoff c s i δ x * evalPoly3 (P i) x
    have hw_cd : ContDiff ℝ 1 w :=
      (dirichletCutoff_contDiff c s i δ).mul ((contDiff_evalPoly3 (P i)).of_le (by simp))
    have hw_van : ∀ j : Fin 3, j ≠ i → ∀ x : Vec3,
        (x j = c j - s / 2 ∨ x j = c j + s / 2) → w x = 0 := fun j hji x hx => by
      dsimp only [w]
      rw [(dirichletCutoff_vanishes_on_dirichlet_faces c hδ_pos i j hji (hx.imp le_of_eq ge_of_eq)).1, zero_mul]
    exact nonConc_step_iv_H_variational (P i) (hP_deg i) c hs_pos i (qInvCube_nonneg c hs_pos i _)
      (qInvCube_cauchy_schwarz_dirichlet c hs_pos i (hP_mem i) hw_cd hw_van)
  have hH_sum : (s / nonConcGamman (D - 1)) * P_norm ≤
      Real.sqrt (∑ i : Fin 3, qInvCube c s i (fun x => (evalPoly3 (P i) x : ℂ))) := by
    have hsum : (s / nonConcGamman (D - 1)) ^ 2 *
          (∑ i : Fin 3, ∫ x in openCube c s, (evalPoly3 (P i) x) ^ 2) ≤
        ∑ i : Fin 3, qInvCube c s i (fun x => (evalPoly3 (P i) x : ℂ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hH_each i
    have hrt := Real.sqrt_le_sqrt hsum
    have hγ_pos := nonConcGamman_pos (D - 1)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    exact hrt
  have hq_tri := qInvCube_sub_sqrt_le c hs_pos hϖ_mem hP_mem
  rw [hqInv_eq] at hq_tri
  have hH : s / nonConcGamman (D - 1) * P_norm - s / (Real.sqrt 2 * Real.pi) * eps ≤ Real.sqrt u'_Q := by
    linarith
  -- Step (v): Apply `NonConcentrationAlg.nonConc_step_v_assembly`!
  have hu_le : u'_Q ≤ s ^ 2 / (2 * Real.pi ^ 2) * ϖ_norm ^ 2 := by
    have hnn : 0 ≤ ∫ x in openCube c s, ‖ϖ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rwa [Real.sq_sqrt hnn]
  exact nonConc_step_v_assembly hs_pos hD_ge2 hAc_pos hΥ hu_pos (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hDcond hu_le heps_le htri hH

/-! #### Concrete Constructor for `FiniteModeModel.torusPhysField` -/

/-- Real-valued physical torus magnetic field `B_q : Vec3 → Vec3` extracted from
`FiniteModeModel.torusPhysField L τ q`. -/
def torusPhysFieldReal (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => (torusPhysField L τ q x i).re

@[simp] lemma torusPhysFieldReal_apply (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (i : Fin 3) :
    torusPhysFieldReal L τ q x i = (torusPhysField L τ q x i).re := rfl

lemma vecToComplex_torusPhysFieldReal (L : ℕ) (τ : Vec3) (q : SincIdx L → ℝ) (x : Vec3) (i : Fin 3) :
    vecToComplex 3 (torusPhysFieldReal L τ q x) i = torusPhysField L τ q x i := by
  rw [vecToComplex_apply, torusPhysFieldReal_apply]
  have him := torusPhysField_im_eq_zero L τ q x i
  exact (Complex.re_add_im _).symm.trans (by rw [him]; simp) |>.symm

/-- `torusPhysFieldReal L τ q` is a `BandLimitedTorusField (L : ℝ)` for every `0 < L`. -/
def bandLimitedTorusField_of_torusPhysField {L : ℕ} (hL : 0 < L) (τ : Vec3) (q : SincIdx L → ℝ) :
    BandLimitedTorusField (L : ℝ) (torusPhysFieldReal L τ q) where
  freqs := (cubicModes L).filter fun m => m ∈ torusBallModes L
  coeff := fun m =>
    if hm : m ∈ cubicModes L then
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun i =>
        (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑ a : Fin 3, ((transverseProjMat (torusLatticeWaveVec L m) i a : ℝ) : ℂ) *
            sincToModeVec L τ q (⟨m, hm⟩, a)
    else 0
  freq_lt_pi := fun m hm =>
    norm_torusLatticeWaveVec_lt_pi_of_ball hL (Finset.mem_filter.mp hm).2
  repr := fun x => by
    ext i
    rw [vecToComplex_torusPhysFieldReal]
    unfold torusPhysField
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_filter]
    rw [← Finset.sum_coe_sort (cubicModes L)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hb : k.1 ∈ torusBallModes L
    · simp only [hb, k.2, ↓reduceDIte, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        WithLp.equiv_symm_apply, torusPlaneWave, torusLatticeWaveVec]
      ring
    · simp [hb]

/-- Exact derivative norm square matching `FiniteModeModel.torusPhysFieldGrad`:
`(∂_α (torusPhysFieldReal L τ q)_i x)² = ‖torusPhysFieldGrad L τ q x α i‖²`. -/
lemma torusPhysFieldReal_fderiv_sq_eq {L : ℕ} (hL : 0 < L) (τ : Vec3) (q : SincIdx L → ℝ)
    (x : Vec3) (α i : Fin 3) :
    (fderiv ℝ (fun y => torusPhysFieldReal L τ q y i) x (stdBasis α)) ^ 2 =
      ‖torusPhysFieldGrad L τ q x α i‖ ^ 2 := by
  have hB := bandLimitedTorusField_of_torusPhysField hL τ q
  have hcd : ContDiff ℝ 1 (fun y => torusPhysFieldReal L τ q y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hB.contDiff_real.of_le (by simp))
  have hline : HasDerivAt (fun t : ℝ => x + t • stdBasis α) (stdBasis α) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis α)).const_add x
  have hd1 : HasDerivAt (fun t : ℝ => torusPhysFieldReal L τ q (x + t • stdBasis α) i)
      (fderiv ℝ (fun y => torusPhysFieldReal L τ q y i) x (stdBasis α)) 0 := by
    have hfd : HasFDerivAt (fun y => torusPhysFieldReal L τ q y i)
        (fderiv ℝ (fun y => torusPhysFieldReal L τ q y i) x) (x + (0 : ℝ) • stdBasis α) := by
      simpa using (hcd.differentiable (by norm_num) x).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  have hd2 : HasDerivAt (fun t : ℝ => torusPhysFieldReal L τ q (x + t • stdBasis α) i)
      (torusPhysFieldGrad L τ q x α i).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_torusPhysField L τ q x α i)
  rw [hd1.unique hd2]
  have him := torusPhysFieldGrad_im_eq_zero L τ q x α i
  have hre_eq : torusPhysFieldGrad L τ q x α i = ((torusPhysFieldGrad L τ q x α i).re : ℂ) :=
    (Complex.re_add_im _).symm.trans (by rw [him]; simp)
  conv_rhs => rw [hre_eq]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end MainNonConcentration

end PauliFierzUV.PaperI.NeumannLower
