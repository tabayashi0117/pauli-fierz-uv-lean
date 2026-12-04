import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Heat Kernel and Positive Yukawa Resolvent Kernel on `ℝ^d`

For any dimension `d : ℕ`, kinetic coefficient `c > 0`, and spectral shift `lam > 0`, we define:
1. The Gaussian heat kernel `heatKernel d c t x = (2π c t)^{-d/2} exp(-‖x‖² / (2 c t))` (`t > 0`),
   proving positivity, `L¹`-normalization `∫ heatKernel d c t = 1`, and its exact physics Fourier
   transform `physFourierInt (heatKernel d c t) k = exp(-(c/2) ‖k‖² t)`.
2. The Yukawa resolvent kernel `yukawaKernel d c lam x = ∫₀^∞ e^{-lam t} heatKernel d c t x dt`
   for `(-½ c Δ + lam)⁻¹`, proving nonnegativity (`> 0` for `x ≠ 0`), integrability with exact
   `L¹` norm `lam⁻¹`, exact physics Fourier transform `((c/2) ‖k‖² + lam)⁻¹`, `L²` boundedness
   by `lam⁻¹` via Young's inequality, and positivity preservation of the convolution operator.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped FourierTransform InnerProductSpace ENNReal

namespace PauliFierzUV.Foundations.Analysis.Sobolev

open PauliFierzUV.Foundations.Analysis.Fourier

/-! ### 1. Gaussian Heat Kernel `p_t(x)` -/

/-- Gaussian heat kernel `(2π c t)^{-d/2} exp(-‖x‖² / (2 c t))` on `Vec d` (`c, t > 0`). -/
def heatKernel (d : ℕ) (c t : ℝ) (x : Vec d) : ℝ :=
  (2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * c * t))

lemma heatKernel_pos {d : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : Vec d) :
    0 < heatKernel d c t x := by
  unfold heatKernel
  have h1 : 0 < 2 * Real.pi * c * t := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.exp_pos _)

lemma heatKernel_nonneg {d : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x : Vec d) :
    0 ≤ heatKernel d c t x :=
  (heatKernel_pos hc ht x).le

lemma continuous_heatKernel {d : ℕ} (c t : ℝ) : Continuous (heatKernel d c t) := by
  unfold heatKernel
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _))

lemma integrable_heatKernel {d : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Integrable (heatKernel d c t) volume := by
  have hb : (0 : ℝ) < ((2 * c * t)⁻¹ : ℝ) := by positivity
  have hgauss : Integrable (fun x : Vec d => Real.exp (-(2 * c * t)⁻¹ * ‖x‖ ^ 2)) volume := by
    have hc_int := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Vec d) (b := ((2 * c * t)⁻¹ : ℂ)) (by simpa using hb) 0 0
    have hnorm := hc_int.norm
    refine hnorm.congr (Eventually.of_forall fun x => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have heq : heatKernel d c t = fun x =>
      (2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * c * t)⁻¹ * ‖x‖ ^ 2) := by
    ext x; unfold heatKernel; congr 2; ring
  rw [heq]
  exact hgauss.const_mul _

lemma integral_heatKernel {d : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ∫ x : Vec d, heatKernel d c t x = 1 := by
  have h2ct : 0 < 2 * c * t := by positivity
  have h2pct : 0 < 2 * Real.pi * c * t := by positivity
  have heq : heatKernel d c t = fun x =>
      (2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * c * t)⁻¹ * ‖x‖ ^ 2) := by
    ext x; unfold heatKernel; congr 2; ring
  rw [heq, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec d) (inv_pos.mpr h2ct),
    finrank_euclideanSpace_fin, div_inv_eq_mul]
  have hmul : Real.pi * (2 * c * t) = 2 * Real.pi * c * t := by ring
  rw [hmul, ← Real.rpow_add h2pct]
  have h0 : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
  rw [h0, Real.rpow_zero]

lemma physFourierInt_heatKernel {d : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (k : Vec d) :
    physFourierInt (fun x => (heatKernel d c t x : ℂ)) k =
      Complex.exp (-((c / 2 * ‖k‖ ^ 2 * t : ℝ) : ℂ)) := by
  have h2ct : 0 < 2 * c * t := by positivity
  have h2pct : 0 < 2 * Real.pi * c * t := by positivity
  rw [physFourierInt_eq_fourierIntegral]
  have hrew : (fun x : Vec d => (heatKernel d c t x : ℂ)) =
      (((2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        fun x : Vec d => Complex.exp (-((2 * c * t)⁻¹ : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    simp only [heatKernel, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hrew, Real.fourier_eq]
  simp_rw [Pi.smul_apply, smul_comm (𝐞 _), integral_smul, ← Real.fourier_eq, smul_eq_mul]
  have hf := fourier_gaussian_innerProductSpace (V := Vec d) (b := ((2 * c * t)⁻¹ : ℂ))
    (by simpa using inv_pos.mpr h2ct) ((2 * Real.pi)⁻¹ • k)
  rw [hf, finrank_euclideanSpace_fin, ← mul_assoc]
  have hpref : (((2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / ((2 * c * t)⁻¹ : ℂ)) ^ ((d : ℂ) / 2) = 1 := by
    have hdiv : (Real.pi : ℂ) / ((2 * c * t)⁻¹ : ℂ) = ((2 * Real.pi * c * t : ℝ) : ℂ) := by
      push_cast; field_simp [h2ct.ne']
    rw [hdiv, show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h2pct.le, ← Complex.ofReal_mul]
    have h1 : (2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) * (2 * Real.pi * c * t) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pct]
      have h0 : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero]
    rw [h1, Complex.ofReal_one]
  rw [hpref, one_mul]
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), Complex.ofReal_mul, mul_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-! ### 2. Positive Yukawa Resolvent Kernel `G_λ(x)` -/

/-- Yukawa resolvent kernel `G_λ(x) = ∫₀^∞ e^{-λ t} p_t(x) dt` for `(-½ c Δ + λ)⁻¹` on `ℝ^d`. -/
def yukawaKernel (d : ℕ) (c lam : ℝ) (x : Vec d) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * heatKernel d c t x

lemma yukawaKernel_nonneg {d : ℕ} {c : ℝ} (hc : 0 < c) (lam : ℝ) (x : Vec d) :
    0 ≤ yukawaKernel d c lam x := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg hc ht x)

private lemma integral_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  have hc := integral_exp_mul_complex_Ioi (a := ((-a : ℝ) : ℂ)) (by simpa using ha) 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg,
    neg_div_neg_eq, one_div] at hc
  have hre := congrArg Complex.re hc
  have hL : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((a : ℂ)) * (t : ℂ))).re =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) := by
    have h1 := Complex.reCLM.integral_comp_comm
      (integrableOn_exp_mul_complex_Ioi (a := -((a : ℂ))) (by simpa using ha) 0)
    rw [Complex.reCLM_apply] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hR : (((a : ℂ))⁻¹).re = a⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hL, hR] at hre
  exact hre

/-- Joint integrability of `(t, x) ↦ e^{-λ t} p_t(x)` on `(0, ∞) × ℝ^d`. -/
lemma integrable_exp_mul_heatKernel_prod {d : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Integrable (fun p : ℝ × Vec d => Real.exp (-lam * p.1) * heatKernel d c p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Vec d))) := by
  have hcont : ContinuousOn (fun p : ℝ × Vec d => Real.exp (-lam * p.1) * heatKernel d c p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul ?_
    unfold heatKernel
    have hpos_on : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec d)), 2 * Real.pi * c * p.1 ≠ 0 := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have ht' : 0 < t := ht
      exact (by positivity : 0 < 2 * Real.pi * c * t).ne'
    have h2ct_on : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Vec d)), 2 * c * p.1 ≠ 0 := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have ht' : 0 < t := ht
      exact (by positivity : 0 < 2 * c * t).ne'
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuous_const.mul continuous_fst).continuousOn).rpow_const fun p hp => Or.inl (hpos_on p hp)
    · refine Real.continuous_exp.comp_continuousOn ?_
      exact (((continuous_norm.comp continuous_snd).pow 2).neg.continuousOn).div
        (continuous_const.mul continuous_fst).continuousOn h2ct_on
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × Vec d => Real.exp (-lam * p.1) * heatKernel d c p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Vec d))) := by
    have hprod_res : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Vec d)) =
        (volume.prod (volume : Measure (Vec d))).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure (Vec d)))]
      rw [Measure.prod_restrict]
    rw [hprod_res]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integrable_heatKernel hc ht).const_mul _
  · have heq : (fun t : ℝ => ∫ x : Vec d, ‖Real.exp (-lam * t) * heatKernel d c t x‖) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t : ℝ => Real.exp (-lam * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : ∀ x : Vec d, ‖Real.exp (-lam * t) * heatKernel d c t x‖ =
          Real.exp (-lam * t) * heatKernel d c t x := fun x =>
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg hc ht x))
      simp_rw [hnn]
      rw [integral_const_mul, integral_heatKernel hc ht, mul_one]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).congr_fun_ae heq.symm

lemma integrable_yukawaKernel {d : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Integrable (yukawaKernel d c lam) volume :=
  (integrable_exp_mul_heatKernel_prod hc hlam).integral_prod_right

lemma integral_yukawaKernel {d : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∫ x : Vec d, yukawaKernel d c lam x = lam⁻¹ := by
  unfold yukawaKernel
  rw [← integral_integral_swap (integrable_exp_mul_heatKernel_prod hc hlam)]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ x : Vec d, Real.exp (-lam * t) * heatKernel d c t x = Real.exp (-lam * t) := fun t ht => by
    rw [integral_const_mul, integral_heatKernel hc ht, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  exact integral_exp_neg_mul_Ioi_zero hlam

/-- Strict positivity `0 < yukawaKernel d c lam x` for every `x ≠ 0`. -/
lemma yukawaKernel_pos_of_ne_zero {d : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {x : Vec d} (hx : x ≠ 0) :
    0 < yukawaKernel d c lam x := by
  unfold yukawaKernel
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
  have hbd_int : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * heatKernel d c t x) (Set.Ioi 0) volume := by
    -- On `t > 0`, `t^{-d/2} exp(-‖x‖²/(2 c t))` is bounded (at `t → 0+`, `u^n e^{-u} ≤ C`!)
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-lam * t) * heatKernel d c t x) (Set.Ioi 0) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      unfold heatKernel
      refine ContinuousOn.mul ?_ ?_
      · exact ((continuous_const.mul continuous_id).continuousOn).rpow_const fun t ht =>
          Or.inl (by have ht' : 0 < t := ht; positivity : 0 < 2 * Real.pi * c * t).ne'
      · exact Real.continuous_exp.comp_continuousOn
          (continuous_const.continuousOn.div (continuous_const.mul continuous_id).continuousOn
            fun t ht => (by have ht' : 0 < t := ht; positivity : 0 < 2 * c * t).ne')
    -- Bound on `(0, 1]` by compactness of the continuous extension to `[0, 1]` (or directly `u^{d/2} e^{-u} ≤ (d)!`):
    have hpow_le : ∀ u : ℝ, 0 ≤ u → u ^ d ≤ (d.factorial : ℝ) * Real.exp u := fun u hu => by
      have h := Real.pow_div_factorial_le_exp u hu d
      have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      rwa [div_le_iff₀ hfac, mul_comm] at h
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    let M : ℝ := ((Real.pi * ‖x‖ ^ 2) ^ (-(d : ℝ) / 2)) * Real.sqrt (d.factorial : ℝ)
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul M).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg hc ht x))]
    have hu_pos : 0 < ‖x‖ ^ 2 / (2 * c * t) := by positivity
    have hsqrt_bound : (‖x‖ ^ 2 / (2 * c * t)) ^ ((d : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (2 * c * t))) ≤
        Real.sqrt (d.factorial : ℝ) := by
      have hsq_le : ((‖x‖ ^ 2 / (2 * c * t)) ^ ((d : ℝ) / 2)) ^ 2 ≤
          (d.factorial : ℝ) * Real.exp (2 * (‖x‖ ^ 2 / (2 * c * t))) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le]
        have h2 : (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) := by push_cast; ring
        rw [h2, Real.rpow_natCast]
        have hstep := hpow_le (‖x‖ ^ 2 / (2 * c * t)) hu_pos.le
        have hexp_le : Real.exp (‖x‖ ^ 2 / (2 * c * t)) ≤ Real.exp (2 * (‖x‖ ^ 2 / (2 * c * t))) :=
          Real.exp_le_exp.mpr (by linarith)
        exact hstep.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have h1 : (‖x‖ ^ 2 / (2 * c * t)) ^ ((d : ℝ) / 2) ≤
          Real.sqrt (d.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / (2 * c * t)) := by
        have hr_sq : (Real.sqrt (d.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / (2 * c * t))) ^ 2 =
            (d.factorial : ℝ) * Real.exp (2 * (‖x‖ ^ 2 / (2 * c * t))) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          rfl
        have hnn1 : 0 ≤ (‖x‖ ^ 2 / (2 * c * t)) ^ ((d : ℝ) / 2) := by positivity
        have hnn2 : 0 ≤ Real.sqrt (d.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / (2 * c * t)) := by positivity
        nlinarith
      calc (‖x‖ ^ 2 / (2 * c * t)) ^ ((d : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (2 * c * t)))
          ≤ (Real.sqrt (d.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / (2 * c * t))) *
              Real.exp (-(‖x‖ ^ 2 / (2 * c * t))) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.sqrt (d.factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hheat_le : heatKernel d c t x ≤ M := by
      unfold heatKernel
      have hsplit : (2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) =
          (Real.pi * ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) * (‖x‖ ^ 2 / (2 * c * t)) ^ ((d : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp [hx_pos.ne', (by positivity : 0 < 2 * c * t).ne', Real.pi_ne_zero]
      rw [hsplit, mul_assoc, show -‖x‖ ^ 2 / (2 * c * t) = -(‖x‖ ^ 2 / (2 * c * t)) from neg_div _ _]
      exact mul_le_mul_of_nonneg_left hsqrt_bound (Real.rpow_nonneg (by positivity) _)
    calc Real.exp (-lam * t) * heatKernel d c t x
        ≤ Real.exp (-lam * t) * M := mul_le_mul_of_nonneg_left hheat_le (Real.exp_pos _).le
      _ = M * Real.exp (-lam * t) := mul_comm _ _
  -- Lower bound by the integral over `[1, 2]` where the integrand is strictly positive and continuous
  have hmono : ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-lam * t) * heatKernel d c t x ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * heatKernel d c t x :=
    setIntegral_mono_set hbd_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
            mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg hc ht x))
      (Eventually.of_forall hsub)
  have hlow : 0 < ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-lam * t) * heatKernel d c t x := by
    let c0 : ℝ := Real.exp (-lam * 2) * ((2 * Real.pi * c * 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * c * 1)))
    have hc0 : 0 < c0 := by
      have h1 : 0 < 2 * Real.pi * c * 2 := by positivity
      exact mul_pos (Real.exp_pos _) (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.exp_pos _))
    have hconst : ∫ _t in Set.Icc (1 : ℝ) 2, c0 = c0 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    rw [← hconst] at hc0
    refine lt_of_lt_of_le hc0 (setIntegral_mono_on (integrableOn_const (by simp))
      (hbd_int.mono_set hsub) measurableSet_Icc fun t ht => ?_)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have h1 : Real.exp (-lam * 2) ≤ Real.exp (-lam * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have h2 : (2 * Real.pi * c * 2) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * c * t) ^ (-(d : ℝ) / 2) := by
      have hbase : 2 * Real.pi * c * t ≤ 2 * Real.pi * c * 2 :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have h3 : Real.exp (-‖x‖ ^ 2 / (2 * c * 1)) ≤ Real.exp (-‖x‖ ^ 2 / (2 * c * t)) := by
      apply Real.exp_le_exp.mpr
      have hle : ‖x‖ ^ 2 / (2 * c * t) ≤ ‖x‖ ^ 2 / (2 * c * 1) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [ht.1])
      rw [neg_div, neg_div]
      linarith
    exact mul_le_mul h1 (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
      (by positivity) (Real.exp_pos _).le
  exact lt_of_lt_of_le hlow hmono

/-- **Exact Physics Fourier Transform of the Yukawa Kernel**:
`physFourierInt (yukawaKernel d c lam) k = ((c / 2) ‖k‖² + lam)⁻¹`. -/
theorem physFourierInt_yukawaKernel {d : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (k : Vec d) :
    physFourierInt (fun x => (yukawaKernel d c lam x : ℂ)) k =
      (((c / 2 * ‖k‖ ^ 2 + lam)⁻¹ : ℝ) : ℂ) := by
  unfold physFourierInt yukawaKernel
  have hprod : Integrable (fun p : ℝ × Vec d =>
        Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ)) *
          ((Real.exp (-lam * p.1) * heatKernel d c p.1 p.2 : ℝ) : ℂ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Vec d))) := by
    have hbase := integrable_exp_mul_heatKernel_prod (d := d) hc hlam
    have hmeas : AEStronglyMeasurable (fun p : ℝ × Vec d =>
        Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ)) *
          ((Real.exp (-lam * p.1) * heatKernel d c p.1 p.2 : ℝ) : ℂ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Vec d))) := by
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_snd)))).aestronglyMeasurable.mul ?_
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable
    refine hbase.norm.mono' hmeas ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_real]
    have h1 : ‖Complex.exp (-Complex.I * (⟪k, p.2⟫_ℝ : ℂ))‖ = 1 := by
      have : -Complex.I * (⟪k, p.2⟫_ℝ : ℂ) = ((-⟪k, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hslice_ae : ∀ᵐ x ∂(volume : Measure (Vec d)),
      Integrable (fun t : ℝ => Real.exp (-lam * t) * heatKernel d c t x)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hprod_swap := (integrable_exp_mul_heatKernel_prod (d := d) hc hlam).swap
    exact (integrable_prod_iff hprod_swap.aestronglyMeasurable).mp hprod_swap |>.1
  have hL : ∫ x : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * heatKernel d c t x : ℝ) : ℂ) =
      ∫ x : Vec d, ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          ((Real.exp (-lam * t) * heatKernel d c t x : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hslice_ae] with x hx
    have hof : ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * heatKernel d c t x : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-lam * t) * heatKernel d c t x : ℝ) : ℂ) := by
      simpa using (Complex.ofRealCLM.integral_comp_comm hx).symm
    rw [hof, ← integral_const_mul]
  rw [hL, ← integral_integral_swap hprod]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ x : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          ((Real.exp (-lam * t) * heatKernel d c t x : ℝ) : ℂ) =
        Complex.exp (-(((c / 2 * ‖k‖ ^ 2 + lam : ℝ)) : ℂ) * (t : ℂ)) := by
    intro t ht
    have hfac : (fun x : Vec d => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          ((Real.exp (-lam * t) * heatKernel d c t x : ℝ) : ℂ)) =
        fun x : Vec d => ((Real.exp (-lam * t) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (heatKernel d c t x : ℂ)) := by
      ext x; push_cast; ring
    rw [hfac, integral_const_mul]
    change ((Real.exp (-lam * t) : ℝ) : ℂ) * physFourierInt (fun x => (heatKernel d c t x : ℂ)) k = _
    rw [physFourierInt_heatKernel hc ht k, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have ha_pos : 0 < c / 2 * ‖k‖ ^ 2 + lam := by positivity
  have hneg : (-(((c / 2 * ‖k‖ ^ 2 + lam : ℝ)) : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]; linarith
  have hint := integral_exp_mul_complex_Ioi hneg 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] at hint
  rw [hint, Complex.ofReal_inv]

/-- `L²` boundedness of Yukawa resolvent convolution by `lam⁻¹` via Young's inequality. -/
theorem yukawa_conv_memLp_and_norm_sq_le {d : ℕ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {f : Vec d → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => ∫ y, (yukawaKernel d c lam (x - y) : ℂ) * f y) 2 volume ∧
      ∫ x, ‖∫ y, (yukawaKernel d c lam (x - y) : ℂ) * f y‖ ^ 2 ≤ (lam⁻¹) ^ 2 * ∫ y, ‖f y‖ ^ 2 := by
  have hk_int : Integrable (fun z : Vec d => (yukawaKernel d c lam z : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_yukawaKernel hc hlam)
  have hyoung := young_convolution_L1_L2 hk_int hf
  have hL1 : ∫ z : Vec d, ‖(yukawaKernel d c lam z : ℂ)‖ = lam⁻¹ := by
    have heq : (fun z : Vec d => ‖(yukawaKernel d c lam z : ℂ)‖) = yukawaKernel d c lam := by
      ext z
      rw [Complex.norm_real, Real.norm_of_nonneg (yukawaKernel_nonneg hc lam z)]
    rw [heq, integral_yukawaKernel hc hlam]
  rwa [hL1] at hyoung

/-- Positivity preservation of convolution with the Yukawa kernel `G_λ`. -/
theorem yukawa_conv_nonneg {d : ℕ} {c lam : ℝ} (hc : 0 < c)
    {f : Vec d → ℝ} (hf : ∀ᵐ y ∂volume, 0 ≤ f y) (x : Vec d) :
    0 ≤ ∫ y : Vec d, yukawaKernel d c lam (x - y) * f y := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf] with y hy
  exact mul_nonneg (yukawaKernel_nonneg hc lam (x - y)) hy

end PauliFierzUV.Foundations.Analysis.Sobolev
