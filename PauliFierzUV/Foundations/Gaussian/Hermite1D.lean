import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional Gaussian Analysis and Hermite Basis

This module develops one-dimensional standard Gaussian Hilbert-space analysis on
`L²(ℝ, gaussianReal 0 1)`:

* Integrability of polynomials and complex exponentials against `stdGauss1D = gaussianReal 0 1`.
* Characteristic-function uniqueness (`ae_eq_zero_of_forall_integral_cexp_mul_eq_zero`) for
  integrable functions on `ℝ` with respect to any σ-finite measure.
* Derivative identity for Mathlib's probabilists' Hermite polynomials `Polynomial.hermite` and
  Gaussian integration by parts.
* Orthonormality and completeness of the normalized Hermite Hilbert basis
  `hermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 stdGauss1D)`.
* 1D Wick exponentials `wickExp1D z`, inner-product formula, and Hermite coefficients.
* 1D Cameron–Martin shift unitary `cmShift1D t` (positivity preserving, group law, action on
  `wickExp1D`).
* 1D ground-state harmonic-oscillator unitary
  `groundStateEquiv1D ω hω : Lp ℂ 2 stdGauss1D ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)`.
* 1D annihilation operator `annihilate1D` and the 1D indicator regularity theorem
  (`indicator_const_of_mem_annihilate1DDomain`): an indicator function `1_S` in the domain of `a`
  is constant almost everywhere, with `stdGauss1D S ∈ {0, 1}` and `a(1_S) = 0`.
-/

noncomputable section

open scoped ENNReal NNReal Real Complex InnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Polynomial

namespace PauliFierzUV.Foundations.Gaussian

/-! ### 1. Standard 1D Gaussian Measure and Integrability -/

/-- The standard one-dimensional Gaussian probability measure `𝒩(0, 1)` on `ℝ`. -/
abbrev stdGauss1D : Measure ℝ := gaussianReal 0 1

lemma stdGauss1D_pdf (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  simp [gaussianPDFReal, neg_div]

lemma hasDerivAt_stdGauss1D_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd := (hp.div_const 2).neg
    convert hd using 1
    ring
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h2 using 1
  · ext y; exact stdGauss1D_pdf y
  · rw [stdGauss1D_pdf]; ring

lemma integral_stdGauss1D_eq_integral_pdf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f x ∂stdGauss1D = ∫ x, gaussianPDFReal 0 1 x • f x :=
  integral_gaussianReal_eq_integral_smul one_ne_zero

lemma integrable_smul_pdf_of_integrable_stdGauss1D {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f stdGauss1D) :
    Integrable (fun x => gaussianPDFReal 0 1 x • f x) volume := by
  let g : ℝ → ℝ≥0 := fun x => Real.toNNReal (gaussianPDFReal 0 1 x)
  have hg_eq : gaussianPDF 0 1 = fun x => (g x : ℝ≥0∞) := by
    ext x; simp [g, gaussianPDF, ENNReal.ofReal]
  have h1 : Integrable f (volume.withDensity fun x => (g x : ℝ≥0∞)) := by
    rwa [stdGauss1D, gaussianReal_of_var_ne_zero _ one_ne_zero, hg_eq] at hf
  have h2 := (integrable_withDensity_iff_integrable_smul₀ (by fun_prop : AEMeasurable g volume)).mp h1
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp [g, NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x)]

lemma memLp_pow_stdGauss1D (n : ℕ) (r : ℝ≥0) :
    MemLp (fun x : ℝ => x ^ n) r stdGauss1D := by
  have h1 : MemLp (fun x : ℝ => x) (r * n) stdGauss1D := memLp_id_gaussianReal (r * n)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using memLp_const (1 : ℝ) (μ := stdGauss1D) (p := r)
  · by_cases hr : r = 0
    · subst hr
      exact memLp_zero_iff_aestronglyMeasurable.mpr (by fun_prop)
    · rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by exact_mod_cast hr) ENNReal.coe_ne_top]
      · simp only [ENNReal.coe_toReal, enorm_pow]
        have hlt : eLpNorm (fun x : ℝ => x) (r * n : ℝ≥0) stdGauss1D < ∞ := h1
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
          (by exact_mod_cast mul_ne_zero hr (Nat.cast_ne_zero.mpr hn)) ENNReal.coe_ne_top] at hlt
        · simp only [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_natCast] at hlt
          convert hlt using 2
          ext a
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]
        · fun_prop
      · fun_prop

lemma integrable_pow_stdGauss1D (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) stdGauss1D := by
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 := h.integrable_norm_rpow (by exact_mod_cast hn) ENNReal.coe_ne_top
    refine Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs, Real.rpow_natCast]

lemma integrable_aeval_stdGauss1D (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x) stdGauss1D := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    convert hp.add hq using 1
    ext x; simp
  · intro n a
    simpa [Polynomial.eval_monomial] using (integrable_pow_stdGauss1D n).const_mul a

lemma integrable_aeval_int_stdGauss1D (p : Polynomial ℤ) :
    Integrable (fun x : ℝ => (Polynomial.aeval x p : ℝ)) stdGauss1D := by
  have h : (fun x : ℝ => (Polynomial.aeval x p : ℝ)) = fun x => (p.map (Int.castRingHom ℝ)).eval x := by
    ext x
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact integrable_aeval_stdGauss1D _

lemma memLp_aeval_stdGauss1D (p : Polynomial ℝ) :
    MemLp (fun x : ℝ => ((p.eval x : ℝ) : ℂ)) 2 stdGauss1D := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  have h : (fun x : ℝ => ‖((p.eval x : ℝ) : ℂ)‖ ^ 2) = fun x => (p * p).eval x := by
    ext x
    simp [Polynomial.eval_mul, sq]
  rw [h]
  exact integrable_aeval_stdGauss1D (p * p)

lemma integrable_cexp_mul_stdGauss1D (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ))) stdGauss1D := by
  have hdom : Integrable (fun x : ℝ => Real.exp (z.re * x)) stdGauss1D :=
    integrable_exp_mul_gaussianReal z.re
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

lemma memLp_cexp_mul_stdGauss1D (z : ℂ) :
    MemLp (fun x : ℝ => Complex.exp (z * (x : ℂ))) 2 stdGauss1D := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  have h : (fun x : ℝ => ‖Complex.exp (z * (x : ℂ))‖ ^ 2) = fun x => Real.exp ((2 * z.re) * x) := by
    ext x
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp [Complex.mul_re]
    ring
  rw [h]
  exact integrable_exp_mul_gaussianReal (2 * z.re)

lemma integral_cexp_mul_stdGauss1D (z : ℂ) :
    ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂stdGauss1D = Complex.exp (z ^ 2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  simpa [complexMGF, stdGauss1D] using h

lemma integrable_exp_abs_mul_stdGauss1D (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) stdGauss1D := by
  have hsum : Integrable (fun x : ℝ => Real.exp (c * x) + Real.exp ((-c) * x)) stdGauss1D :=
    (integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))
  refine hsum.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos ((-c) * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (c * x)]

/-! ### 2. Characteristic-Function Uniqueness on `ℝ` -/

/-- If `g : ℝ → ℝ` is integrable w.r.t. a σ-finite measure `μ` and its Fourier transform
`t ↦ ∫ exp(i t x) g(x) dμ` vanishes identically, then `g = 0` `μ`-a.e. -/
lemma ae_eq_zero_of_forall_integral_cexp_mul_real_eq_zero
    {μ : Measure ℝ} [SigmaFinite μ] {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : ∀ t : ℝ, ∫ x, Complex.exp (Complex.I * t * x) * (g x : ℂ) ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  let g₀ : ℝ → ℝ := hg.1.mk g
  have hg₀_meas : Measurable g₀ := hg.1.measurable_mk
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.1.ae_eq_mk
  have hg₀_int : Integrable g₀ μ := hg.congr hg₀_ae
  let gp : ℝ → ℝ := fun x => max (g₀ x) 0
  let gn : ℝ → ℝ := fun x => max (-g₀ x) 0
  have hgp_meas : Measurable gp := hg₀_meas.max measurable_const
  have hgn_meas : Measurable gn := hg₀_meas.neg.max measurable_const
  have hgp_nonneg : ∀ x, 0 ≤ gp x := fun x => le_max_right _ _
  have hgn_nonneg : ∀ x, 0 ≤ gn x := fun x => le_max_right _ _
  have hgp_int : Integrable gp μ := hg₀_int.pos_part
  have hgn_int : Integrable gn μ := hg₀_int.neg_part
  have hdiff : ∀ x, g₀ x = gp x - gn x := fun x => by
    dsimp [gp, gn]
    rcases le_total 0 (g₀ x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
  let μp : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (gp x))
  let μn : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (gn x))
  have hgp_lint : ∫⁻ x, ENNReal.ofReal (gp x) ∂μ < ∞ := by
    refine hgp_int.2.trans_le' (lintegral_mono fun x => ?_)
    rw [Real.enorm_of_nonneg (hgp_nonneg x)]
  have hgn_lint : ∫⁻ x, ENNReal.ofReal (gn x) ∂μ < ∞ := by
    refine hgn_int.2.trans_le' (lintegral_mono fun x => ?_)
    rw [Real.enorm_of_nonneg (hgn_nonneg x)]
  have : IsFiniteMeasure μp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgp_lint⟩
  have : IsFiniteMeasure μn := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgn_lint⟩
  have hchar : charFun μp = charFun μn := by
    ext t
    have hμp : charFun μp t = ∫ x, Complex.exp (Complex.I * t * x) * (gp x : ℂ) ∂μ := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
        (hgp_meas.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hgp_nonneg x), Complex.real_smul, mul_comm, RCLike.inner_apply,
        conj_trivial]
      congr 2
      push_cast
      ring
    have hμn : charFun μn t = ∫ x, Complex.exp (Complex.I * t * x) * (gn x : ℂ) ∂μ := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
        (hgn_meas.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hgn_nonneg x), Complex.real_smul, mul_comm, RCLike.inner_apply,
        conj_trivial]
      congr 2
      push_cast
      ring
    rw [hμp, hμn]
    have hp_int_c : Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) * (gp x : ℂ)) μ := by
      refine hgp_int.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hn_int_c : Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) * (gn x : ℂ)) μ := by
      refine hgn_int.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hsub : ∫ x, Complex.exp (Complex.I * t * x) * (gp x : ℂ) ∂μ -
        ∫ x, Complex.exp (Complex.I * t * x) * (gn x : ℂ) ∂μ = 0 := by
      rw [← integral_sub hp_int_c hn_int_c]
      have hcongr : (fun x : ℝ => Complex.exp (Complex.I * t * x) * (gp x : ℂ) -
          Complex.exp (Complex.I * t * x) * (gn x : ℂ)) =ᵐ[μ]
          (fun x : ℝ => Complex.exp (Complex.I * t * x) * (g x : ℂ)) := by
        filter_upwards [hg₀_ae] with x hx
        rw [← mul_sub, hx, hdiff x]
        push_cast
        rfl
      rw [integral_congr_ae hcongr, h t]
    exact sub_eq_zero.mp hsub
  have hmeas_eq : μp = μn := Measure.ext_of_charFun hchar
  have hdens : (fun x => ENNReal.ofReal (gp x)) =ᵐ[μ] (fun x => ENNReal.ofReal (gn x)) :=
    (withDensity_eq_iff (hgp_meas.ennreal_ofReal.aemeasurable)
      (hgn_meas.ennreal_ofReal.aemeasurable) hgp_lint.ne).mp hmeas_eq
  filter_upwards [hg₀_ae, hdens] with x hx hdx
  have hpn : gp x = gn x := by
    have := congrArg ENNReal.toReal hdx
    rwa [ENNReal.toReal_ofReal (hgp_nonneg x), ENNReal.toReal_ofReal (hgn_nonneg x)] at this
  rw [hx, hdiff x, hpn, sub_self]
  rfl

/-- Complex-valued Fourier uniqueness on `ℝ` for any σ-finite measure `μ`. -/
lemma ae_eq_zero_of_forall_integral_cexp_mul_eq_zero
    {μ : Measure ℝ} [SigmaFinite μ] {f : ℝ → ℂ} (hf : Integrable f μ)
    (h : ∀ t : ℝ, ∫ x, Complex.exp (Complex.I * t * x) * f x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  have hconj : ∀ t : ℝ,
      ∫ x, Complex.exp (Complex.I * t * x) * starRingEnd ℂ (f x) ∂μ = 0 := by
    intro t
    have ht := congrArg (starRingEnd ℂ) (h (-t))
    rw [map_zero, ← integral_conj] at ht
    refine Eq.trans ?_ ht
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 1
    simp [mul_comm, mul_left_comm]
  have hint1 : ∀ t : ℝ, Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) * f x) μ := fun t => by
    refine hf.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint2 : ∀ t : ℝ, Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) * starRingEnd ℂ (f x)) μ := fun t => by
    refine hf.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  have hre : ∀ t : ℝ, ∫ x, Complex.exp (Complex.I * t * x) * ((f x).re : ℂ) ∂μ = 0 := by
    intro t
    have hadd : ∫ x, Complex.exp (Complex.I * t * x) * (f x + starRingEnd ℂ (f x)) ∂μ = 0 := by
      simp_rw [mul_add]
      rw [integral_add (hint1 t) (hint2 t), h t, hconj t, add_zero]
    have h2 : (2 : ℂ) * ∫ x, Complex.exp (Complex.I * t * x) * ((f x).re : ℂ) ∂μ = 0 := by
      rw [← integral_const_mul]
      convert hadd using 2
      ext x
      rw [Complex.add_conj]
      push_cast
      ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have him : ∀ t : ℝ, ∫ x, Complex.exp (Complex.I * t * x) * ((f x).im : ℂ) ∂μ = 0 := by
    intro t
    have hsub : ∫ x, Complex.exp (Complex.I * t * x) * (f x - starRingEnd ℂ (f x)) ∂μ = 0 := by
      simp_rw [mul_sub]
      rw [integral_sub (hint1 t) (hint2 t), h t, hconj t, sub_zero]
    have h2i : (2 * Complex.I : ℂ) * ∫ x, Complex.exp (Complex.I * t * x) * ((f x).im : ℂ) ∂μ = 0 := by
      rw [← integral_const_mul]
      convert hsub using 2
      ext x
      rw [Complex.sub_conj]
      push_cast
      ring
    exact (mul_eq_zero.mp h2i).resolve_left (by simp [Complex.I_ne_zero])
  have hre0 : (fun x => (f x).re) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_cexp_mul_real_eq_zero hf.re hre
  have him0 : (fun x => (f x).im) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_cexp_mul_real_eq_zero hf.im him
  filter_upwards [hre0, him0] with x hxre hxim
  exact Complex.ext hxre hxim

/-! ### 3. Hermite Derivative Identity and Gaussian Integration by Parts -/

/-- Derivative of the probabilists' Hermite polynomial: `He_{n+1}' = (n + 1) He_n`. -/
theorem derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add]
    rw [Polynomial.hermite_succ n]
    push_cast
    ring

/-- Gaussian integration by parts on `ℝ`: `∫ u' v dγ = ∫ u (x v - v') dγ`. -/
theorem gaussian_ibp_real {u v u' v' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hv : ∀ x, HasDerivAt v (v' x) x)
    (huv : Integrable (fun x => u x * v x) stdGauss1D)
    (hu'v : Integrable (fun x => u' x * v x) stdGauss1D)
    (huv' : Integrable (fun x => u x * v' x) stdGauss1D)
    (huxv : Integrable (fun x => u x * (x * v x)) stdGauss1D) :
    ∫ x, u' x * v x ∂stdGauss1D = ∫ x, u x * (x * v x - v' x) ∂stdGauss1D := by
  let p : ℝ → ℝ := gaussianPDFReal 0 1
  let w : ℝ → ℝ := fun x => v x * p x
  let w' : ℝ → ℝ := fun x => (v' x - x * v x) * p x
  have hw : ∀ x, HasDerivAt w (w' x) x := fun x => by
    have h := (hv x).mul (hasDerivAt_stdGauss1D_pdf x)
    convert h using 1
    dsimp [w', p]
    ring
  have hpdf_int : ∀ {f : ℝ → ℝ}, Integrable f stdGauss1D → Integrable (fun x => f x * p x) volume := by
    intro f hf
    exact (integrable_smul_pdf_of_integrable_stdGauss1D hf).congr (ae_of_all _ fun x => by simp [p, mul_comm])
  have hint_uv : Integrable (u * w) volume := by
    simpa [Pi.mul_def, w, mul_assoc] using hpdf_int huv
  have hint_u'v : Integrable (u' * w) volume := by
    simpa [Pi.mul_def, w, mul_assoc] using hpdf_int hu'v
  have hint_uw' : Integrable (u * w') volume := by
    have hsub : Integrable (fun x => u x * v' x - u x * (x * v x)) stdGauss1D := huv'.sub huxv
    refine (hpdf_int hsub).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_def, w']
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hw x) hint_uw' hint_u'v hint_uv
  rw [integral_stdGauss1D_eq_integral_pdf, integral_stdGauss1D_eq_integral_pdf]
  have hL : ∫ x, p x • (u' x * v x) = ∫ x, u' x * w x := by
    congr 1; ext x; simp [w, p]; ring
  have hR : ∫ x, p x • (u x * (x * v x - v' x)) = -∫ x, u x * w' x := by
    rw [← integral_neg]
    congr 1; ext x; simp [w', p]; ring
  rw [hL, hR, hibp, neg_neg]

/-- Gaussian integration by parts on `ℝ` for `ℂ`-valued functions. -/
theorem gaussian_ibp_complex {u v u' v' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hv : ∀ x, HasDerivAt v (v' x) x)
    (huv : Integrable (fun x => u x * v x) stdGauss1D)
    (hu'v : Integrable (fun x => u' x * v x) stdGauss1D)
    (huv' : Integrable (fun x => u x * v' x) stdGauss1D)
    (huxv : Integrable (fun x => u x * ((x : ℂ) * v x)) stdGauss1D) :
    ∫ x, u' x * v x ∂stdGauss1D = ∫ x, u x * ((x : ℂ) * v x - v' x) ∂stdGauss1D := by
  let p : ℝ → ℂ := fun x => (gaussianPDFReal 0 1 x : ℂ)
  let w : ℝ → ℂ := fun x => v x * p x
  let w' : ℝ → ℂ := fun x => (v' x - (x : ℂ) * v x) * p x
  have hp : ∀ x : ℝ, HasDerivAt p (-(x : ℂ) * p x) x := fun x => by
    have h := (hasDerivAt_stdGauss1D_pdf x).ofReal_comp
    convert h using 1
    simp [p]
  have hw : ∀ x : ℝ, HasDerivAt w (w' x) x := fun x => by
    have h := (hv x).mul (hp x)
    convert h using 1
    dsimp [w', p]
    ring
  have hpdf_int : ∀ {f : ℝ → ℂ}, Integrable f stdGauss1D → Integrable (fun x => f x * p x) volume := by
    intro f hf
    exact (integrable_smul_pdf_of_integrable_stdGauss1D hf).congr
      (ae_of_all _ fun x => by simp [p, Complex.real_smul, mul_comm])
  have hint_uv : Integrable (u * w) volume := by
    simpa [Pi.mul_def, w, mul_assoc] using hpdf_int huv
  have hint_u'v : Integrable (u' * w) volume := by
    simpa [Pi.mul_def, w, mul_assoc] using hpdf_int hu'v
  have hint_uw' : Integrable (u * w') volume := by
    have hsub : Integrable (fun x => u x * v' x - u x * ((x : ℂ) * v x)) stdGauss1D := huv'.sub huxv
    refine (hpdf_int hsub).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_def, w']
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hw x) hint_uw' hint_u'v hint_uv
  rw [integral_stdGauss1D_eq_integral_pdf, integral_stdGauss1D_eq_integral_pdf]
  have hL : ∫ x, gaussianPDFReal 0 1 x • (u' x * v x) = ∫ x, u' x * w x := by
    congr 1; ext x; simp [w, p, Complex.real_smul]; ring
  have hR : ∫ x, gaussianPDFReal 0 1 x • (u x * ((x : ℂ) * v x - v' x)) = -∫ x, u x * w' x := by
    rw [← integral_neg]
    congr 1; ext x; simp [w', p, Complex.real_smul]; ring
  rw [hL, hR, hibp, neg_neg]

/-- Orthogonality and normalization of probabilists' Hermite polynomials under `stdGauss1D`. -/
theorem integral_hermite_mul_hermite (m n : ℕ) :
    ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite m) : ℝ) *
      (Polynomial.aeval x (Polynomial.hermite n) : ℝ) ∂stdGauss1D =
      if m = n then (n.factorial : ℝ) else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp [Polynomial.hermite_zero]
    | succ n =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      have hibp := gaussian_ibp_real
        (u := fun _ => (1 : ℝ)) (u' := fun _ => (0 : ℝ))
        (v := fun x => (Polynomial.aeval x (Polynomial.hermite n) : ℝ))
        (v' := fun x => (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) : ℝ))
        (fun x => hasDerivAt_const x 1)
        (fun x => by
          have h := (Polynomial.hermite n).map (Int.castRingHom ℝ) |>.hasDerivAt x
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using h)
        (by simpa using integrable_aeval_int_stdGauss1D (Polynomial.hermite n))
        (by simp)
        (by simpa using integrable_aeval_int_stdGauss1D (Polynomial.derivative (Polynomial.hermite n)))
        (by
          convert integrable_aeval_int_stdGauss1D (X * Polynomial.hermite n) using 1
          ext x; simp)
      simp only [zero_mul, integral_zero] at hibp
      have hrew : ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite 0) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite (n + 1)) : ℝ) ∂stdGauss1D =
          ∫ x : ℝ, 1 * (x * (Polynomial.aeval x (Polynomial.hermite n) : ℝ) -
            (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) : ℝ)) ∂stdGauss1D := by
        congr 1; ext x; simp [Polynomial.hermite_zero, Polynomial.hermite_succ]
      rw [hrew, ← hibp]
  | succ m ih =>
    cases n with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      have hibp := gaussian_ibp_real
        (u := fun _ => (1 : ℝ)) (u' := fun _ => (0 : ℝ))
        (v := fun x => (Polynomial.aeval x (Polynomial.hermite m) : ℝ))
        (v' := fun x => (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite m)) : ℝ))
        (fun x => hasDerivAt_const x 1)
        (fun x => by
          have h := (Polynomial.hermite m).map (Int.castRingHom ℝ) |>.hasDerivAt x
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using h)
        (by simpa using integrable_aeval_int_stdGauss1D (Polynomial.hermite m))
        (by simp)
        (by simpa using integrable_aeval_int_stdGauss1D (Polynomial.derivative (Polynomial.hermite m)))
        (by
          convert integrable_aeval_int_stdGauss1D (X * Polynomial.hermite m) using 1
          ext x; simp)
      simp only [zero_mul, integral_zero] at hibp
      have hrew : ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite 0) : ℝ) ∂stdGauss1D =
          ∫ x : ℝ, 1 * (x * (Polynomial.aeval x (Polynomial.hermite m) : ℝ) -
            (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite m)) : ℝ)) ∂stdGauss1D := by
        congr 1; ext x; simp [Polynomial.hermite_zero, Polynomial.hermite_succ]
      rw [hrew, ← hibp]
    | succ n =>
      have hibp := gaussian_ibp_real
        (u := fun x => (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ))
        (u' := fun x => (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite (m + 1))) : ℝ))
        (v := fun x => (Polynomial.aeval x (Polynomial.hermite n) : ℝ))
        (v' := fun x => (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) : ℝ))
        (fun x => by
          have h := (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ) |>.hasDerivAt x
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using h)
        (fun x => by
          have h := (Polynomial.hermite n).map (Int.castRingHom ℝ) |>.hasDerivAt x
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using h)
        (by
          convert integrable_aeval_int_stdGauss1D (Polynomial.hermite (m + 1) * Polynomial.hermite n) using 1
          ext x; simp)
        (by
          convert integrable_aeval_int_stdGauss1D
            (Polynomial.derivative (Polynomial.hermite (m + 1)) * Polynomial.hermite n) using 1
          ext x; simp)
        (by
          convert integrable_aeval_int_stdGauss1D
            (Polynomial.hermite (m + 1) * Polynomial.derivative (Polynomial.hermite n)) using 1
          ext x; simp)
        (by
          convert integrable_aeval_int_stdGauss1D
            (Polynomial.hermite (m + 1) * (X * Polynomial.hermite n)) using 1
          ext x; simp)
      have h1 : ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite (m + 1)) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite (n + 1)) : ℝ) ∂stdGauss1D =
          ∫ x : ℝ, (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite (m + 1))) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite n) : ℝ) ∂stdGauss1D := by
        rw [hibp]
        congr 1; ext x
        simp [Polynomial.hermite_succ]
      rw [h1, derivative_hermite_succ]
      have h2 : ∫ x : ℝ, (Polynomial.aeval x (((m + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite m) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite n) : ℝ) ∂stdGauss1D =
          ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, (Polynomial.aeval x (Polynomial.hermite m) : ℝ) *
          (Polynomial.aeval x (Polynomial.hermite n) : ℝ) ∂stdGauss1D := by
        rw [← integral_const_mul]
        congr 1; ext x; simp [mul_assoc]
      rw [h2, ih n]
      by_cases hmn : m = n
      · subst hmn
        simp [Nat.factorial_succ]
      · simp [hmn]

/-! ### 4. Normalized Hermite Hilbert Basis of `L²(ℝ, stdGauss1D)` -/

/-- The `n`-th normalized Hermite function `He_n(x) / √(n!)` as a `ℂ`-valued function on `ℝ`. -/
def hermiteFun (n : ℕ) (x : ℝ) : ℂ :=
  (((Real.sqrt (n.factorial : ℝ))⁻¹ * (Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℝ) : ℂ)

lemma memLp_hermiteFun (n : ℕ) : MemLp (hermiteFun n) 2 stdGauss1D := by
  let p : Polynomial ℝ := Polynomial.C ((Real.sqrt (n.factorial : ℝ))⁻¹) *
    (Polynomial.hermite n).map (Int.castRingHom ℝ)
  have h : hermiteFun n = fun x : ℝ => ((p.eval x : ℝ) : ℂ) := by
    ext x
    simp [hermiteFun, p, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact memLp_aeval_stdGauss1D p

/-- The `n`-th normalized Hermite vector in `Lp ℂ 2 stdGauss1D`. -/
def hermiteVec (n : ℕ) : Lp ℂ 2 stdGauss1D :=
  (memLp_hermiteFun n).toLp (hermiteFun n)

lemma hermiteVec_coeFn (n : ℕ) :
    (hermiteVec n : ℝ → ℂ) =ᵐ[stdGauss1D] hermiteFun n :=
  MemLp.coeFn_toLp (memLp_hermiteFun n)

lemma inner_hermiteVec (m n : ℕ) :
    ⟪hermiteVec m, hermiteVec n⟫_ℂ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x : ℝ => ⟪(hermiteVec m : ℝ → ℂ) x, (hermiteVec n : ℝ → ℂ) x⟫_ℂ) =ᵐ[stdGauss1D]
      (fun x : ℝ =>
        ((((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹) *
          ((Polynomial.aeval x (Polynomial.hermite m) : ℝ) *
           (Polynomial.aeval x (Polynomial.hermite n) : ℝ)) : ℝ) : ℂ)) := by
    filter_upwards [hermiteVec_coeFn m, hermiteVec_coeFn n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, hermiteFun, hermiteFun, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae hcongr, integral_complex_ofReal, integral_const_mul,
    integral_hermite_mul_hermite]
  split_ifs with hmn
  · subst hmn
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hsq : (Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (m.factorial : ℝ))⁻¹ *
        (m.factorial : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hfac.le, inv_mul_cancel₀ hfac.ne']
    rw [hsq, Complex.ofReal_one]
  · simp

lemma orthonormal_hermiteVec : Orthonormal ℂ hermiteVec := by
  rw [orthonormal_iff_ite]
  exact inner_hermiteVec

/-- Monomial `x ↦ (x^n : ℂ)` as an element of `Lp ℂ 2 stdGauss1D`. -/
private def monomialVec (n : ℕ) : Lp ℂ 2 stdGauss1D :=
  (memLp_aeval_stdGauss1D (Polynomial.X ^ n)).toLp (fun x : ℝ => (((Polynomial.X ^ n : Polynomial ℝ).eval x : ℝ) : ℂ))

/-- Every monomial `x^n` lies in the `ℂ`-linear span of `{hermiteVec k | k ≤ n}`. -/
lemma mem_span_hermiteVec_monomial (n : ℕ) :
    monomialVec n ∈ Submodule.span ℂ (Set.range hermiteVec) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
    have hdeg : p.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_hermite]
    have hlead : p.coeff n = 1 := by
      rw [Polynomial.coeff_map, Polynomial.coeff_hermite_self, map_one]
    let rem : Polynomial ℝ := ∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * Polynomial.X ^ k
    have hXeq : Polynomial.X ^ n = p - rem := by
      ext k
      simp only [Polynomial.coeff_X_pow, Polynomial.coeff_sub, rem, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hkn : k = n
      · subst hkn
        have hsum0 : ∑ x ∈ Finset.range k, (if k = x then p.coeff x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => ite_eq_right (ne_of_gt (Finset.mem_range.mp hx))
        simp [hlead, hsum0]
      · rw [ite_eq_right hkn]
        by_cases hlt : k < n
        · have hsumk : ∑ x ∈ Finset.range n, (if k = x then p.coeff x else 0) = p.coeff k := by
            rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hlt)]
          rw [hsumk, sub_self]
        · have hgt : n < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkn)
          have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt)
          have hsum0 : ∑ x ∈ Finset.range n, (if k = x then p.coeff x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => ite_eq_right (ne_of_gt ((Finset.mem_range.mp hx).trans hgt))
          rw [hp0, hsum0, sub_self]
    have hrem_mem : ∑ k ∈ Finset.range n, (p.coeff k : ℂ) • monomialVec k ∈
        Submodule.span ℂ (Set.range hermiteVec) :=
      Submodule.sum_mem _ fun k hk =>
        Submodule.smul_mem _ _ (ih k (Finset.mem_range.mp hk))
    have hp_mem : ((Real.sqrt (n.factorial : ℝ) : ℂ)) • hermiteVec n ∈
        Submodule.span ℂ (Set.range hermiteVec) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    have heq : monomialVec n = ((Real.sqrt (n.factorial : ℝ) : ℂ)) • hermiteVec n -
        ∑ k ∈ Finset.range n, (p.coeff k : ℂ) • monomialVec k := by
      apply Lp.ext
      have hL := MemLp.coeFn_toLp (memLp_aeval_stdGauss1D (Polynomial.X ^ n))
      have hH : (↑(((Real.sqrt (n.factorial : ℝ) : ℂ)) • hermiteVec n) : ℝ → ℂ) =ᵐ[stdGauss1D]
          fun x => (Real.sqrt (n.factorial : ℝ) : ℂ) * hermiteFun n x := by
        filter_upwards [Lp.coeFn_smul ((Real.sqrt (n.factorial : ℝ) : ℂ)) (hermiteVec n),
          hermiteVec_coeFn n] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      have hS : (↑(∑ k ∈ Finset.range n, (p.coeff k : ℂ) • monomialVec k) : ℝ → ℂ) =ᵐ[stdGauss1D]
          fun x => ∑ k ∈ Finset.range n, (p.coeff k : ℂ) * ((x ^ k : ℝ) : ℂ) := by
        induction (Finset.range n) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℂ 2 stdGauss1D
        | insert a s ha ihs =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((p.coeff a : ℂ) • monomialVec a)
              (∑ k ∈ s, (p.coeff k : ℂ) • monomialVec k),
            Lp.coeFn_smul (p.coeff a : ℂ) (monomialVec a),
            MemLp.coeFn_toLp (memLp_aeval_stdGauss1D (Polynomial.X ^ a)), ihs] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4]
          change (p.coeff a : ℂ) * ((MemLp.toLp (fun y : ℝ => (((Polynomial.X ^ a : Polynomial ℝ).eval y : ℝ) : ℂ))
            (memLp_aeval_stdGauss1D (Polynomial.X ^ a)) : ℝ → ℂ) x) + _ = _
          rw [h3]
          simp [Polynomial.eval_pow, Polynomial.eval_X]
      filter_upwards [hL,
        Lp.coeFn_sub (((Real.sqrt (n.factorial : ℝ) : ℂ)) • hermiteVec n)
          (∑ k ∈ Finset.range n, (p.coeff k : ℂ) • monomialVec k), hH, hS] with x hxL hxSub hxH hxS
      rw [monomialVec, hxL, hxSub, Pi.sub_apply, hxH, hxS]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, hermiteFun]
      have hfac : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)).ne'
      have hval : (x ^ n : ℝ) = p.eval x - rem.eval x := by
        have := congrArg (Polynomial.eval x) hXeq
        simpa using this
      have hpeval : p.eval x = (Polynomial.aeval x (Polynomial.hermite n) : ℝ) := by
        simp [p, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hremeval : rem.eval x = ∑ k ∈ Finset.range n, p.coeff k * x ^ k := by
        simp [rem, Polynomial.eval_finsetSum]
      rw [hval, hpeval, hremeval]
      push_cast
      field_simp [hfac]
    rw [heq]
    exact Submodule.sub_mem _ hp_mem hrem_mem

/-- Completeness of the Hermite family in `Lp ℂ 2 stdGauss1D`. -/
theorem orthogonal_span_hermiteVec_eq_bot :
    (Submodule.span ℂ (Set.range hermiteVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hpow : ∀ n : ℕ, ∫ x : ℝ, ((x ^ n : ℝ) : ℂ) * (f : ℝ → ℂ) x ∂stdGauss1D = 0 := by
    intro n
    have hmem := mem_span_hermiteVec_monomial n
    have horth : ⟪monomialVec n, f⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hf _ hmem
    rw [L2.inner_def] at horth
    refine Eq.trans ?_ horth
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_aeval_stdGauss1D (Polynomial.X ^ n))] with x hx
    change ((x ^ n : ℝ) : ℂ) * (f : ℝ → ℂ) x = ⟪(monomialVec n : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ
    rw [monomialVec, hx, RCLike.inner_apply, Complex.conj_ofReal]
    simp [mul_comm]
  have hchar : ∀ t : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * t * x) * (f : ℝ → ℂ) x ∂stdGauss1D = 0 := by
    intro t
    let F : ℕ → ℝ → ℂ := fun n x =>
      ((Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)) * (f : ℝ → ℂ) x
    let B : ℕ → ℝ → ℝ := fun n x =>
      ((|t| * |x|) ^ n / (n.factorial : ℝ)) * ‖(f : ℝ → ℂ) x‖
    have hsum : HasSum (fun n => ∫ x, F n x ∂stdGauss1D)
        (∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f : ℝ → ℂ) x ∂stdGauss1D) := by
      refine hasSum_integral_of_dominated_convergence B ?_ ?_ ?_ ?_ ?_
      · intro n
        exact (by fun_prop : AEStronglyMeasurable
          (fun x : ℝ => (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)) stdGauss1D).mul
          (Lp.aestronglyMeasurable f)
      · intro n
        refine ae_of_all _ fun x => ?_
        dsimp [F, B]
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_natCast]
      · refine ae_of_all _ fun x => ?_
        exact (Real.summable_pow_div_factorial (|t| * |x|)).mul_right _
      · have hexp_memLp : MemLp (fun x : ℝ => Real.exp (|t| * |x|)) 2 stdGauss1D := by
          refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
          have hsq : (fun x : ℝ => ‖Real.exp (|t| * |x|)‖ ^ 2) =
              fun x => Real.exp ((2 * |t|) * |x|) := by
            ext x
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
            congr 1; ring
          rw [hsq]
          exact integrable_exp_abs_mul_stdGauss1D (2 * |t|)
        have hf_norm : MemLp (fun x : ℝ => ‖(f : ℝ → ℂ) x‖) 2 stdGauss1D := (Lp.memLp f).norm
        have hmul : Integrable (fun x : ℝ => Real.exp (|t| * |x|) * ‖(f : ℝ → ℂ) x‖) stdGauss1D :=
          hexp_memLp.integrable_mul hf_norm
        refine hmul.congr (ae_of_all _ fun x => ?_)
        dsimp [B]
        rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      · refine ae_of_all _ fun x => ?_
        have hexp := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ)
          (Complex.I * (t : ℂ) * (x : ℂ))).mul_right ((f : ℝ → ℂ) x)
        simpa [F, Complex.exp_eq_exp_ℂ] using hexp
    have hterm : ∀ n : ℕ, ∫ x, F n x ∂stdGauss1D = 0 := by
      intro n
      have hfactor : (fun x : ℝ => F n x) =
          fun x => ((Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) * (((x ^ n : ℝ) : ℂ) * (f : ℝ → ℂ) x) := by
        ext x
        dsimp [F]
        rw [mul_pow, Complex.ofReal_pow]
        ring
      rw [hfactor, integral_const_mul, hpow n, mul_zero]
    simp_rw [hterm] at hsum
    exact hsum.unique hasSum_zero
  have hf_int : Integrable (f : ℝ → ℂ) stdGauss1D := (Lp.memLp f).integrable one_le_two
  have hae0 : (f : ℝ → ℂ) =ᵐ[stdGauss1D] 0 :=
    ae_eq_zero_of_forall_integral_cexp_mul_eq_zero hf_int hchar
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 stdGauss1D).symm)

/-- The orthonormal Hermite Hilbert basis of `Lp ℂ 2 stdGauss1D`. -/
def hermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 stdGauss1D) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteVec orthogonal_span_hermiteVec_eq_bot

@[simp]
lemma coe_hermiteBasis : (hermiteBasis : ℕ → Lp ℂ 2 stdGauss1D) = hermiteVec :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_hermiteVec orthogonal_span_hermiteVec_eq_bot

/-! ### 5. 1D Wick Exponentials and Cameron–Martin Shift Unitary -/

/-- Pointwise 1D Wick exponential `E_z(x) = exp(z x - z² / 2)`. -/
def wickExp1DFun (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * (x : ℂ) - z ^ 2 / 2)

lemma memLp_wickExp1DFun (z : ℂ) : MemLp (wickExp1DFun z) 2 stdGauss1D := by
  have h : wickExp1DFun z = fun x : ℝ => Complex.exp (-(z ^ 2 / 2)) * Complex.exp (z * (x : ℂ)) := by
    ext x
    rw [wickExp1DFun, sub_eq_add_neg, Complex.exp_add, mul_comm]
  rw [h]
  exact (memLp_cexp_mul_stdGauss1D z).const_mul _

/-- 1D Wick exponential `wickExp1D z ∈ Lp ℂ 2 stdGauss1D`. -/
def wickExp1D (z : ℂ) : Lp ℂ 2 stdGauss1D :=
  (memLp_wickExp1DFun z).toLp (wickExp1DFun z)

lemma wickExp1D_coeFn (z : ℂ) : (wickExp1D z : ℝ → ℂ) =ᵐ[stdGauss1D] wickExp1DFun z :=
  MemLp.coeFn_toLp (memLp_wickExp1DFun z)

/-- Inner product of 1D Wick exponentials: `⟪E_z, E_w⟫ = exp(z̄ w)`. -/
theorem inner_wickExp1D (z w : ℂ) :
    ⟪wickExp1D z, wickExp1D w⟫_ℂ = Complex.exp (starRingEnd ℂ z * w) := by
  rw [L2.inner_def]
  have hcongr : (fun x : ℝ => ⟪(wickExp1D z : ℝ → ℂ) x, (wickExp1D w : ℝ → ℂ) x⟫_ℂ) =ᵐ[stdGauss1D]
      (fun x : ℝ => Complex.exp (-(starRingEnd ℂ z ^ 2 + w ^ 2) / 2) *
        Complex.exp ((starRingEnd ℂ z + w) * (x : ℂ))) := by
    filter_upwards [wickExp1D_coeFn z, wickExp1D_coeFn w] with x hxz hxw
    rw [hxz, hxw, RCLike.inner_apply, wickExp1DFun, wickExp1DFun, ← Complex.exp_conj,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_sub, map_mul, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_cexp_mul_stdGauss1D, ← Complex.exp_add]
  congr 1
  ring

private lemma integral_hermite_mul_wickExp1D (n : ℕ) (z : ℂ) :
    ∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ) *
      wickExp1DFun z x ∂stdGauss1D = z ^ n := by
  induction n with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, Complex.ofReal_one, one_mul, pow_zero]
    have h : wickExp1DFun z = fun x : ℝ => Complex.exp (-(z ^ 2 / 2)) * Complex.exp (z * (x : ℂ)) := by
      ext x; rw [wickExp1DFun, sub_eq_add_neg, Complex.exp_add, mul_comm]
    rw [h, integral_const_mul, integral_cexp_mul_stdGauss1D, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero]
  | succ n ih =>
    have hderiv_w : ∀ x : ℝ, HasDerivAt (wickExp1DFun z) (z * wickExp1DFun z x) x := fun x => by
      have heq : wickExp1DFun z = fun y : ℝ =>
          ((Real.exp (z.re * y - (z ^ 2 / 2).re) : ℝ) : ℂ) *
            (((Real.cos (z.im * y - (z ^ 2 / 2).im) : ℝ) : ℂ) +
              Complex.I * ((Real.sin (z.im * y - (z ^ 2 / 2).im) : ℝ) : ℂ)) := by
        ext y
        have hsplit : z * (y : ℂ) - z ^ 2 / 2 =
            ((z.re * y - (z ^ 2 / 2).re : ℝ) : ℂ) +
              ((z.im * y - (z ^ 2 / 2).im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [wickExp1DFun, hsplit, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm _ Complex.I]
      have hre_lin : HasDerivAt (fun y : ℝ => z.re * y - (z ^ 2 / 2).re) z.re x := by
        simpa using ((hasDerivAt_id x).const_mul z.re).sub_const (z ^ 2 / 2).re
      have him_lin : HasDerivAt (fun y : ℝ => z.im * y - (z ^ 2 / 2).im) z.im x := by
        simpa using ((hasDerivAt_id x).const_mul z.im).sub_const (z ^ 2 / 2).im
      have hE : HasDerivAt (fun y : ℝ => ((Real.exp (z.re * y - (z ^ 2 / 2).re) : ℝ) : ℂ))
          (((Real.exp (z.re * x - (z ^ 2 / 2).re) * z.re : ℝ) : ℂ)) x :=
        (hre_lin.exp).ofReal_comp
      have hC : HasDerivAt (fun y : ℝ => ((Real.cos (z.im * y - (z ^ 2 / 2).im) : ℝ) : ℂ))
          (((-(Real.sin (z.im * x - (z ^ 2 / 2).im)) * z.im : ℝ) : ℂ)) x :=
        (him_lin.cos).ofReal_comp
      have hS : HasDerivAt (fun y : ℝ => Complex.I * ((Real.sin (z.im * y - (z ^ 2 / 2).im) : ℝ) : ℂ))
          (Complex.I * ((Real.cos (z.im * x - (z ^ 2 / 2).im) * z.im : ℝ) : ℂ)) x :=
        ((him_lin.sin).ofReal_comp).const_mul Complex.I
      have hprod := hE.fun_mul (hC.fun_add hS)
      rw [heq]
      convert hprod using 1
      have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      conv_lhs => arg 1; rw [hz]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hpoly_int : ∀ p : Polynomial ℤ,
        Integrable (fun x : ℝ => ((Polynomial.aeval x p : ℝ) : ℂ) * wickExp1DFun z x) stdGauss1D := by
      intro p
      have hp : MemLp (fun x : ℝ => ((Polynomial.aeval x p : ℝ) : ℂ)) 2 stdGauss1D := by
        have : (fun x : ℝ => ((Polynomial.aeval x p : ℝ) : ℂ)) =
            fun x : ℝ => (((p.map (Int.castRingHom ℝ)).eval x : ℝ) : ℂ) := by
          ext x; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rw [this]
        exact memLp_aeval_stdGauss1D _
      exact (memLp_wickExp1DFun z).integrable_mul hp |>.congr (ae_of_all _ fun x => mul_comm _ _)
    have hibp := gaussian_ibp_complex
      (u := wickExp1DFun z) (u' := fun x => z * wickExp1DFun z x)
      (v := fun x => ((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ))
      (v' := fun x => ((Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) : ℝ) : ℂ))
      hderiv_w
      (fun x => by
        have h := ((Polynomial.hermite n).map (Int.castRingHom ℝ)).hasDerivAt x |>.ofReal_comp
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using h)
      ((hpoly_int (Polynomial.hermite n)).congr (ae_of_all _ fun x => mul_comm _ _))
      (((hpoly_int (Polynomial.hermite n)).const_mul z).congr (ae_of_all _ fun x => by ring))
      ((hpoly_int (Polynomial.derivative (Polynomial.hermite n))).congr
        (ae_of_all _ fun x => mul_comm _ _))
      ((hpoly_int (X * Polynomial.hermite n)).congr (ae_of_all _ fun x => by simp; ring))
    have hL : ∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite (n + 1)) : ℝ) : ℂ) *
        wickExp1DFun z x ∂stdGauss1D =
        ∫ x : ℝ, wickExp1DFun z x * ((x : ℂ) * ((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ) -
          ((Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n)) : ℝ) : ℂ)) ∂stdGauss1D := by
      congr 1; ext x
      simp only [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]
      push_cast; ring
    rw [hL, ← hibp]
    have hR : ∫ x : ℝ, z * wickExp1DFun z x *
        ((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ) ∂stdGauss1D =
        z * ∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ) *
          wickExp1DFun z x ∂stdGauss1D := by
      rw [← integral_const_mul]
      congr 1; ext x; ring
    rw [hR, ih, pow_succ']

/-- Hermite coefficients of the 1D Wick exponential: `⟪e_n, E_z⟫ = z^n / √(n!)`. -/
theorem inner_hermiteBasis_wickExp1D (n : ℕ) (z : ℂ) :
    ⟪hermiteBasis n, wickExp1D z⟫_ℂ = z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  rw [coe_hermiteBasis, L2.inner_def]
  have hcongr : (fun x : ℝ => ⟪(hermiteVec n : ℝ → ℂ) x, (wickExp1D z : ℝ → ℂ) x⟫_ℂ) =ᵐ[stdGauss1D]
      (fun x : ℝ => ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) *
        (((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ) * wickExp1DFun z x)) := by
    filter_upwards [hermiteVec_coeFn n, wickExp1D_coeFn z] with x hxn hxz
    rw [hxn, hxz, RCLike.inner_apply, hermiteFun, Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_hermite_mul_wickExp1D, div_eq_inv_mul]

/-- Pointwise 1D Cameron–Martin shift `(T_t f)(x) = exp(t x - t²) f(x - 2 t)`. -/
def cmShift1DFun (t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((t * x - t ^ 2 : ℝ) : ℂ) * f (x - 2 * t)

private lemma aesm_cmShift1DFun (t : ℝ) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f stdGauss1D) :
    AEStronglyMeasurable (cmShift1DFun t f) stdGauss1D := by
  have hfv : AEStronglyMeasurable f volume :=
    hf.mono_ac (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hshift : AEStronglyMeasurable (fun x => f (x - 2 * t)) stdGauss1D :=
    (hfv.comp_quasiMeasurePreserving
      ((measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving)).mono_ac
      (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  exact (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => Complex.exp ((t * x - t ^ 2 : ℝ) : ℂ)) stdGauss1D).mul hshift

/-- `cmShift1DFun t` preserves the `L²(stdGauss1D)` eLpNorm identically. -/
lemma eLpNorm_cmShift1DFun (t : ℝ) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f stdGauss1D) :
    eLpNorm (cmShift1DFun t f) 2 stdGauss1D = eLpNorm f 2 stdGauss1D := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top (aesm_cmShift1DFun t hf),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable
      volume (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable
      volume (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  congr 1
  have hpoint : ∀ x : ℝ, (gaussianPDF 0 1 * fun y => ‖cmShift1DFun t f y‖ₑ ^ (2 : ℝ)) x =
      (gaussianPDF 0 1 * fun y => ‖f y‖ₑ ^ (2 : ℝ)) (x - 2 * t) := by
    intro x
    simp only [Pi.mul_apply, cmShift1DFun, enorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    congr 1
    rw [gaussianPDF, gaussianPDF, stdGauss1D_pdf, stdGauss1D_pdf]
    have hexp_norm : ‖Complex.exp ((t * x - t ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (Real.exp (2 * t * x - 2 * t ^ 2)) := by
      rw [← Complex.ofReal_exp, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.exp_mul]
      congr 2; ring
    rw [hexp_norm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpoint]
  exact lintegral_sub_right_eq_self (gaussianPDF 0 1 * fun y => ‖f y‖ₑ ^ (2 : ℝ)) (2 * t)

lemma memLp_cmShift1DFun (t : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 stdGauss1D) :
    MemLp (cmShift1DFun t f) 2 stdGauss1D := by
  rw [MemLp, eLpNorm_cmShift1DFun t hf.aestronglyMeasurable]
  exact hf

/-- The 1D Cameron–Martin shift linear isometry on `Lp ℂ 2 stdGauss1D`. -/
def cmShift1DMap (t : ℝ) : Lp ℂ 2 stdGauss1D →ₗᵢ[ℂ] Lp ℂ 2 stdGauss1D where
  toFun f := (memLp_cmShift1DFun t (Lp.memLp f)).toLp (cmShift1DFun t f)
  map_add' f g := by
    apply Lp.ext
    have hae_add : (fun x => (f + g : Lp ℂ 2 stdGauss1D) (x - 2 * t)) =ᵐ[stdGauss1D]
        fun x => (f : ℝ → ℂ) (x - 2 * t) + (g : ℝ → ℂ) (x - 2 * t) := by
      have hv : (f + g : Lp ℂ 2 stdGauss1D) =ᵐ[volume] fun x => (f : ℝ → ℂ) x + (g : ℝ → ℂ) x :=
        (Lp.coeFn_add f g).filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      have hshift := (measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving.ae hv
      exact hshift.filter_mono (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    filter_upwards [MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp (f + g))),
      Lp.coeFn_add ((memLp_cmShift1DFun t (Lp.memLp f)).toLp (cmShift1DFun t f))
        ((memLp_cmShift1DFun t (Lp.memLp g)).toLp (cmShift1DFun t g)),
      MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp g)), hae_add] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, cmShift1DFun, cmShift1DFun, cmShift1DFun, h5, mul_add]
  map_smul' c f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    have hae_smul : (fun x => (c • f : Lp ℂ 2 stdGauss1D) (x - 2 * t)) =ᵐ[stdGauss1D]
        fun x => c * (f : ℝ → ℂ) (x - 2 * t) := by
      have hv : (c • f : Lp ℂ 2 stdGauss1D) =ᵐ[volume] fun x => c * (f : ℝ → ℂ) x :=
        (Lp.coeFn_smul c f).filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      have hshift := (measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving.ae hv
      exact hshift.filter_mono (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    filter_upwards [MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp (c • f))),
      Lp.coeFn_smul c ((memLp_cmShift1DFun t (Lp.memLp f)).toLp (cmShift1DFun t f)),
      MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp f)), hae_smul] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, cmShift1DFun, cmShift1DFun, h4]
    ring
  norm_map' f := by
    change ‖(memLp_cmShift1DFun t (Lp.memLp f)).toLp (cmShift1DFun t f)‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp f))),
      eLpNorm_cmShift1DFun t (Lp.aestronglyMeasurable f)]

lemma cmShift1DMap_coeFn (t : ℝ) (f : Lp ℂ 2 stdGauss1D) :
    (cmShift1DMap t f : ℝ → ℂ) =ᵐ[stdGauss1D] cmShift1DFun t f :=
  MemLp.coeFn_toLp (memLp_cmShift1DFun t (Lp.memLp f))

lemma cmShift1DMap_comp (t s : ℝ) (f : Lp ℂ 2 stdGauss1D) :
    cmShift1DMap t (cmShift1DMap s f) = cmShift1DMap (t + s) f := by
  apply Lp.ext
  have hae : (fun x => (cmShift1DMap s f : ℝ → ℂ) (x - 2 * t)) =ᵐ[stdGauss1D]
      fun x => cmShift1DFun s f (x - 2 * t) := by
    have hv := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (cmShift1DMap_coeFn s f)
    have hshift := (measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving.ae hv
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) hshift
  filter_upwards [cmShift1DMap_coeFn t (cmShift1DMap s f), cmShift1DMap_coeFn (t + s) f, hae]
    with x h1 h2 h3
  rw [h1, h2, cmShift1DFun, h3, cmShift1DFun, cmShift1DFun, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1
    push_cast; ring
  · congr 1; ring

lemma cmShift1DMap_zero (f : Lp ℂ 2 stdGauss1D) : cmShift1DMap 0 f = f := by
  apply Lp.ext
  filter_upwards [cmShift1DMap_coeFn 0 f] with x hx
  simp [hx, cmShift1DFun]

/-- The 1D Cameron–Martin shift unitary equivalence on `Lp ℂ 2 stdGauss1D`. -/
def cmShift1D (t : ℝ) : Lp ℂ 2 stdGauss1D ≃ₗᵢ[ℂ] Lp ℂ 2 stdGauss1D :=
  LinearIsometryEquiv.ofLinearIsometry (cmShift1DMap t) (cmShift1DMap (-t)).toLinearMap
    (LinearMap.ext fun f => by
      change cmShift1DMap t (cmShift1DMap (-t) f) = f
      rw [cmShift1DMap_comp, add_neg_cancel, cmShift1DMap_zero])
    (LinearMap.ext fun f => by
      change cmShift1DMap (-t) (cmShift1DMap t f) = f
      rw [cmShift1DMap_comp, neg_add_cancel, cmShift1DMap_zero])

lemma cmShift1D_coeFn (t : ℝ) (f : Lp ℂ 2 stdGauss1D) :
    (cmShift1D t f : ℝ → ℂ) =ᵐ[stdGauss1D] cmShift1DFun t f :=
  cmShift1DMap_coeFn t f

/-- Action of `cmShift1D t` on 1D Wick exponentials:
`cmShift1D t (E_z) = exp(-t z - t² / 2) E_{z + t}`. -/
theorem cmShift1D_wickExp1D (t : ℝ) (z : ℂ) :
    cmShift1D t (wickExp1D z) = Complex.exp (-(t : ℂ) * z - (t : ℂ) ^ 2 / 2) • wickExp1D (z + t) := by
  apply Lp.ext
  have hae : (fun x => (wickExp1D z : ℝ → ℂ) (x - 2 * t)) =ᵐ[stdGauss1D]
      fun x => wickExp1DFun z (x - 2 * t) := by
    have hv := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (wickExp1D_coeFn z)
    have hshift := (measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving.ae hv
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) hshift
  filter_upwards [cmShift1D_coeFn t (wickExp1D z),
    Lp.coeFn_smul (Complex.exp (-(t : ℂ) * z - (t : ℂ) ^ 2 / 2)) (wickExp1D (z + t)),
    wickExp1D_coeFn (z + t), hae] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, cmShift1DFun, h4, wickExp1DFun, wickExp1DFun,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `cmShift1D t` is positivity preserving on `Lp ℂ 2 stdGauss1D`. -/
theorem cmShift1D_positivityPreserving (t : ℝ) {f : Lp ℂ 2 stdGauss1D}
    (hre : ∀ᵐ x ∂stdGauss1D, 0 ≤ ((f : ℝ → ℂ) x).re)
    (him : ∀ᵐ x ∂stdGauss1D, ((f : ℝ → ℂ) x).im = 0) :
    (∀ᵐ x ∂stdGauss1D, 0 ≤ ((cmShift1D t f : ℝ → ℂ) x).re) ∧
    (∀ᵐ x ∂stdGauss1D, ((cmShift1D t f : ℝ → ℂ) x).im = 0) := by
  have hre' : ∀ᵐ x ∂stdGauss1D, 0 ≤ ((f : ℝ → ℂ) (x - 2 * t)).re := by
    have hv := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hre
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero)
      ((measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving.ae hv)
  have him' : ∀ᵐ x ∂stdGauss1D, ((f : ℝ → ℂ) (x - 2 * t)).im = 0 := by
    have hv := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) him
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero)
      ((measurePreserving_sub_right volume (2 * t)).quasiMeasurePreserving.ae hv)
  constructor
  · filter_upwards [cmShift1D_coeFn t f, hre', him'] with x hx hrx _
    rw [hx, cmShift1DFun, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.exp_nonneg _) hrx
  · filter_upwards [cmShift1D_coeFn t f, him'] with x hx hix
    rw [hx, cmShift1DFun, ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, hix, mul_zero, add_zero]

/-! ### 6. 1D Ground-State Harmonic-Oscillator Unitary -/

private lemma quasiMeasurePreserving_mul_left_volume {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
  ⟨measurable_const_mul a, by rw [Real.map_volume_mul_left ha]; exact Measure.smul_absolutelyContinuous⟩

private lemma lintegral_comp_mul_left_volume {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f (a * x) = ENNReal.ofReal |a⁻¹| * ∫⁻ x : ℝ, f x := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  have h1 : ∫⁻ x : ℝ, f (e x) ∂volume = ∫⁻ y : ℝ, f y ∂(volume.map e) :=
    (lintegral_map_equiv f e).symm
  have hmap : volume.map e = ENNReal.ofReal |a⁻¹| • volume :=
    Real.map_volume_mul_left ha
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1

/-- Ground-state transformation `(U_ω F)(q) = (ω / π)^{1/4} exp(-ω q² / 2) F(√(2 ω) q)`. -/
def groundState1DFun (ω : ℝ) (F : ℝ → ℂ) (q : ℝ) : ℂ :=
  (((Real.sqrt (Real.sqrt (ω / Real.pi)) * Real.exp (-(ω * q ^ 2 / 2))) : ℝ) : ℂ) *
    F (Real.sqrt (2 * ω) * q)

/-- Inverse ground-state transformation `(U_ω⁻¹ g)(x) = (ω / π)^{-1/4} exp(x² / 4) g(x / √(2 ω))`. -/
def groundState1DInvFun (ω : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.exp (x ^ 2 / 4) : ℝ) : ℂ) *
    g ((Real.sqrt (2 * ω))⁻¹ * x)

private lemma aesm_groundState1DFun {ω : ℝ} (hω : 0 < ω) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F stdGauss1D) :
    AEStronglyMeasurable (groundState1DFun ω F) volume := by
  have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
  have hFv : AEStronglyMeasurable F volume :=
    hF.mono_ac (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hcomp : AEStronglyMeasurable (fun q => F (Real.sqrt (2 * ω) * q)) volume :=
    hFv.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left_volume hc_pos.ne')
  exact (by fun_prop : AEStronglyMeasurable
    (fun q : ℝ => (((Real.sqrt (Real.sqrt (ω / Real.pi)) * Real.exp (-(ω * q ^ 2 / 2))) : ℝ) : ℂ))
    volume).mul hcomp

private lemma aesm_groundState1DInvFun {ω : ℝ} (hω : 0 < ω) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (groundState1DInvFun ω g) stdGauss1D := by
  have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
  have hcomp : AEStronglyMeasurable (fun x => g ((Real.sqrt (2 * ω))⁻¹ * x)) stdGauss1D :=
    (hg.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_mul_left_volume (inv_ne_zero hc_pos.ne'))).mono_ac
      (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  exact (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => (((Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.exp (x ^ 2 / 4) : ℝ) : ℂ))
    stdGauss1D).mul hcomp

lemma eLpNorm_groundState1DFun {ω : ℝ} (hω : 0 < ω) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F stdGauss1D) :
    eLpNorm (groundState1DFun ω F) 2 volume = eLpNorm F 2 stdGauss1D := by
  have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (aesm_groundState1DFun hω hF),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat, gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable
      volume (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  congr 1
  let h : ℝ → ℝ≥0∞ := gaussianPDF 0 1 * fun x => ‖F x‖ₑ ^ (2 : ℝ)
  have hmul : ∫⁻ x, h x = ENNReal.ofReal (Real.sqrt (2 * ω)) * ∫⁻ q, h (Real.sqrt (2 * ω) * q) := by
    rw [lintegral_comp_mul_left_volume hc_pos.ne' h, ← mul_assoc,
      abs_of_pos (inv_pos.mpr hc_pos), ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  simp only [h, Pi.mul_apply, groundState1DFun, enorm_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
    gaussianPDF, stdGauss1D_pdf, ← ENNReal.ofReal_mul hc_pos.le]
  congr 1
  rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have hsq : (Real.sqrt (2 * ω) * q) ^ 2 / 2 = ω * q ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq]
  have hcoeff : Real.sqrt (ω / Real.pi) = Real.sqrt (2 * ω) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_div hω.le, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hexp : Real.exp ((2 : ℕ) * -(ω * q ^ 2 / 2)) = Real.exp (-(ω * q ^ 2)) := by
    congr 1; push_cast; ring
  rw [hcoeff, hexp, mul_assoc]

lemma memLp_groundState1DFun {ω : ℝ} (hω : 0 < ω) {F : ℝ → ℂ} (hF : MemLp F 2 stdGauss1D) :
    MemLp (groundState1DFun ω F) 2 volume := by
  rw [MemLp, eLpNorm_groundState1DFun hω hF.aestronglyMeasurable]
  exact hF

lemma eLpNorm_groundState1DInvFun {ω : ℝ} (hω : 0 < ω) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (groundState1DInvFun ω g) 2 stdGauss1D = eLpNorm g 2 volume := by
  have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (aesm_groundState1DInvFun hω hg),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable
      volume (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  congr 1
  have hpoint : ∀ x : ℝ, (gaussianPDF 0 1 * fun y => ‖groundState1DInvFun ω g y‖ₑ ^ (2 : ℝ)) x =
      ENNReal.ofReal (Real.sqrt (2 * ω))⁻¹ * ‖g ((Real.sqrt (2 * ω))⁻¹ * x)‖ₑ ^ (2 : ℝ) := by
    intro x
    simp only [Pi.mul_apply, groundState1DInvFun, enorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
      gaussianPDF, stdGauss1D_pdf, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_two, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (2 * (x ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2; ring
    have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (ω / Real.pi))⁻¹ =
        (Real.sqrt (2 * ω))⁻¹ := by
      rw [Real.sqrt_div hω.le, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hω).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          ((Real.sqrt (ω / Real.pi))⁻¹ * Real.exp (2 * (x ^ 2 / 4)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (ω / Real.pi))⁻¹) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (2 * (x ^ 2 / 4))) := by ring
      _ = (Real.sqrt (2 * ω))⁻¹ * 1 := by rw [hcoeff, hexp]
      _ = (Real.sqrt (2 * ω))⁻¹ := mul_one _
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_mul_left_volume (inv_ne_zero hc_pos.ne') (fun y => ‖g y‖ₑ ^ (2 : ℝ)),
    inv_inv, abs_of_pos hc_pos, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
    inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]

lemma memLp_groundState1DInvFun {ω : ℝ} (hω : 0 < ω) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (groundState1DInvFun ω g) 2 stdGauss1D := by
  rw [MemLp, eLpNorm_groundState1DInvFun hω hg.aestronglyMeasurable]
  exact hg

/-- Forward linear isometry `L²(ℝ, stdGauss1D) →ₗᵢ L²(ℝ, volume)` for frequency `ω > 0`. -/
def groundState1DMap (ω : ℝ) (hω : 0 < ω) :
    Lp ℂ 2 stdGauss1D →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun F := (memLp_groundState1DFun hω (Lp.memLp F)).toLp (groundState1DFun ω F)
  map_add' F G := by
    apply Lp.ext
    have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
    have hae : (fun q => (F + G : Lp ℂ 2 stdGauss1D) (Real.sqrt (2 * ω) * q)) =ᵐ[volume]
        fun q => (F : ℝ → ℂ) (Real.sqrt (2 * ω) * q) + (G : ℝ → ℂ) (Real.sqrt (2 * ω) * q) :=
      (quasiMeasurePreserving_mul_left_volume hc_pos.ne').ae
        ((Lp.coeFn_add F G).filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le)
    filter_upwards [MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp (F + G))),
      Lp.coeFn_add ((memLp_groundState1DFun hω (Lp.memLp F)).toLp (groundState1DFun ω F))
        ((memLp_groundState1DFun hω (Lp.memLp G)).toLp (groundState1DFun ω G)),
      MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp F)),
      MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp G)), hae] with q h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, groundState1DFun, groundState1DFun, groundState1DFun, h5, mul_add]
  map_smul' c F := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
    have hae : (fun q => (c • F : Lp ℂ 2 stdGauss1D) (Real.sqrt (2 * ω) * q)) =ᵐ[volume]
        fun q => c * (F : ℝ → ℂ) (Real.sqrt (2 * ω) * q) :=
      (quasiMeasurePreserving_mul_left_volume hc_pos.ne').ae
        ((Lp.coeFn_smul c F).filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le)
    filter_upwards [MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp (c • F))),
      Lp.coeFn_smul c ((memLp_groundState1DFun hω (Lp.memLp F)).toLp (groundState1DFun ω F)),
      MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp F)), hae] with q h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, groundState1DFun, groundState1DFun, h4]
    ring
  norm_map' F := by
    change ‖(memLp_groundState1DFun hω (Lp.memLp F)).toLp (groundState1DFun ω F)‖ = ‖F‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp F))),
      eLpNorm_groundState1DFun hω (Lp.aestronglyMeasurable F)]

lemma groundState1DMap_coeFn {ω : ℝ} (hω : 0 < ω) (F : Lp ℂ 2 stdGauss1D) :
    (groundState1DMap ω hω F : ℝ → ℂ) =ᵐ[volume] groundState1DFun ω F :=
  MemLp.coeFn_toLp (memLp_groundState1DFun hω (Lp.memLp F))

/-- Inverse linear isometry `L²(ℝ, volume) →ₗᵢ L²(ℝ, stdGauss1D)` for frequency `ω > 0`. -/
def groundState1DInvMap (ω : ℝ) (hω : 0 < ω) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 stdGauss1D where
  toFun g := (memLp_groundState1DInvFun hω (Lp.memLp g)).toLp (groundState1DInvFun ω g)
  map_add' g h := by
    apply Lp.ext
    have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
    have hae : (fun x => (g + h : Lp ℂ 2 (volume : Measure ℝ)) ((Real.sqrt (2 * ω))⁻¹ * x)) =ᵐ[stdGauss1D]
        fun x => (g : ℝ → ℂ) ((Real.sqrt (2 * ω))⁻¹ * x) + (h : ℝ → ℂ) ((Real.sqrt (2 * ω))⁻¹ * x) :=
      ((quasiMeasurePreserving_mul_left_volume (inv_ne_zero hc_pos.ne')).ae (Lp.coeFn_add g h)).filter_mono
        (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    filter_upwards [MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp (g + h))),
      Lp.coeFn_add ((memLp_groundState1DInvFun hω (Lp.memLp g)).toLp (groundState1DInvFun ω g))
        ((memLp_groundState1DInvFun hω (Lp.memLp h)).toLp (groundState1DInvFun ω h)),
      MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp g)),
      MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp h)), hae] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, groundState1DInvFun, groundState1DInvFun, groundState1DInvFun,
      h5, mul_add]
  map_smul' c g := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
    have hae : (fun x => (c • g : Lp ℂ 2 (volume : Measure ℝ)) ((Real.sqrt (2 * ω))⁻¹ * x)) =ᵐ[stdGauss1D]
        fun x => c * (g : ℝ → ℂ) ((Real.sqrt (2 * ω))⁻¹ * x) :=
      ((quasiMeasurePreserving_mul_left_volume (inv_ne_zero hc_pos.ne')).ae (Lp.coeFn_smul c g)).filter_mono
        (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    filter_upwards [MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp (c • g))),
      Lp.coeFn_smul c ((memLp_groundState1DInvFun hω (Lp.memLp g)).toLp (groundState1DInvFun ω g)),
      MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp g)), hae] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, groundState1DInvFun, groundState1DInvFun, h4]
    ring
  norm_map' g := by
    change ‖(memLp_groundState1DInvFun hω (Lp.memLp g)).toLp (groundState1DInvFun ω g)‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp g))),
      eLpNorm_groundState1DInvFun hω (Lp.aestronglyMeasurable g)]

lemma groundState1DInvMap_coeFn {ω : ℝ} (hω : 0 < ω) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (groundState1DInvMap ω hω g : ℝ → ℂ) =ᵐ[stdGauss1D] groundState1DInvFun ω g :=
  MemLp.coeFn_toLp (memLp_groundState1DInvFun hω (Lp.memLp g))

/-- Ground-state harmonic-oscillator unitary equivalence
`L²(ℝ, stdGauss1D) ≃ₗᵢ[ℂ] L²(ℝ, volume)` for frequency `ω > 0`. -/
def groundStateEquiv1D (ω : ℝ) (hω : 0 < ω) :
    Lp ℂ 2 stdGauss1D ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofLinearIsometry (groundState1DMap ω hω) (groundState1DInvMap ω hω).toLinearMap
    (LinearMap.ext fun g => by
      change groundState1DMap ω hω (groundState1DInvMap ω hω g) = g
      apply Lp.ext
      have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
      have hae : (fun q => (groundState1DInvMap ω hω g : ℝ → ℂ) (Real.sqrt (2 * ω) * q)) =ᵐ[volume]
          fun q => groundState1DInvFun ω g (Real.sqrt (2 * ω) * q) :=
        (quasiMeasurePreserving_mul_left_volume hc_pos.ne').ae
          ((groundState1DInvMap_coeFn hω g).filter_mono
            (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le)
      filter_upwards [groundState1DMap_coeFn hω (groundState1DInvMap ω hω g), hae] with q h1 h2
      rw [h1, groundState1DFun, h2, groundState1DInvFun, ← mul_assoc]
      have harg : (Real.sqrt (2 * ω))⁻¹ * (Real.sqrt (2 * ω) * q) = q := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      rw [harg]
      have hcoef : (Real.sqrt (Real.sqrt (ω / Real.pi)) * Real.exp (-(ω * q ^ 2 / 2))) *
          ((Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.exp ((Real.sqrt (2 * ω) * q) ^ 2 / 4)) = 1 := by
        have hpos : 0 < Real.sqrt (Real.sqrt (ω / Real.pi)) := by positivity
        have hsq : (Real.sqrt (2 * ω) * q) ^ 2 / 4 = ω * q ^ 2 / 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq]
        calc Real.sqrt (Real.sqrt (ω / Real.pi)) * Real.exp (-(ω * q ^ 2 / 2)) *
              ((Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.exp (ω * q ^ 2 / 2))
            = (Real.sqrt (Real.sqrt (ω / Real.pi)) * (Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹) *
              (Real.exp (-(ω * q ^ 2 / 2)) * Real.exp (ω * q ^ 2 / 2)) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hpos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ = 1 := mul_one 1
      rw [← Complex.ofReal_mul, hcoef, Complex.ofReal_one, one_mul])
    (LinearMap.ext fun F => by
      change groundState1DInvMap ω hω (groundState1DMap ω hω F) = F
      apply Lp.ext
      have hc_pos : 0 < Real.sqrt (2 * ω) := Real.sqrt_pos.mpr (by positivity)
      have hae : (fun x => (groundState1DMap ω hω F : ℝ → ℂ) ((Real.sqrt (2 * ω))⁻¹ * x)) =ᵐ[stdGauss1D]
          fun x => groundState1DFun ω F ((Real.sqrt (2 * ω))⁻¹ * x) :=
        ((quasiMeasurePreserving_mul_left_volume (inv_ne_zero hc_pos.ne')).ae
          (groundState1DMap_coeFn hω F)).filter_mono
            (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
      filter_upwards [groundState1DInvMap_coeFn hω (groundState1DMap ω hω F), hae] with x h1 h2
      rw [h1, groundState1DInvFun, h2, groundState1DFun, ← mul_assoc]
      have harg : Real.sqrt (2 * ω) * ((Real.sqrt (2 * ω))⁻¹ * x) = x := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      rw [harg]
      have hcoef : ((Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.exp (x ^ 2 / 4)) *
          (Real.sqrt (Real.sqrt (ω / Real.pi)) *
            Real.exp (-(ω * ((Real.sqrt (2 * ω))⁻¹ * x) ^ 2 / 2))) = 1 := by
        have hpos : 0 < Real.sqrt (Real.sqrt (ω / Real.pi)) := by positivity
        have hsq : ω * ((Real.sqrt (2 * ω))⁻¹ * x) ^ 2 / 2 = x ^ 2 / 4 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
          field_simp [hω.ne']
          ring
        rw [hsq]
        calc (Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.exp (x ^ 2 / 4) *
              (Real.sqrt (Real.sqrt (ω / Real.pi)) * Real.exp (-(x ^ 2 / 4)))
            = ((Real.sqrt (Real.sqrt (ω / Real.pi)))⁻¹ * Real.sqrt (Real.sqrt (ω / Real.pi))) *
              (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4))) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hpos.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ = 1 := mul_one 1
      rw [← Complex.ofReal_mul, hcoef, Complex.ofReal_one, one_mul])

/-- Harmonic-oscillator eigenvalue differential equation for the image of `hermiteFun n` under
`groundState1DFun ω`:
`½ (-g''(q) + ω² q² g(q) - ω g(q)) = n ω g(q)`. -/
theorem harmonicOscillator_eigenfunction_eq (ω : ℝ) (hω : 0 < ω) (n : ℕ) (q : ℝ) :
    let g := groundState1DFun ω (hermiteFun n)
    (1 / 2 : ℂ) * (-deriv (deriv g) q + ((ω ^ 2 * q ^ 2 - ω : ℝ) : ℂ) * g q) =
      ((n * ω : ℝ) : ℂ) * g q := by
  intro g
  let c : ℝ := Real.sqrt (Real.sqrt (ω / Real.pi)) * (Real.sqrt (n.factorial : ℝ))⁻¹
  let s : ℝ := Real.sqrt (2 * ω)
  let p : Polynomial ℝ := (Polynomial.hermite n).map (algebraMap ℤ ℝ)
  have hg_eq : g = fun y => ((c * Real.exp (-(ω * y ^ 2 / 2)) * p.eval (s * y) : ℝ) : ℂ) := by
    ext y
    simp only [g, groundState1DFun, hermiteFun, c, s, p, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
    push_cast; ring
  have hode : ∀ x : ℝ, (Polynomial.derivative (Polynomial.derivative p)).eval x -
      x * (Polynomial.derivative p).eval x + (n : ℝ) * p.eval x = 0 := by
    intro x
    have hpoly : Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n)) -
        Polynomial.X * Polynomial.derivative (Polynomial.hermite n) +
        (n : Polynomial ℤ) * Polynomial.hermite n = 0 := by
      cases n with
      | zero => simp [Polynomial.hermite_zero]
      | succ k =>
        rw [derivative_hermite_succ k, Polynomial.derivative_mul, Polynomial.derivative_natCast,
          zero_mul, zero_add]
        have hrec := Polynomial.hermite_succ k
        have : Polynomial.X * Polynomial.hermite k - Polynomial.derivative (Polynomial.hermite k) =
            Polynomial.hermite (k + 1) := hrec.symm
        calc ((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.derivative (Polynomial.hermite k) -
              Polynomial.X * (((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite k) +
              ((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite (k + 1)
            = ((k + 1 : ℕ) : Polynomial ℤ) *
              (Polynomial.hermite (k + 1) -
                (Polynomial.X * Polynomial.hermite k - Polynomial.derivative (Polynomial.hermite k))) := by
                ring
          _ = 0 := by rw [this, sub_self, mul_zero]
    have hmap := congrArg (fun q : Polynomial ℤ => (q.map (algebraMap ℤ ℝ)).eval x) hpoly
    simpa [p, Polynomial.derivative_map] using hmap
  have hderiv1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => c * Real.exp (-(ω * y ^ 2 / 2)) * p.eval (s * y))
      (c * Real.exp (-(ω * y ^ 2 / 2)) *
        (s * (Polynomial.derivative p).eval (s * y) - ω * y * p.eval (s * y))) y := by
    intro y
    have hE : HasDerivAt (fun y : ℝ => c * Real.exp (-(ω * y ^ 2 / 2)))
        (c * (Real.exp (-(ω * y ^ 2 / 2)) * (-(ω * y)))) y := by
      have hp : HasDerivAt (fun y : ℝ => -(ω * y ^ 2 / 2)) (-(ω * y)) y := by
        have h1 := ((hasDerivAt_pow 2 y).const_mul ω).div_const 2 |>.neg
        convert h1 using 1; ring
      exact (hp.exp).const_mul c
    have hP : HasDerivAt (fun y : ℝ => p.eval (s * y))
        ((Polynomial.derivative p).eval (s * y) * s) y := by
      have hlin : HasDerivAt (fun y : ℝ => s * y) s y := by simpa using (hasDerivAt_id y).const_mul s
      exact (p.hasDerivAt (s * y)).comp y hlin
    convert hE.mul hP using 1
    ring
  have hderiv2 : HasDerivAt
      (fun y : ℝ => c * Real.exp (-(ω * y ^ 2 / 2)) *
        (s * (Polynomial.derivative p).eval (s * y) - ω * y * p.eval (s * y)))
      (c * Real.exp (-(ω * q ^ 2 / 2)) *
        (s ^ 2 * (Polynomial.derivative (Polynomial.derivative p)).eval (s * q) -
          2 * ω * s * q * (Polynomial.derivative p).eval (s * q) +
          (ω ^ 2 * q ^ 2 - ω) * p.eval (s * q))) q := by
    have hE : HasDerivAt (fun y : ℝ => c * Real.exp (-(ω * y ^ 2 / 2)))
        (c * (Real.exp (-(ω * q ^ 2 / 2)) * (-(ω * q)))) q := by
      have hp : HasDerivAt (fun y : ℝ => -(ω * y ^ 2 / 2)) (-(ω * q)) q := by
        have h1 := ((hasDerivAt_pow 2 q).const_mul ω).div_const 2 |>.neg
        convert h1 using 1; ring
      exact (hp.exp).const_mul c
    have hlin : HasDerivAt (fun y : ℝ => s * y) s q := by simpa using (hasDerivAt_id q).const_mul s
    have hP0 : HasDerivAt (fun y : ℝ => p.eval (s * y))
        ((Polynomial.derivative p).eval (s * q) * s) q := (p.hasDerivAt (s * q)).comp q hlin
    have hP1 : HasDerivAt (fun y : ℝ => (Polynomial.derivative p).eval (s * y))
        ((Polynomial.derivative (Polynomial.derivative p)).eval (s * q) * s) q :=
      ((Polynomial.derivative p).hasDerivAt (s * q)).comp q hlin
    have hQ : HasDerivAt (fun y : ℝ => ω * y) ω q := by simpa using (hasDerivAt_id q).const_mul ω
    have hR : HasDerivAt
        (fun y : ℝ => s * (Polynomial.derivative p).eval (s * y) - ω * y * p.eval (s * y))
        (s * ((Polynomial.derivative (Polynomial.derivative p)).eval (s * q) * s) -
          (ω * p.eval (s * q) + ω * q * ((Polynomial.derivative p).eval (s * q) * s))) q :=
      (hP1.const_mul s).fun_sub (hQ.fun_mul hP0)
    convert hE.fun_mul hR using 1
    ring
  have hdg : deriv g = fun y =>
      (((c * Real.exp (-(ω * y ^ 2 / 2)) *
        (s * (Polynomial.derivative p).eval (s * y) - ω * y * p.eval (s * y))) : ℝ) : ℂ) := by
    ext y
    rw [hg_eq]
    exact ((hderiv1 y).ofReal_comp).deriv
  have hddg : deriv (deriv g) q =
      (((c * Real.exp (-(ω * q ^ 2 / 2)) *
        (s ^ 2 * (Polynomial.derivative (Polynomial.derivative p)).eval (s * q) -
          2 * ω * s * q * (Polynomial.derivative p).eval (s * q) +
          (ω ^ 2 * q ^ 2 - ω) * p.eval (s * q))) : ℝ) : ℂ) := by
    rw [hdg]
    exact (hderiv2.ofReal_comp).deriv
  rw [hddg, hg_eq]
  dsimp only
  have hs2 : s ^ 2 = 2 * ω := Real.sq_sqrt (by positivity)
  have hode_q := hode (s * q)
  have hreal : (1 / 2 : ℝ) *
      (-(c * Real.exp (-(ω * q ^ 2 / 2)) *
        (s ^ 2 * (Polynomial.derivative (Polynomial.derivative p)).eval (s * q) -
          2 * ω * s * q * (Polynomial.derivative p).eval (s * q) +
          (ω ^ 2 * q ^ 2 - ω) * p.eval (s * q))) +
       (ω ^ 2 * q ^ 2 - ω) * (c * Real.exp (-(ω * q ^ 2 / 2)) * p.eval (s * q))) =
      (n * ω) * (c * Real.exp (-(ω * q ^ 2 / 2)) * p.eval (s * q)) := by
    rw [hs2]
    linear_combination -ω * c * Real.exp (-(ω * q ^ 2 / 2)) * hode_q
  have hcomplex := congrArg (fun r : ℝ => (r : ℂ)) hreal
  push_cast at hcomplex ⊢
  exact hcomplex

/-! ### 7. 1D Annihilation Operator and Indicator Regularity -/

/-- Domain predicate for the 1D annihilation operator `a = ∂_x` on `L²(ℝ, stdGauss1D)`:
`∑' n, n * ‖⟪e_n, f⟫‖² < ∞`. -/
def InAnnihilate1DDomain (f : Lp ℂ 2 stdGauss1D) : Prop :=
  Summable (fun n : ℕ => (n : ℝ) * ‖⟪hermiteBasis n, f⟫_ℂ‖ ^ 2)

open Classical in
/-- The 1D annihilation operator `a` on `Lp ℂ 2 stdGauss1D` (defined as `0` outside its domain). -/
def annihilate1D (f : Lp ℂ 2 stdGauss1D) : Lp ℂ 2 stdGauss1D :=
  if h : InAnnihilate1DDomain f then
    hermiteBasis.repr.symm
      ⟨fun n => (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪hermiteBasis (n + 1), f⟫_ℂ, by
        apply memℓp_gen
        have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖⟪hermiteBasis (n + 1), f⟫_ℂ‖ ^ 2) :=
          (summable_nat_add_iff 1).mpr h
        refine hshift.congr fun n => ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]⟩
  else 0

lemma inner_hermiteBasis_annihilate1D {f : Lp ℂ 2 stdGauss1D} (hf : InAnnihilate1DDomain f) (n : ℕ) :
    ⟪hermiteBasis n, annihilate1D f⟫_ℂ =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ⟪hermiteBasis (n + 1), f⟫_ℂ := by
  simp only [annihilate1D, dite_eq_left hf]
  rw [← hermiteBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Weak integration-by-parts characterization of `annihilate1D` against compactly supported `C¹`
test functions: `∫ (x φ(x) - φ'(x)) f(x) dγ = ∫ φ(x) (a f)(x) dγ`. -/
theorem integral_annihilate1D_test {f : Lp ℂ 2 stdGauss1D} (hf : InAnnihilate1DDomain f)
    {φ φ' : ℝ → ℂ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ_meas : Continuous φ) (hφ'_meas : Continuous φ') (hsupp : HasCompactSupport φ) :
    ∫ x, ((x : ℂ) * φ x - φ' x) * (f : ℝ → ℂ) x ∂stdGauss1D =
      ∫ x, φ x * (annihilate1D f : ℝ → ℂ) x ∂stdGauss1D := by
  have hsupp' : HasCompactSupport φ' := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    by_contra hnot
    have hzero : φ =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd0 : deriv φ x = 0 := by
      rw [hzero.deriv_eq]
      simp
    exact hx (by rwa [← (hφ x).deriv])
  obtain ⟨Cφ, hCφ⟩ := hsupp.exists_bound_of_continuous hφ_meas
  obtain ⟨Cφ', hCφ'⟩ := hsupp'.exists_bound_of_continuous hφ'_meas
  have hφ_memLp : MemLp (fun x : ℝ => starRingEnd ℂ (φ x)) 2 stdGauss1D :=
    MemLp.of_bound (by fun_prop) Cφ (ae_of_all _ fun x => by simpa using hCφ x)
  have hψ_memLp : MemLp (fun x : ℝ => starRingEnd ℂ ((x : ℂ) * φ x - φ' x)) 2 stdGauss1D := by
    have h1 : MemLp (fun x : ℝ => (x : ℂ) * φ x) 2 stdGauss1D := by
      have hx : MemLp (fun x : ℝ => (x : ℂ)) 2 stdGauss1D := by
        simpa using memLp_aeval_stdGauss1D Polynomial.X
      refine (hx.const_mul (Cφ : ℂ)).mono (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real Cφ,
        Real.norm_of_nonneg (le_trans (norm_nonneg (φ 0)) (hCφ 0)), mul_comm Cφ]
      exact mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg (x : ℂ))
    have h2 : MemLp φ' 2 stdGauss1D :=
      MemLp.of_bound hφ'_meas.aestronglyMeasurable Cφ' (ae_of_all _ hCφ')
    exact (h1.sub h2).mono (by fun_prop) (ae_of_all _ fun x => by
      simpa using (Complex.norm_conj ((x : ℂ) * φ x - φ' x)).le)
  let vφ : Lp ℂ 2 stdGauss1D := hφ_memLp.toLp _
  let vψ : Lp ℂ 2 stdGauss1D := hψ_memLp.toLp _
  have hbasis : ∀ n : ℕ, ⟪vψ, hermiteBasis n⟫_ℂ =
      if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * ⟪vφ, hermiteBasis (n - 1)⟫_ℂ := by
    intro n
    rw [coe_hermiteBasis, L2.inner_def]
    have hL : ∫ x, ⟪(vψ : ℝ → ℂ) x, (hermiteVec n : ℝ → ℂ) x⟫_ℂ ∂stdGauss1D =
        ∫ x, ((x : ℂ) * φ x - φ' x) * hermiteFun n x ∂stdGauss1D := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hψ_memLp, hermiteVec_coeFn n] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, RingHomCompTriple.comp_apply]
      simp [mul_comm]
    rw [hL]
    have hH_deriv : ∀ x : ℝ, HasDerivAt (hermiteFun n)
        (if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * hermiteFun (n - 1) x) x := by
      intro x
      cases n with
      | zero =>
        simp only [↓reduceIte]
        have h0 : hermiteFun 0 = fun _ => (1 : ℂ) := by
          ext y; simp [hermiteFun, Polynomial.hermite_zero]
        rw [h0]
        exact hasDerivAt_const x (1 : ℂ)
      | succ k =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hp := ((Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ)).hasDerivAt x |>.ofReal_comp
        have hsc := hp.const_mul ((Real.sqrt ((k + 1).factorial : ℝ))⁻¹ : ℂ)
        convert hsc using 1
        · ext y
          simp [hermiteFun, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        · rw [Polynomial.derivative_map, derivative_hermite_succ k]
          simp only [hermiteFun, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.eval_mul,
            Polynomial.eval_natCast, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
            Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
          push_cast
          have hk : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hk]
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
          push_cast; ring
    have hmul_int : ∀ (u w : ℝ → ℂ), MemLp u 2 stdGauss1D → MemLp w 2 stdGauss1D →
        Integrable (fun x => u x * w x) stdGauss1D := fun u w hu hw => hu.integrable_mul hw
    have hφ_lp : MemLp φ 2 stdGauss1D :=
      MemLp.of_bound hφ_meas.aestronglyMeasurable Cφ (ae_of_all _ hCφ)
    have hφ'_lp : MemLp φ' 2 stdGauss1D :=
      MemLp.of_bound hφ'_meas.aestronglyMeasurable Cφ' (ae_of_all _ hCφ')
    have hxφ_lp : MemLp (fun x : ℝ => (x : ℂ) * φ x) 2 stdGauss1D := by
      have hx : MemLp (fun x : ℝ => (x : ℂ)) 2 stdGauss1D := by
        simpa using memLp_aeval_stdGauss1D Polynomial.X
      refine (hx.const_mul (Cφ : ℂ)).mono (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real Cφ,
        Real.norm_of_nonneg (le_trans (norm_nonneg (φ 0)) (hCφ 0)), mul_comm Cφ]
      exact mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg (x : ℂ))
    have hH'_lp : MemLp (fun x => if n = 0 then (0 : ℂ) else (Real.sqrt (n : ℝ) : ℂ) * hermiteFun (n - 1) x)
        2 stdGauss1D := by
      split_ifs
      · exact memLp_const 0
      · exact (memLp_hermiteFun (n - 1)).const_mul _
    have hibp := gaussian_ibp_complex
      (u := hermiteFun n)
      (u' := fun x => if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ) * hermiteFun (n - 1) x)
      (v := φ) (v' := φ')
      hH_deriv hφ
      (hmul_int _ _ (memLp_hermiteFun n) hφ_lp)
      (hmul_int _ _ hH'_lp hφ_lp)
      (hmul_int _ _ (memLp_hermiteFun n) hφ'_lp)
      (hmul_int _ _ (memLp_hermiteFun n) hxφ_lp)
    have hswap : ∫ x, ((x : ℂ) * φ x - φ' x) * hermiteFun n x ∂stdGauss1D =
        ∫ x, hermiteFun n x * ((x : ℂ) * φ x - φ' x) ∂stdGauss1D := by
      congr 1; ext x; ring
    rw [hswap, ← hibp]
    split_ifs with hn
    · simp
    · rw [L2.inner_def]
      have hR : ∫ x, (Real.sqrt (n : ℝ) : ℂ) * hermiteFun (n - 1) x * φ x ∂stdGauss1D =
          (Real.sqrt (n : ℝ) : ℂ) * ∫ x, ⟪(vφ : ℝ → ℂ) x, (hermiteVec (n - 1) : ℝ → ℂ) x⟫_ℂ ∂stdGauss1D := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hφ_memLp, hermiteVec_coeFn (n - 1)] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, RingHomCompTriple.comp_apply]
        simp only [RingHom.id_apply]
        ring
      exact hR
  have hparseval_L : ∫ x, ((x : ℂ) * φ x - φ' x) * (f : ℝ → ℂ) x ∂stdGauss1D = ⟪vψ, f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hψ_memLp] with x hx
    rw [hx, RCLike.inner_apply, RingHomCompTriple.comp_apply]
    simp [mul_comm]
  have hparseval_R : ∫ x, φ x * (annihilate1D f : ℝ → ℂ) x ∂stdGauss1D = ⟪vφ, annihilate1D f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hφ_memLp] with x hx
    rw [hx, RCLike.inner_apply, RingHomCompTriple.comp_apply]
    simp [mul_comm]
  rw [hparseval_L, hparseval_R]
  have hsum_L : HasSum (fun n : ℕ => ⟪vψ, hermiteBasis n⟫_ℂ * ⟪hermiteBasis n, f⟫_ℂ) ⟪vψ, f⟫_ℂ := by
    have h := hermiteBasis.hasSum_inner_mul_inner vψ f
    simpa [mul_comm] using h
  have hsum_R : HasSum (fun n : ℕ => ⟪vφ, hermiteBasis n⟫_ℂ * ⟪hermiteBasis n, annihilate1D f⟫_ℂ)
      ⟪vφ, annihilate1D f⟫_ℂ := by
    have h := hermiteBasis.hasSum_inner_mul_inner vφ (annihilate1D f)
    simpa [mul_comm] using h
  have hshift : HasSum (fun n : ℕ => ⟪vψ, hermiteBasis (n + 1)⟫_ℂ * ⟪hermiteBasis (n + 1), f⟫_ℂ)
      ⟪vψ, f⟫_ℂ := by
    have h0 : ⟪vψ, hermiteBasis 0⟫_ℂ * ⟪hermiteBasis 0, f⟫_ℂ = 0 := by
      rw [hbasis 0]; simp
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum_L
    simp only [Finset.sum_range_one] at h1
    rwa [h0, sub_zero] at h1
  have hEq : (fun n : ℕ => ⟪vψ, hermiteBasis (n + 1)⟫_ℂ * ⟪hermiteBasis (n + 1), f⟫_ℂ) =
      (fun n : ℕ => ⟪vφ, hermiteBasis n⟫_ℂ * ⟪hermiteBasis n, annihilate1D f⟫_ℂ) := by
    ext n
    rw [hbasis (n + 1), inner_hermiteBasis_annihilate1D hf n]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring
  rw [hEq] at hshift
  exact hshift.unique hsum_R

/-- Elementary compactly supported `C¹` bump function on `[-1, 1]` with integral `16 / 15`. -/
private def bump1D (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 - x ^ 2) ^ 2 else 0

private def bump1D' (x : ℝ) : ℝ :=
  if |x| ≤ 1 then -4 * x * (1 - x ^ 2) else 0

private lemma hasDerivAt_bump1D (x : ℝ) : HasDerivAt bump1D (bump1D' x) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hmem : {y : ℝ | |y| < 1} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have heq_nhds : bump1D =ᶠ[𝓝 x] fun y => (1 - y ^ 2) ^ 2 := by
      filter_upwards [hmem] with y hy
      simp [bump1D, hy.le]
    have hd : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ 2) (-4 * x * (1 - x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x) using 1
        ring
      convert h1.pow 2 using 1; ring
    rw [bump1D', ite_eq_left hlt.le]
    exact hd.congr_of_eventuallyEq heq_nhds
  · have hx2 : x ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hval : bump1D x = 0 := by simp [bump1D, heq, hx2]
    have hdval : bump1D' x = 0 := by simp [bump1D', heq, hx2]
    rw [hdval, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    have h1 : {y : ℝ | |y - x| < min 1 (c / 9)} ∈ 𝓝 x :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
        (by simp [hc])
    filter_upwards [h1] with y hy
    rw [hval, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hle : |y| ≤ 1
    · simp only [bump1D, ite_eq_left hle]
      have hsub : 1 - y ^ 2 = (x - y) * (x + y) := by linear_combination -hx2
      have hxy : |x + y| ≤ 2 := by
        calc |x + y| ≤ |x| + |y| := abs_add_le x y
          _ ≤ 1 + 1 := add_le_add heq.le hle
          _ = 2 := by norm_num
      have hltc : |y - x| < c / 9 := lt_of_lt_of_le hy (min_le_right _ _)
      have habs : |(1 - y ^ 2) ^ 2| ≤ 4 * |y - x| ^ 2 := by
        rw [hsub, mul_pow, abs_mul, abs_pow, abs_pow, abs_sub_comm]
        have h4 : |x + y| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (x + y)]
        nlinarith [sq_nonneg |y - x|]
      calc |(1 - y ^ 2) ^ 2| ≤ 4 * |y - x| ^ 2 := habs
        _ = (4 * |y - x|) * |y - x| := by ring
        _ ≤ c * |y - x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          linarith
    · simp only [bump1D, ite_eq_right hle, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg _)
  · have hmem : {y : ℝ | 1 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have heq_nhds : bump1D =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hmem] with y hy
      simp [bump1D, not_le.mpr hy]
    rw [bump1D', ite_eq_right (not_le.mpr hgt)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq_nhds

private lemma continuous_bump1D' : Continuous bump1D' := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hmem : {y : ℝ | |y| < 1} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    exact (by fun_prop : ContinuousAt (fun y : ℝ => -4 * y * (1 - y ^ 2)) x).congr
      (by filter_upwards [hmem] with y hy; simp [bump1D', hy.le])
  · have hx2 : x ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hval : bump1D' x = 0 := by simp [bump1D', heq, hx2]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun y : ℝ => -4 * y * (1 - y ^ 2)) x := by fun_prop
    have h0 : -4 * x * (1 - x ^ 2) = 0 := by rw [hx2]; ring
    have hnhds := (Metric.tendsto_nhds.mp (h0 ▸ hcont.tendsto)) ε hε
    filter_upwards [hnhds] with y hy
    by_cases hle : |y| ≤ 1
    · simpa [bump1D', ite_eq_left hle] using hy
    · simpa [bump1D', ite_eq_right hle] using hε
  · have hmem : {y : ℝ | 1 < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [hmem] with y hy; simp [bump1D', not_le.mpr hy])

private lemma hasCompactSupport_bump1D : HasCompactSupport bump1D := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
  intro x hx
  by_contra hnot
  have hgt : ¬ |x| ≤ 1 := fun h => hnot (abs_le.mp h)
  exact hx (by simp [bump1D, hgt])

private lemma integral_bump1D : ∫ x : ℝ, bump1D x = 16 / 15 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1 : ℝ) 1) (fun x hx => by
    by_cases hle : |x| ≤ 1
    · have hx1 : x = -1 := by
        have := abs_le.mp hle
        rcases eq_or_lt_of_le this.1 with h | h
        · exact h.symm
        · exfalso; exact hx ⟨h, this.2⟩
      simp [bump1D, hx1]
    · simp [bump1D, hle])]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, bump1D x = 1 - 2 * x ^ 2 + x ^ 4 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [bump1D, ite_eq_left (abs_le.mpr hx)]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hanti : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y - 2 / 3 * y ^ 3 + 1 / 5 * y ^ 5) (1 - 2 * x ^ 2 + x ^ 4) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h3 : HasDerivAt (fun y : ℝ => 2 / 3 * y ^ 3) (2 / 3 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
    have h5 : HasDerivAt (fun y : ℝ => 1 / 5 * y ^ 5) (1 / 5 * (5 * x ^ 4)) x := by
      simpa using (hasDerivAt_pow 5 x).const_mul (1 / 5 : ℝ)
    convert (h1.fun_sub h3).fun_add h5 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((by fun_prop : Continuous fun x : ℝ => 1 - 2 * x ^ 2 + x ^ 4).intervalIntegrable _ _)]
  norm_num

/-- Helper: product of a compactly supported continuous function with a locally integrable
function is integrable on `ℝ`. -/
private lemma integrable_mul_of_locallyIntegrable {F ρ : ℝ → ℂ}
    (hF : LocallyIntegrable F volume) (hρc : Continuous ρ) (hρs : HasCompactSupport ρ) :
    Integrable (fun x => ρ x * F x) volume := by
  obtain ⟨C, hC⟩ := hρs.exists_bound_of_continuous hρc
  have hOn : IntegrableOn (fun x => ρ x * F x) (tsupport ρ) volume :=
    ((hF.integrableOn_isCompact hρs.isCompact).norm.const_mul C).mono'
      (hρc.aestronglyMeasurable.mul hF.aestronglyMeasurable.restrict)
      (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  exact (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left ρ F).trans (subset_tsupport ρ))).mp hOn

/-- Integration by parts for the primitive `G(x) = ∫_0^x g(t) dt` of a locally integrable function
against a compactly supported `C¹` test function `ψ`. -/
private lemma primitive_ibp_of_locallyIntegrable {g : ℝ → ℂ} (hg_loc : LocallyIntegrable g volume)
    {ψ ψ' : ℝ → ℂ} (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψc : Continuous ψ)
    (hψ'c : Continuous ψ') (hsupp : HasCompactSupport ψ) :
    ∫ x : ℝ, ψ' x * (∫ t in (0 : ℝ)..x, g t) = -∫ x : ℝ, ψ x * g x := by
  let G : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive
      (fun a b => (hg_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
  obtain ⟨R, hRpos, hRsupp⟩ : ∃ R : ℝ, 0 < R ∧ Function.support ψ ⊆ Set.Ioo (-R) R := by
    obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max M 0 + 1, by positivity, fun x hx => ?_⟩
    have hmem : x ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport ψ hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have := abs_le.mp hmem
    constructor <;> linarith [le_max_left M 0, le_max_right M 0]
  have hψ_zero : ∀ x, R ≤ |x| → ψ x = 0 := fun x hx => by
    by_contra hne
    have hmem := hRsupp hne
    have : |x| < R := abs_lt.mpr hmem
    linarith
  have hψ'_zero : ∀ x, R < |x| → ψ' x = 0 := fun x hx => by
    have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hψ_zero y hy.le
    rw [← (hψ x).deriv, hev.deriv_eq]; simp
  have hψR : ψ R = 0 := hψ_zero R (by rw [abs_of_pos hRpos])
  have hψnegR : ψ (-R) = 0 := hψ_zero (-R) (by rw [abs_neg, abs_of_pos hRpos])
  have hL_eq : ∫ x : ℝ, ψ' x * G x =
      (∫ x in Set.Ioc (0 : ℝ) R, ψ' x * ∫ t in Set.Ioc (0 : ℝ) x, g t) -
      (∫ x in Set.Ioc (-R) (0 : ℝ), ψ' x * ∫ t in Set.Ioc x (0 : ℝ), g t) := by
    have houtside : ∀ x ∉ Set.Ioc (-R) R, ψ' x * G x = 0 := fun x hx => by
      by_cases hlt : R < |x|
      · rw [hψ'_zero x hlt, zero_mul]
      · have hle : |x| ≤ R := not_lt.mp hlt
        have hxR : x = -R := by
          rcases eq_or_lt_of_le (abs_le.mp hle).1 with h | h
          · exact h.symm
          · exfalso; exact hx ⟨h, (abs_le.mp hle).2⟩
        have hlim : Tendsto ψ' (𝓝[<] (-R)) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y (hy : y < -R)
          exact (hψ'_zero y (by rw [abs_of_neg (by linarith)]; linarith)).symm
        have h0 : ψ' (-R) = 0 :=
          tendsto_nhds_unique (hψ'c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
        rw [hxR, h0, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtside]
    have hunion : Set.Ioc (-R) R = Set.Ioc (-R) 0 ∪ Set.Ioc 0 R :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hRpos.le).symm
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hψ'c.fun_mul hG_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((hψ'c.fun_mul hG_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    have hpos_part : ∫ x in Set.Ioc (0 : ℝ) R, ψ' x * G x =
        ∫ x in Set.Ioc (0 : ℝ) R, ψ' x * ∫ t in Set.Ioc (0 : ℝ) x, g t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [show G x = ∫ t in (0 : ℝ)..x, g t from rfl, intervalIntegral.integral_of_le hx.1.le]
    have hneg_part : ∫ x in Set.Ioc (-R) (0 : ℝ), ψ' x * G x =
        -(∫ x in Set.Ioc (-R) (0 : ℝ), ψ' x * ∫ t in Set.Ioc x (0 : ℝ), g t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [show G x = ∫ t in (0 : ℝ)..x, g t from rfl, intervalIntegral.integral_of_ge hx.2]
      ring
    rw [hpos_part, hneg_part]
    ring
  have hfub_pos : ∫ x in Set.Ioc (0 : ℝ) R, ψ' x * ∫ t in Set.Ioc (0 : ℝ) x, g t =
      -(∫ t in Set.Ioc (0 : ℝ) R, ψ t * g t) := by
    let T : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    have hT : MeasurableSet T := isClosed_le continuous_snd continuous_fst |>.measurableSet
    have hint_prod : Integrable (fun p : ℝ × ℝ => T.indicator (fun p => ψ' p.1 * g p.2) p)
        ((volume.restrict (Set.Ioc 0 R)).prod (volume.restrict (Set.Ioc 0 R))) := by
      refine (Integrable.mul_prod
        (hψ'c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hg_loc.integrableOn_isCompact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)).indicator hT
    have hL : ∫ x in Set.Ioc (0 : ℝ) R, ψ' x * ∫ t in Set.Ioc (0 : ℝ) x, g t =
        ∫ x in Set.Ioc (0 : ℝ) R, ∫ t in Set.Ioc (0 : ℝ) R,
          T.indicator (fun p => ψ' p.1 * g p.2) (x, t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [← integral_const_mul]
      have hsub : Set.Ioc (0 : ℝ) x = Set.Ioc 0 R ∩ Set.Iic x := by
        ext t; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
        exact ⟨fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [hsub, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      simp only [T, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
    rw [hL, integral_integral_swap hint_prod]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hinner : ∫ x in Set.Ioc (0 : ℝ) R, T.indicator (fun p => ψ' p.1 * g p.2) (x, t) =
        (∫ x in Set.Ioc t R, ψ' x) * g t := by
      rw [← integral_mul_const]
      have hae : (fun x => T.indicator (fun p => ψ' p.1 * g p.2) (x, t)) =ᵐ[volume.restrict (Set.Ioc 0 R)]
          (Set.Ioi t).indicator (fun x => ψ' x * g t) := by
        have hne : ∀ᵐ x ∂volume, x ≠ t := ae_iff.mpr (by simp)
        filter_upwards [ae_restrict_of_ae hne] with x hxt
        by_cases hlt : t < x
        · simp [T, Set.indicator, hlt, hlt.le]
        · have hnotle : ¬ t ≤ x := fun h => hlt (lt_of_le_of_ne h hxt.symm)
          simp [T, Set.indicator, hlt, hnotle]
      rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi]
      have hinter : Set.Ioc (0 : ℝ) R ∩ Set.Ioi t = Set.Ioc t R := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [hinter]
    rw [hinner, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hψ x)
        (hψ'c.intervalIntegrable _ _), hψR, zero_sub]
    ring
  have hfub_neg : ∫ x in Set.Ioc (-R) (0 : ℝ), ψ' x * ∫ t in Set.Ioc x (0 : ℝ), g t =
      ∫ t in Set.Ioc (-R) (0 : ℝ), ψ t * g t := by
    let T : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
    have hT : MeasurableSet T := isClosed_le continuous_fst continuous_snd |>.measurableSet
    have hint_prod : Integrable (fun p : ℝ × ℝ => T.indicator (fun p => ψ' p.1 * g p.2) p)
        ((volume.restrict (Set.Ioc (-R) 0)).prod (volume.restrict (Set.Ioc (-R) 0))) := by
      refine (Integrable.mul_prod
        (hψ'c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hg_loc.integrableOn_isCompact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)).indicator hT
    have hL : ∫ x in Set.Ioc (-R) (0 : ℝ), ψ' x * ∫ t in Set.Ioc x (0 : ℝ), g t =
        ∫ x in Set.Ioc (-R) (0 : ℝ), ∫ t in Set.Ioc (-R) (0 : ℝ),
          T.indicator (fun p => ψ' p.1 * g p.2) (x, t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [← integral_const_mul]
      have hae : (fun t => T.indicator (fun p => ψ' p.1 * g p.2) (x, t)) =ᵐ[volume.restrict (Set.Ioc (-R) 0)]
          (Set.Ioi x).indicator (fun t => ψ' x * g t) := by
        have hne : ∀ᵐ t ∂volume, t ≠ x := ae_iff.mpr (by simp)
        filter_upwards [ae_restrict_of_ae hne] with t htx
        by_cases hlt : x < t
        · simp [T, Set.indicator, hlt, hlt.le]
        · have hnotle : ¬ x ≤ t := fun h => hlt (lt_of_le_of_ne h htx.symm)
          simp [T, Set.indicator, hlt, hnotle]
      rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi]
      have hinter : Set.Ioc (-R) (0 : ℝ) ∩ Set.Ioi x = Set.Ioc x 0 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [hinter]
    rw [hL, integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hinner : ∫ x in Set.Ioc (-R) (0 : ℝ), T.indicator (fun p => ψ' p.1 * g p.2) (x, t) =
        (∫ x in Set.Ioc (-R) t, ψ' x) * g t := by
      rw [← integral_mul_const]
      have hinter : Set.Ioc (-R) (0 : ℝ) ∩ Set.Iic t = Set.Ioc (-R) t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
      rw [← hinter, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [T, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
    rw [hinner, ← intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hψ x)
        (hψ'c.intervalIntegrable _ _), hψnegR, sub_zero]
  have hR_eq : ∫ x : ℝ, ψ x * g x =
      (∫ t in Set.Ioc (-R) (0 : ℝ), ψ t * g t) + (∫ t in Set.Ioc (0 : ℝ) R, ψ t * g t) := by
    have houtside : ∀ x ∉ Set.Ioc (-R) R, ψ x * g x = 0 := fun x hx => by
      by_cases hle : R ≤ |x|
      · rw [hψ_zero x hle, zero_mul]
      · exfalso
        have := abs_lt.mp (not_le.mp hle)
        exact hx ⟨this.1, this.2.le⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtside]
    have hunion : Set.Ioc (-R) R = Set.Ioc (-R) 0 ∪ Set.Ioc 0 R :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hRpos.le).symm
    have hint_ψg : IntegrableOn (fun t => ψ t * g t) (Set.Icc (-R) R) volume := by
      obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hψc
      exact ((hg_loc.integrableOn_isCompact isCompact_Icc).norm.const_mul C).mono'
        (hψc.aestronglyMeasurable.mul hg_loc.aestronglyMeasurable.restrict)
        (ae_of_all _ fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_ψg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hRpos.le)))
      (hint_ψg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith))))]
  rw [show (∫ x : ℝ, ψ' x * (∫ t in (0 : ℝ)..x, g t)) = ∫ x : ℝ, ψ' x * G x from rfl,
    hL_eq, hfub_pos, hfub_neg, hR_eq]
  ring

/-- 1D Du Bois–Reymond lemma: a locally integrable function `h : ℝ → ℂ` orthogonal to all
derivatives of compactly supported `C¹` functions is almost everywhere constant. -/
private lemma ae_const_of_forall_deriv_integral_eq_zero {h : ℝ → ℂ}
    (hh_loc : LocallyIntegrable h volume)
    (hh_orth : ∀ (ψ ψ' : ℝ → ℂ), (∀ x, HasDerivAt ψ (ψ' x) x) → Continuous ψ → Continuous ψ' →
      HasCompactSupport ψ → ∫ x : ℝ, ψ' x * h x = 0) :
    ∃ c : ℂ, h =ᵐ[volume] fun _ => c := by
  let φ₀ : ℝ → ℂ := fun x => (((15 / 16 : ℝ) * bump1D x : ℝ) : ℂ)
  have hbump_cont : Continuous bump1D :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump1D x).continuousAt
  have hφ₀_cont : Continuous φ₀ := Complex.continuous_ofReal.comp (continuous_const.mul hbump_cont)
  have hφ₀_supp : HasCompactSupport φ₀ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
    by_contra hnot
    exact hx (by simp [φ₀, bump1D, show ¬ |x| ≤ 1 from fun h => hnot (abs_le.mp h)])
  have hφ₀_int : ∫ x : ℝ, φ₀ x = 1 := by
    change ∫ x : ℝ, (((15 / 16 : ℝ) * bump1D x : ℝ) : ℂ) = 1
    rw [integral_complex_ofReal, integral_const_mul, integral_bump1D]
    norm_num
  let c : ℂ := ∫ x : ℝ, φ₀ x * h x
  refine ⟨c, ?_⟩
  have hh_test : ∀ ρ : ℝ → ℂ, Continuous ρ → HasCompactSupport ρ →
      ∫ x : ℝ, ρ x * (h x - c) = 0 := by
    intro ρ hρc hρsupp
    let Iρ : ℂ := ∫ x : ℝ, ρ x
    let η : ℝ → ℂ := fun x => ρ x - Iρ * φ₀ x
    have hηc : Continuous η := hρc.fun_sub (continuous_const.fun_mul hφ₀_cont)
    have hηsupp : HasCompactSupport η := hρsupp.sub hφ₀_supp.mul_left
    have hη_int : ∫ x : ℝ, η x = 0 := by
      change ∫ x : ℝ, (ρ x - Iρ * φ₀ x) = 0
      rw [integral_sub (hρc.integrable_of_hasCompactSupport hρsupp)
        ((continuous_const.fun_mul hφ₀_cont).integrable_of_hasCompactSupport hφ₀_supp.mul_left),
        integral_const_mul, hφ₀_int, mul_one, sub_self]
    obtain ⟨M, hM⟩ := hηsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max M 0 + 1
    have hRpos : 0 < R := by positivity
    have hη_zero : ∀ x, R ≤ |x| → η x = 0 := fun x hx => by
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport η hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      linarith [le_max_left M 0, le_max_right M 0]
    let ψ : ℝ → ℂ := fun x => ∫ t in (-R)..x, η t
    have hψ_deriv : ∀ x, HasDerivAt ψ (η x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hηc.intervalIntegrable _ _)
        (hηc.stronglyMeasurableAtFilter volume (𝓝 x)) hηc.continuousAt
    have hψ_supp : HasCompactSupport ψ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_
      by_contra hnot
      have hval : ψ x = 0 := by
        rcases lt_or_ge x (-R) with hlt | hge
        · rw [show ψ x = ∫ t in (-R)..x, η t from rfl, intervalIntegral.integral_symm,
            intervalIntegral.integral_of_le hlt.le]
          have h0 : ∀ t ∈ Set.Ioc x (-R), η t = 0 := fun t ht =>
            hη_zero t (by rw [abs_of_neg (by linarith [ht.2, hRpos])]; linarith [ht.2])
          rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero, neg_zero]
        · have hgt : R < x := not_le.mp fun hle => hnot ⟨hge, hle⟩
          have h1 : ψ x = ∫ t, η t := by
            rw [show ψ x = ∫ t in (-R)..x, η t from rfl, intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
            by_cases habs : R ≤ |t|
            · exact hη_zero t habs
            · exfalso
              have := abs_lt.mp (not_le.mp habs)
              exact ht ⟨this.1, this.2.le.trans hgt.le⟩
          rw [h1, hη_int]
      exact hx hval
    have h0 := hh_orth ψ η hψ_deriv
      (continuous_iff_continuousAt.mpr fun x => (hψ_deriv x).continuousAt) hηc hψ_supp
    have hint1 : Integrable (fun x => ρ x * h x) volume :=
      integrable_mul_of_locallyIntegrable hh_loc hρc hρsupp
    have hint2 : Integrable (fun x => (Iρ * φ₀ x) * h x) volume :=
      ((integrable_mul_of_locallyIntegrable hh_loc hφ₀_cont hφ₀_supp).const_mul Iρ).congr
        (ae_of_all _ fun x => by ring)
    have hsplit : ∫ x, η x * h x = (∫ x, ρ x * h x) - Iρ * c := by
      simp_rw [η, sub_mul]
      rw [integral_sub hint1 hint2]
      congr 1
      rw [← integral_const_mul]
      congr 1; ext x; ring
    have hsplit2 : ∫ x, ρ x * (h x - c) = (∫ x, ρ x * h x) - Iρ * c := by
      simp_rw [mul_sub]
      rw [integral_sub hint1 ((hρc.integrable_of_hasCompactSupport hρsupp).mul_const c),
        integral_mul_const]
    rw [hsplit2, ← hsplit, h0]
  have hpiece : ∀ m : ℤ, ∀ᵐ x ∂volume, x ∈ Set.Ioo ((m : ℝ) - 3 / 4) ((m : ℝ) + 3 / 4) → h x = c := by
    intro m
    let cut : ℝ → ℝ := fun x => bump1D (x - m)
    let cutC : ℝ → ℂ := fun x => (cut x : ℂ)
    have hcut_cont : Continuous cut := hbump_cont.comp (continuous_id.sub continuous_const)
    have hcutC_cont : Continuous cutC := Complex.continuous_ofReal.comp hcut_cont
    have hcutC_supp : HasCompactSupport cutC := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (m : ℝ) - 1) (b := (m : ℝ) + 1)) fun x hx => ?_
      by_contra hnot
      have hgt : ¬ |x - m| ≤ 1 := fun h => hnot ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
      exact hx (by simp [cutC, cut, bump1D, hgt])
    have hhc_loc : LocallyIntegrable (fun x => h x - c) volume :=
      hh_loc.sub (locallyIntegrable_const c)
    have hint_cut : Integrable (fun x : ℝ => cutC x * (h x - c)) volume :=
      integrable_mul_of_locallyIntegrable hhc_loc hcutC_cont hcutC_supp
    have hchar : ∀ t : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (cutC x * (h x - c)) = 0 := by
      intro t
      have hexp_c : Continuous (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by fun_prop
      have hρc : Continuous (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * cutC x) :=
        hexp_c.fun_mul hcutC_cont
      have hρsupp : HasCompactSupport (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * cutC x) :=
        hcutC_supp.mul_left
      simpa [mul_assoc] using hh_test _ hρc hρsupp
    have hae0 := ae_eq_zero_of_forall_integral_cexp_mul_eq_zero hint_cut hchar
    filter_upwards [hae0] with x hx hmem
    have hpos : 0 < cut x := by
      have hlt : |x - m| < 3 / 4 := abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      simp only [cut, bump1D, ite_eq_left (by linarith : |x - m| ≤ 1)]
      have : (x - m) ^ 2 < 1 := by nlinarith [sq_abs (x - m), abs_nonneg (x - m)]
      positivity
    have h0 : h x - c = 0 :=
      (mul_eq_zero.mp hx).resolve_left (by change ((cut x : ℝ) : ℂ) ≠ 0; exact_mod_cast hpos.ne')
    exact sub_eq_zero.mp h0
  have hall : ∀ᵐ x ∂volume, ∀ m : ℤ, x ∈ Set.Ioo ((m : ℝ) - 3 / 4) ((m : ℝ) + 3 / 4) → h x = c :=
    ae_all_iff.mpr hpiece
  filter_upwards [hall] with x hx
  let m : ℤ := ⌊x + 1 / 2⌋
  have hfl : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  exact hx m ⟨by linarith, by linarith⟩

/-- **1D Indicator Regularity Theorem**: if an indicator function `1_S` lies in the domain of the
1D annihilation operator `a = ∂_x` on `L²(ℝ, stdGauss1D)`, then `1_S` is constant almost
everywhere, so `stdGauss1D S = 0 ∨ stdGauss1D S = 1` and `annihilate1D (1_S) = 0`. -/
theorem indicator_const_of_mem_annihilate1DDomain {S : Set ℝ} (hS : MeasurableSet S)
    {χ : Lp ℂ 2 stdGauss1D}
    (hχ : (χ : ℝ → ℂ) =ᵐ[stdGauss1D] S.indicator (fun _ => (1 : ℂ)))
    (hdom : InAnnihilate1DDomain χ) :
    (stdGauss1D S = 0 ∨ stdGauss1D S = 1) ∧ annihilate1D χ = 0 := by
  let g : ℝ → ℂ := (annihilate1D χ : ℝ → ℂ)
  have hg_int_gauss : Integrable g stdGauss1D := (Lp.memLp (annihilate1D χ)).integrable one_le_two
  have hg_loc : LocallyIntegrable g volume := by
    intro x
    refine ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    have hp_pos : 0 < gaussianPDFReal 0 1 (|x| + 1) := gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hg_pdf : Integrable (fun y => gaussianPDFReal 0 1 y * ‖g y‖) volume := by
      have h1 := (integrable_smul_pdf_of_integrable_stdGauss1D hg_int_gauss).norm
      refine h1.congr (ae_of_all _ fun y => ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 y)]
    refine ((hg_pdf.integrableOn).const_mul (gaussianPDFReal 0 1 (|x| + 1))⁻¹).mono'
      ((Lp.aestronglyMeasurable (annihilate1D χ)).mono_ac
        (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).restrict
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)
    have hy_abs : |y| ≤ |x| + 1 := by
      rw [abs_le]
      have h1 := neg_abs_le x
      have h2 := le_abs_self x
      constructor <;> linarith [hy.1, hy.2]
    have hpdf_le : gaussianPDFReal 0 1 (|x| + 1) ≤ gaussianPDFReal 0 1 y := by
      rw [stdGauss1D_pdf, stdGauss1D_pdf]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : y ^ 2 ≤ (|x| + 1) ^ 2 := by
        rw [← sq_abs y]
        exact sq_le_sq' (by linarith [abs_nonneg y, abs_nonneg x]) hy_abs
      linarith
    have hmul : gaussianPDFReal 0 1 (|x| + 1) * ‖g y‖ ≤ gaussianPDFReal 0 1 y * ‖g y‖ :=
      mul_le_mul_of_nonneg_right hpdf_le (norm_nonneg _)
    calc ‖g y‖ = (gaussianPDFReal 0 1 (|x| + 1))⁻¹ * (gaussianPDFReal 0 1 (|x| + 1) * ‖g y‖) := by
          field_simp [hp_pos.ne']
      _ ≤ (gaussianPDFReal 0 1 (|x| + 1))⁻¹ * (gaussianPDFReal 0 1 y * ‖g y‖) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hp_pos.le)
  have hweak : ∀ (ψ ψ' : ℝ → ℂ), (∀ x, HasDerivAt ψ (ψ' x) x) → Continuous ψ → Continuous ψ' →
      HasCompactSupport ψ →
      -∫ x : ℝ, ψ' x * (χ : ℝ → ℂ) x = ∫ x : ℝ, ψ x * g x := by
    intro ψ ψ' hψ hψc hψ'c hsupp
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let φ : ℝ → ℂ := fun x => ((p x)⁻¹ : ℂ) * ψ x
    let φ' : ℝ → ℂ := fun x => ((p x)⁻¹ : ℂ) * ((x : ℂ) * ψ x + ψ' x)
    have hp_pos : ∀ x, 0 < p x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
    have hp_cont : Continuous p := by
      have hpeq : p = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
        funext stdGauss1D_pdf
      rw [hpeq]; fun_prop
    have hpinv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((p y)⁻¹ : ℂ)) (((p x)⁻¹ : ℂ) * (x : ℂ)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => (p y)⁻¹) ((p x)⁻¹ * x) x := by
        have h := (hasDerivAt_stdGauss1D_pdf x).inv (hp_pos x).ne'
        convert h using 1
        dsimp only [p]
        field_simp [(hp_pos x).ne']
      convert h1.ofReal_comp using 1
      · ext y; simp
      · push_cast; rfl
    have hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x => by
      convert (hpinv x).fun_mul (hψ x) using 1
      dsimp [φ']
      ring
    have hpinv_c : Continuous (fun x : ℝ => ((p x)⁻¹ : ℂ)) :=
      (Complex.continuous_ofReal.comp hp_cont).inv₀ fun x => by
        change ((p x : ℝ) : ℂ) ≠ 0
        exact_mod_cast (hp_pos x).ne'
    have hφc : Continuous φ := hpinv_c.fun_mul hψc
    have hφ'c : Continuous φ' := hpinv_c.fun_mul ((Complex.continuous_ofReal.fun_mul hψc).fun_add hψ'c)
    have hφ_supp : HasCompactSupport φ := hsupp.mul_left
    have hibp := integral_annihilate1D_test hdom hφ hφc hφ'c hφ_supp
    rw [integral_stdGauss1D_eq_integral_pdf, integral_stdGauss1D_eq_integral_pdf] at hibp
    have hL : ∫ x, p x • (((x : ℂ) * φ x - φ' x) * (χ : ℝ → ℂ) x) =
        -∫ x, ψ' x * (χ : ℝ → ℂ) x := by
      rw [← integral_neg]
      congr 1; ext x
      simp only [φ, φ', Complex.real_smul]
      have hpx : ((p x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp_pos x).ne'
      field_simp [hpx]
      ring
    have hR : ∫ x, p x • (φ x * g x) = ∫ x, ψ x * g x := by
      congr 1; ext x
      simp only [φ, Complex.real_smul]
      have hpx : ((p x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp_pos x).ne'
      field_simp [hpx]
    rw [← hL, ← hR]
    exact hibp
  let G : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive
      (fun a b => (hg_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
  let h : ℝ → ℂ := fun x => (χ : ℝ → ℂ) x - G x
  have hχ_loc : LocallyIntegrable (χ : ℝ → ℂ) volume := by
    have h1 : (χ : ℝ → ℂ) =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) :=
      hχ.filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
    exact ((locallyIntegrable_const (1 : ℂ)).indicator hS).congr h1.symm
  have hh_loc : LocallyIntegrable h volume := hχ_loc.sub hG_cont.locallyIntegrable
  have hh_orth : ∀ (ψ ψ' : ℝ → ℂ), (∀ x, HasDerivAt ψ (ψ' x) x) → Continuous ψ → Continuous ψ' →
      HasCompactSupport ψ → ∫ x : ℝ, ψ' x * h x = 0 := by
    intro ψ ψ' hψ hψc hψ'c hsupp
    have h1 := hweak ψ ψ' hψ hψc hψ'c hsupp
    have h2 := primitive_ibp_of_locallyIntegrable hg_loc hψ hψc hψ'c hsupp
    have hsupp' : HasCompactSupport ψ' := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
      by_contra hnot
      have hzero : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by rw [← (hψ x).deriv, hzero.deriv_eq]; simp)
    have hint1 : Integrable (fun x => ψ' x * (χ : ℝ → ℂ) x) volume :=
      integrable_mul_of_locallyIntegrable hχ_loc hψ'c hsupp'
    have hint2 : Integrable (fun x => ψ' x * G x) volume :=
      (hψ'c.fun_mul hG_cont).integrable_of_hasCompactSupport hsupp'.mul_right
    have hsub : ∫ x, ψ' x * h x = (∫ x, ψ' x * (χ : ℝ → ℂ) x) - (∫ x, ψ' x * G x) := by
      simp_rw [h, mul_sub]
      exact integral_sub hint1 hint2
    rw [hsub, show (∫ x, ψ' x * G x) = -∫ x, ψ x * g x from h2, ← h1]
    ring
  obtain ⟨c, hh_ae_const⟩ := ae_const_of_forall_deriv_integral_eq_zero hh_loc hh_orth
  let u : ℝ → ℂ := fun x => c + G x
  have hu_cont : Continuous u := continuous_const.add hG_cont
  have hu_ae : S.indicator (fun _ => (1 : ℂ)) =ᵐ[volume] u := by
    have hχv := hχ.filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
    filter_upwards [hχv, hh_ae_const] with x hx1 hx2
    rw [← hx1]
    dsimp [u, h] at hx2 ⊢
    linear_combination hx2
  have hu_val : ∀ x : ℝ, u x = 0 ∨ u x = 1 := by
    intro x
    by_contra hnot
    let U : Set ℝ := u ⁻¹' ({(0 : ℂ), 1}ᶜ)
    have hU_open : IsOpen U := (({(0 : ℂ), 1} : Set ℂ).toFinite.isClosed.isOpen_compl).preimage hu_cont
    have hxU : x ∈ U := by simpa [U] using hnot
    have hpos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
    have hsub : U ⊆ {y : ℝ | S.indicator (fun _ => (1 : ℂ)) y ≠ u y} := by
      intro y hy heq
      by_cases hyS : y ∈ S
      · simp [Set.indicator_of_mem hyS] at heq
        exact hy (by simp [← heq])
      · simp [Set.indicator_of_notMem hyS] at heq
        exact hy (by simp [← heq])
    have hzero : volume U = 0 := measure_mono_null hsub hu_ae
    exact hpos.ne' hzero
  have hu_const : ∀ x : ℝ, u x = u 0 := by
    let A : Set ℝ := u ⁻¹' {(0 : ℂ)}
    let B : Set ℝ := u ⁻¹' {(1 : ℂ)}
    have hA : IsClosed A := isClosed_singleton.preimage hu_cont
    have hB : IsClosed B := isClosed_singleton.preimage hu_cont
    have hunion : Set.univ ⊆ A ∪ B := fun x _ => by
      rcases hu_val x with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x h1 h2 => by
      have : (0 : ℂ) = 1 := h1.symm.trans h2
      norm_num at this
    have hA_open : IsOpen A := by
      have : A = Bᶜ := Set.Subset.antisymm hdisj.subset_compl_right fun x hx =>
        (hunion (Set.mem_univ x)).resolve_right hx
      rw [this]; exact hB.isOpen_compl
    have hclopen : IsClopen A := ⟨hA, hA_open⟩
    rcases isClopen_iff.mp hclopen with hA0 | hAu
    · intro x
      have h1 : ∀ y, u y = 1 := fun y => (hu_val y).resolve_left fun h0 => by
        have : y ∈ A := h0
        rw [hA0] at this; exact this
      rw [h1 x, h1 0]
    · intro x
      have h0 : ∀ y, u y = 0 := fun y => by
        have : y ∈ A := hAu ▸ Set.mem_univ y
        exact this
      rw [h0 x, h0 0]
  have hχ_const : (χ : ℝ → ℂ) =ᵐ[stdGauss1D] fun _ => u 0 := by
    have hu_ae_g := hu_ae.filter_mono (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    filter_upwards [hχ, hu_ae_g] with x hx1 hx2
    rw [hx1, hx2, hu_const x]
  have ha0 : annihilate1D χ = 0 := by
    have hχ_eq : χ = u 0 • hermiteBasis 0 := by
      rw [coe_hermiteBasis]
      apply Lp.ext
      filter_upwards [hχ_const, Lp.coeFn_smul (u 0) (hermiteVec 0), hermiteVec_coeFn 0] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, hermiteFun]
      simp [Polynomial.hermite_zero]
    apply hermiteBasis.repr.injective
    ext n
    rw [map_zero, hermiteBasis.repr_apply_apply, inner_hermiteBasis_annihilate1D hdom n, hχ_eq,
      inner_smul_right, coe_hermiteBasis, inner_hermiteVec]
    simp
  refine ⟨?_, ha0⟩
  rcases hu_val 0 with hu0 | hu1
  · left
    have hae0 : S.indicator (fun _ => (1 : ℂ)) =ᵐ[stdGauss1D] 0 := by
      filter_upwards [hχ, hχ_const] with x h1 h2
      rw [← h1, h2, hu0]; rfl
    have hnull : ∀ᵐ x ∂stdGauss1D, x ∉ S := by
      filter_upwards [hae0] with x hx hxS
      simp [Set.indicator_of_mem hxS] at hx
    have h0 := ae_iff.mp hnull
    simpa using h0
  · right
    have hae1 : S.indicator (fun _ => (1 : ℂ)) =ᵐ[stdGauss1D] fun _ => (1 : ℂ) := by
      filter_upwards [hχ, hχ_const] with x h1 h2
      rw [← h1, h2, hu1]
    have hcompl : ∀ᵐ x ∂stdGauss1D, x ∈ S := by
      filter_upwards [hae1] with x hx
      by_contra hxS
      simp [Set.indicator_of_notMem hxS] at hx
    have h0 : stdGauss1D Sᶜ = 0 := ae_iff.mp hcompl
    have hcomp := measure_compl hS (measure_ne_top stdGauss1D S)
    rw [h0, measure_univ] at hcomp
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcomp.symm)

end PauliFierzUV.Foundations.Gaussian
