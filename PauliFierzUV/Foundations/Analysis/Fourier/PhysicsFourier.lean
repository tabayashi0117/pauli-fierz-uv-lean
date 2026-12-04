import PauliFierzUV.Foundations.Analysis.Basic
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Physics-Convention Fourier Analysis, Schur/Young Bounds, and 3D Radial Fourier Integrals

We provide the Fourier analysis infrastructure in the physics convention
`physFourierInt f k = ∫ x, exp (-i ⟪k, x⟫) f(x) dx`:
1. Exact bridge to Mathlib's `2π`-in-exponent `Real.fourierIntegral` (`𝓕 f`) and
   `Real.fourierIntegralInv` (`𝓕⁻ g`), yielding physics-convention Fourier inversion
   (`physFourierInvInt_physFourierInt`, `physFourierInt_physFourierInvInt`).
2. Dilation isometry `dilateL2ₗᵢ` and unitary physics Fourier transform
   `physFourierₗᵢ : Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 volume`, agreeing a.e. with
   `(2π)^{-d/2} physFourierInt f` on `L¹ ∩ L²` (`physFourierₗᵢ_eq_physFourierInt_ae`)
   and giving Plancherel `∫ ‖physFourierInt f k‖² dk = (2π)^d ∫ ‖f x‖² dx`.
3. General Schur test (`schur_test_norm_sq_le`) and Young's `L¹ * L² → L²` convolution
   inequality (`young_convolution_L1_L2`).
4. Orthogonal Householder rotation (`householderEquiv`) and the exact 3D radial Fourier
   integral formula on balls (`radialFourier3D_ball`, `radialFourier3D_ball_zero`).
-/

noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped FourierTransform InnerProductSpace ENNReal ContDiff

namespace PauliFierzUV.Foundations.Analysis.Fourier

/-! ### 1. Physics-Convention Fourier Integrals and Inversion -/

/-- Unnormalized physics-convention Fourier transform `f̂(k) = ∫_x e^{-i ⟪k, x⟫} f(x) dx`. -/
def physFourierInt {d : ℕ} (f : Vec d → ℂ) (k : Vec d) : ℂ :=
  ∫ x : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x

/-- Unnormalized physics-convention inverse Fourier integral
`(2π)^{-d} ∫_k e^{i ⟪k, x⟫} g(k) dk`. -/
def physFourierInvInt {d : ℕ} (g : Vec d → ℂ) (x : Vec d) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ) *
    ∫ k : Vec d, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k

lemma physFourierInt_eq_fourierIntegral {d : ℕ} (f : Vec d → ℂ) (k : Vec d) :
    physFourierInt f k = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  unfold physFourierInt
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_right, real_inner_comm x k]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

lemma physFourierInvInt_eq_fourierIntegralInv {d : ℕ} (g : Vec d → ℂ) (x : Vec d) :
    physFourierInvInt g x = 𝓕⁻ (fun ξ : Vec d => g ((2 * Real.pi) • ξ)) x := by
  unfold physFourierInvInt
  rw [Real.fourierInv_eq']
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec d)))
    (fun k : Vec d => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k)
    (2 * Real.pi) (hR := Real.two_pi_pos.le)
  have hfin : Module.finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  rw [hfin, Complex.real_smul, Complex.ofReal_inv] at hcomp
  rw [← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_left, RCLike.conj_to_real]
  push_cast
  ring

lemma norm_physFourierInt_le {d : ℕ} (f : Vec d → ℂ) (k : Vec d) :
    ‖physFourierInt f k‖ ≤ ∫ x : Vec d, ‖f x‖ := by
  rw [physFourierInt_eq_fourierIntegral]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma continuous_physFourierInt {d : ℕ} {f : Vec d → ℂ} (hf : Integrable f volume) :
    Continuous (physFourierInt f) := by
  have heq : physFourierInt f = fun k => 𝓕 f ((2 * Real.pi)⁻¹ • k) :=
    funext (physFourierInt_eq_fourierIntegral f)
  rw [heq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hf).comp (continuous_const_smul _)

lemma integrable_physFourierInt_iff_fourier {d : ℕ} (f : Vec d → ℂ) :
    Integrable (physFourierInt f) volume ↔ Integrable (𝓕 f) volume := by
  have heq : physFourierInt f = fun k => 𝓕 f ((2 * Real.pi)⁻¹ • k) :=
    funext (physFourierInt_eq_fourierIntegral f)
  rw [heq]
  exact integrable_comp_smul_iff volume (𝓕 f) (inv_ne_zero Real.two_pi_pos.ne')

/-- **Physics-convention Fourier inversion**: if `f` is continuous and integrable, and
`physFourierInt f` is integrable, then `physFourierInvInt (physFourierInt f) = f`. -/
theorem physFourierInvInt_physFourierInt {d : ℕ} {f : Vec d → ℂ}
    (hcont : Continuous f) (hf : Integrable f volume)
    (hfhat : Integrable (physFourierInt f) volume) :
    physFourierInvInt (physFourierInt f) = f := by
  ext x
  rw [physFourierInvInt_eq_fourierIntegralInv]
  have heq : (fun ξ : Vec d => physFourierInt f ((2 * Real.pi) • ξ)) = 𝓕 f := by
    ext ξ
    rw [physFourierInt_eq_fourierIntegral, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [heq]
  exact hf.fourierInv_fourier_eq ((integrable_physFourierInt_iff_fourier f).mp hfhat) hcont.continuousAt

/-- Dual **physics-convention Fourier inversion**: if `g` is continuous and integrable, and
`physFourierInvInt g` is integrable, then `physFourierInt (physFourierInvInt g) = g`. -/
theorem physFourierInt_physFourierInvInt {d : ℕ} {g : Vec d → ℂ}
    (hcont : Continuous g) (hg : Integrable g volume)
    (hginv : Integrable (physFourierInvInt g) volume) :
    physFourierInt (physFourierInvInt g) = g := by
  let h : Vec d → ℂ := fun ξ => g ((2 * Real.pi) • ξ)
  have hh_cont : Continuous h := hcont.comp (continuous_const_smul _)
  have hh_int : Integrable h volume := hg.comp_smul Real.two_pi_pos.ne'
  have hginv_eq : physFourierInvInt g = 𝓕⁻ h := funext (physFourierInvInt_eq_fourierIntegralInv g)
  have hF_int : Integrable (𝓕 h) volume := by
    rw [hginv_eq] at hginv
    have hneg : 𝓕 h = fun x => 𝓕⁻ h (-x) := by
      ext x
      rw [Real.fourier_eq', Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      congr 2
      rw [inner_neg_right]
      push_cast; ring
    rw [hneg]
    exact hginv.comp_neg
  ext k
  rw [physFourierInt_eq_fourierIntegral, hginv_eq]
  have hinv := hh_cont.fourier_fourierInv_eq hh_int hF_int
  have happ := congrFun hinv ((2 * Real.pi)⁻¹ • k)
  rw [happ]
  dsimp only [h]
  rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]

/-! ### 2. Dilation Isometry and Unitary Physics Fourier Transform on `L²(Vec d)` -/

private lemma quasiMeasurePreserving_smul_vec {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : Vec d => c • x) volume volume := by
  refine ⟨(continuous_const_smul c).measurable, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure (Vec d)) hc]
  exact Measure.smul_absolutelyContinuous

private lemma eLpNorm_dilate_eq {d : ℕ} {c : ℝ} (hc : 0 < c) (f : Vec d → ℂ) :
    eLpNorm (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f (c • x)) 2 volume =
      eLpNorm f 2 volume := by
  let t : Vec d ≃ᵐ Vec d := (Homeomorph.smul (Units.mk0 c hc.ne')).toMeasurableEquiv
  have hfin : Module.finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  have hmap : Measure.map t volume = ENNReal.ofReal ((c ^ d)⁻¹) • (volume : Measure (Vec d)) := by
    have h := Measure.map_addHaar_smul (volume : Measure (Vec d)) hc.ne'
    rw [hfin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le d))] at h
    exact h
  have hcomp : eLpNorm (f ∘ t) 2 volume = eLpNorm f 2 (Measure.map t volume) :=
    (t.measurableEmbedding.eLpNorm_map_measure (p := 2) (μ := volume) (g := f)).symm
  have hfun_eq : (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f (c • x)) =
      (((c ^ ((d : ℝ) / 2) : ℝ) : ℂ)) • (f ∘ t) := rfl
  have hsmul : eLpNorm (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f (c • x)) 2 volume =
      ENNReal.ofReal (c ^ ((d : ℝ) / 2)) * eLpNorm (f ∘ t) 2 volume := by
    rw [hfun_eq, eLpNorm_const_smul]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
  have hc_pow_pos : (0 : ℝ) < (c ^ d)⁻¹ := inv_pos.mpr (pow_pos hc d)
  rw [hsmul, hcomp, hmap, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc_pow_pos).ne']
  rw [smul_eq_mul, ← mul_assoc]
  have hcancel : ENNReal.ofReal (c ^ ((d : ℝ) / 2)) *
      (ENNReal.ofReal ((c ^ d)⁻¹)) ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    have hto : (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [hto, ENNReal.ofReal_rpow_of_nonneg hc_pow_pos.le (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    have hprod : c ^ ((d : ℝ) / 2) * ((c ^ d)⁻¹) ^ (2 : ℝ)⁻¹ = 1 := by
      rw [Real.inv_rpow (pow_nonneg hc.le d), ← Real.rpow_natCast c d,
        ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
      have hexp : (d : ℝ) / 2 + -((d : ℝ) * (2 : ℝ)⁻¹) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [hprod, ENNReal.ofReal_one]
  rw [hcancel, one_mul]

private lemma memLp_dilate {d : ℕ} {c : ℝ} (hc : 0 < c) {f : Vec d → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f (c • x)) 2 volume := by
  change eLpNorm (fun x : Vec d => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f (c • x)) 2 volume < (⊤ : ℝ≥0∞)
  rw [eLpNorm_dilate_eq hc f]
  exact hf.eLpNorm_lt_top

/-- Unitary `L²`-dilation `(D_c f)(x) = c^{d/2} f(c x)` on `Lp ℂ 2 (volume : Measure (Vec d))`. -/
def dilateL2ₗᵢ {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Lp ℂ 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) :=
  let toFun : Lp ℂ 2 (volume : Measure (Vec d)) → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun f => (memLp_dilate hc (Lp.memLp f)).toLp _
  let invFun : Lp ℂ 2 (volume : Measure (Vec d)) → Lp ℂ 2 (volume : Measure (Vec d)) :=
    fun f => (memLp_dilate (inv_pos.mpr hc) (Lp.memLp f)).toLp _
  have hnorm : ∀ f, ‖toFun f‖ = ‖f‖ := fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact eLpNorm_dilate_eq hc f
  have hmap_add : ∀ f g, toFun (f + g) = toFun f + toFun g := fun f g => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp (f + g))),
      Lp.coeFn_add (toFun f) (toFun g),
      MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp f)),
      MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp g)),
      (quasiMeasurePreserving_smul_vec hc.ne').ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  have hmap_smul : ∀ (a : ℂ) f, toFun (a • f) = a • toFun f := fun a f => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp (a • f))),
      Lp.coeFn_smul a (toFun f),
      MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp f)),
      (quasiMeasurePreserving_smul_vec hc.ne').ae (Lp.coeFn_smul a f)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hleft : ∀ f, invFun (toFun f) = f := fun f => by
    apply Lp.ext
    have hq := quasiMeasurePreserving_smul_vec (d := d) (inv_ne_zero hc.ne')
    filter_upwards [MemLp.coeFn_toLp (memLp_dilate (inv_pos.mpr hc) (Lp.memLp (toFun f))),
      hq.ae (MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp f)))] with x h1 h2
    rw [h1, h2, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, ← mul_assoc, ← Complex.ofReal_mul,
      Real.inv_rpow hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', Complex.ofReal_one, one_mul]
  have hright : ∀ f, toFun (invFun f) = f := fun f => by
    apply Lp.ext
    have hq := quasiMeasurePreserving_smul_vec (d := d) hc.ne'
    filter_upwards [MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp (invFun f))),
      hq.ae (MemLp.coeFn_toLp (memLp_dilate (inv_pos.mpr hc) (Lp.memLp f)))] with x h1 h2
    rw [h1, h2, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← mul_assoc, ← Complex.ofReal_mul,
      Real.inv_rpow hc.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', Complex.ofReal_one, one_mul]
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        map_add' := hmap_add
        map_smul' := hmap_smul
        left_inv := hleft
        right_inv := hright }
    norm_map' := hnorm }

lemma dilateL2ₗᵢ_coe_ae {d : ℕ} {c : ℝ} (hc : 0 < c)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    (dilateL2ₗᵢ hc f : Vec d → ℂ) =ᵐ[volume]
      fun x => ((c ^ ((d : ℝ) / 2) : ℝ) : ℂ) * f (c • x) :=
  MemLp.coeFn_toLp (memLp_dilate hc (Lp.memLp f))

/-- **Unitary Physics-Convention Fourier Transform** on `L²(ℝ^d; ℂ)`:
`(physFourierₗᵢ d f)(k) = (2π)^{-d/2} ∫ e^{-i ⟪k, x⟫} f(x) dx` for `f ∈ L¹ ∩ L²`. -/
def physFourierₗᵢ (d : ℕ) :
    Lp ℂ 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) :=
  (Lp.fourierTransformₗᵢ (Vec d) ℂ).trans (dilateL2ₗᵢ (inv_pos.mpr Real.two_pi_pos))

@[simp]
lemma norm_physFourierₗᵢ {d : ℕ} (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    ‖physFourierₗᵢ d f‖ = ‖f‖ :=
  (physFourierₗᵢ d).norm_map f

@[simp]
lemma inner_physFourierₗᵢ {d : ℕ} (f g : Lp ℂ 2 (volume : Measure (Vec d))) :
    ⟪physFourierₗᵢ d f, physFourierₗᵢ d g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (physFourierₗᵢ d).inner_map_map f g

/-- On `L¹ ∩ L²`, Mathlib's `Lp.fourierTransformₗᵢ` agrees a.e. with the Bochner Fourier
integral `𝓕 f`. -/
theorem lp_fourierTransform_eq_fourierIntegral_ae {d : ℕ} {f : Vec d → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ (Vec d) ℂ (hf2.toLp f) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      𝓕 f := by
  set F : Lp ℂ 2 (volume : Measure (Vec d)) := Lp.fourierTransformₗᵢ (Vec d) ℂ (hf2.toLp f)
  have hF_loc : LocallyIntegrable (F : Vec d → ℂ) volume :=
    (Lp.memLp F).locallyIntegrable one_le_two
  have hf_loc : LocallyIntegrable (𝓕 f) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf1).locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hF_loc hf_loc fun φ hφ hc => ?_
  let φC : Vec d → ℂ := fun x => (φ x : ℂ)
  have hφC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
  have hφC_cs : HasCompactSupport φC := hc.comp_left Complex.ofReal_zero
  let φS : SchwartzMap (Vec d) ℂ := hφC_cs.toSchwartzMap hφC
  have hφS_apply : ∀ x, φS x = (φ x : ℂ) := fun _ => rfl
  have hL : ∫ ξ : Vec d, φ ξ • (F : Vec d → ℂ) ξ = ⟪φS.toLp 2, F⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φS.coeFn_toLp 2 volume] with ξ hξ
    rw [RCLike.inner_apply, hξ, hφS_apply, Complex.conj_ofReal, Complex.real_smul]
    ring
  have hinner : ⟪φS.toLp 2, F⟫_ℂ = ⟪(𝓕⁻ φS).toLp 2, hf2.toLp f⟫_ℂ := by
    have h1 := (Lp.fourierTransformₗᵢ (Vec d) ℂ).symm.inner_map_map (φS.toLp 2) F
    have h2 : (Lp.fourierTransformₗᵢ (Vec d) ℂ).symm F = hf2.toLp f :=
      (Lp.fourierTransformₗᵢ (Vec d) ℂ).symm_apply_apply (hf2.toLp f)
    have h3 : (Lp.fourierTransformₗᵢ (Vec d) ℂ).symm (φS.toLp 2) = (𝓕⁻ φS).toLp 2 :=
      SchwartzMap.toLp_fourierInv_eq φS
    rw [h2, h3] at h1
    exact h1.symm
  have hconj : ∀ x : Vec d, starRingEnd ℂ ((𝓕⁻ φS : SchwartzMap (Vec d) ℂ) x) = 𝓕 φC x := by
    intro x
    have hcoe : (𝓕⁻ φS : SchwartzMap (Vec d) ℂ) x = 𝓕⁻ (φS : Vec d → ℂ) x :=
      congrFun (SchwartzMap.fourierInv_coe φS) x
    rw [hcoe, Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, map_mul, hφS_apply, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I, real_inner_comm, map_ofNat]
  have hR : ⟪(𝓕⁻ φS).toLp 2, hf2.toLp f⟫_ℂ = ∫ ξ : Vec d, φ ξ • 𝓕 f ξ := by
    rw [L2.inner_def]
    have h1 : ∫ x : Vec d, ⟪((𝓕⁻ φS).toLp 2 : Vec d → ℂ) x, (hf2.toLp f : Vec d → ℂ) x⟫_ℂ =
        ∫ x : Vec d, (𝓕 φC x) * f x := by
      refine integral_congr_ae ?_
      filter_upwards [(𝓕⁻ φS).coeFn_toLp 2 volume, hf2.coeFn_toLp] with x h1 h2
      rw [RCLike.inner_apply, h1, h2, hconj x, mul_comm]
    rw [h1]
    have hφC_int : Integrable φC volume := hφC.continuous.integrable_of_hasCompactSupport hφC_cs
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Vec d))
      Real.continuous_fourierChar continuous_inner hφC_int hf1
    have hflip_eq : (innerₗ (Vec d)).flip = innerₗ (Vec d) := by
      ext x y; exact real_inner_comm x y
    rw [hflip_eq] at hflip
    simpa only [φC, smul_eq_mul, Complex.real_smul, Real.fourier_eq, VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using hflip
  rw [hL, hinner, hR]

/-- On `L¹ ∩ L²`, `physFourierₗᵢ d` agrees a.e. with `(2π)^{-d/2} physFourierInt f`. -/
theorem physFourierₗᵢ_eq_physFourierInt_ae {d : ℕ} {f : Vec d → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((physFourierₗᵢ d (hf2.toLp f) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun k => ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * physFourierInt f k) := by
  have h1 := dilateL2ₗᵢ_coe_ae (inv_pos.mpr Real.two_pi_pos) (Lp.fourierTransformₗᵢ (Vec d) ℂ (hf2.toLp f))
  have h2 := lp_fourierTransform_eq_fourierIntegral_ae hf1 hf2
  have hq := quasiMeasurePreserving_smul_vec (d := d) (inv_ne_zero Real.two_pi_pos.ne')
  filter_upwards [h1, hq.ae h2] with k hk1 hk2
  change ((dilateL2ₗᵢ (inv_pos.mpr Real.two_pi_pos)
    (Lp.fourierTransformₗᵢ (Vec d) ℂ (hf2.toLp f)) : Lp ℂ 2 volume) : Vec d → ℂ) k = _
  rw [hk1, hk2, physFourierInt_eq_fourierIntegral]
  congr 2
  rw [Real.inv_rpow Real.two_pi_pos.le, ← Real.rpow_neg Real.two_pi_pos.le]
  congr 1
  ring

private lemma lp_norm_sq_eq_integral {d : ℕ} (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    ‖f‖ ^ 2 = ∫ x : Vec d, ‖(f : Vec d → ℂ) x‖ ^ 2 := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  have h2 : ⟪f, f⟫_ℂ = ((∫ x : Vec d, ‖(f : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hpt : (fun x : Vec d => ⟪(f : Vec d → ℂ) x, (f : Vec d → ℂ) x⟫_ℂ) =
        fun x : Vec d => ((‖(f : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((f : Vec d → ℂ) x)
    rw [hpt]
    exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).norm.integrable_sq)
  exact Complex.ofReal_inj.mp (h1.trans h2)

/-- **Plancherel Identity** in physics convention on `L¹(ℝ^d) ∩ L²(ℝ^d)`:
`∫_k ‖physFourierInt f k‖² dk = (2π)^d ∫_x ‖f x‖² dx`. -/
theorem plancherel_physFourierInt {d : ℕ} {f : Vec d → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (physFourierInt f) 2 volume ∧
      ∫ k : Vec d, ‖physFourierInt f k‖ ^ 2 = (2 * Real.pi) ^ d * ∫ x : Vec d, ‖f x‖ ^ 2 := by
  have hae := physFourierₗᵢ_eq_physFourierInt_ae hf1 hf2
  have hmem_scaled : MemLp (fun k => ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * physFourierInt f k)) 2 volume :=
    (Lp.memLp (physFourierₗᵢ d (hf2.toLp f))).ae_eq hae
  have hmem : MemLp (physFourierInt f) 2 volume := by
    have hsm := hmem_scaled.const_mul ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ))
    refine hsm.ae_eq (Eventually.of_forall fun k => ?_)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos]
    have h0 : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, Complex.ofReal_one, one_mul]
  refine ⟨hmem, ?_⟩
  have hnorm_eq : ‖physFourierₗᵢ d (hf2.toLp f)‖ ^ 2 = ‖hf2.toLp f‖ ^ 2 := by
    rw [norm_physFourierₗᵢ]
  have hL : ‖physFourierₗᵢ d (hf2.toLp f)‖ ^ 2 =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ k : Vec d, ‖physFourierInt f k‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with k hk
    rw [hk, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le]
    congr 1
    have hexp : -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast]
  have hR : ‖hf2.toLp f‖ ^ 2 = ∫ x : Vec d, ‖f x‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]
  rw [hL, hR] at hnorm_eq
  have hpi_ne : (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d Real.two_pi_pos.ne'
  calc ∫ k : Vec d, ‖physFourierInt f k‖ ^ 2
      = (2 * Real.pi) ^ d * (((2 * Real.pi) ^ d)⁻¹ * ∫ k : Vec d, ‖physFourierInt f k‖ ^ 2) := by
        field_simp [hpi_ne]
    _ = (2 * Real.pi) ^ d * ∫ x : Vec d, ‖f x‖ ^ 2 := by rw [hnorm_eq]

/-! ### 3. General Schur Test and Young's `L¹ * L² → L²` Convolution Inequality -/

/-- Pointwise Cauchy–Schwarz in `ENNReal`:
`(∫⁻ y, a y * b y ∂μ)² ≤ (∫⁻ y, a y ^ 2 ∂μ) * (∫⁻ y, b y ^ 2 ∂μ)`. -/
private lemma lintegral_mul_sq_le_sq_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ y, a y * b y ∂μ) ^ 2 ≤ (∫⁻ y, a y ^ 2 ∂μ) * (∫⁻ y, b y ^ 2 ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  have hpow := pow_le_pow_left' h 2
  rw [mul_pow] at hpow
  have h2 : ∀ g : α → ℝ≥0∞, ((∫⁻ y, g y ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹)) ^ 2 = ∫⁻ y, g y ^ 2 ∂μ := by
    intro g
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    have h1 : (2 : ℝ)⁻¹ * (2 : ℕ) = 1 := by norm_num
    rw [h1, ENNReal.rpow_one]
    exact lintegral_congr fun y => ENNReal.rpow_two (g y)
  simp only [one_div, Pi.mul_apply] at hpow
  rw [h2 a, h2 b] at hpow
  exact hpow

/-- **Asymmetric Schur Test** on any σ-finite measure space `(α, μ)`:
if `K : α → α → ℂ` is jointly measurable with `∫_y ‖K x y‖ ≤ M₁` and `∫_x ‖K x y‖ ≤ M₂`,
then `T f x := ∫ y, K x y * f y ∂μ` maps `L²(μ)` into `L²(μ)` with
`∫ x, ‖T f x‖² ∂μ ≤ M₁ * M₂ * ∫ y, ‖f y‖² ∂μ`. -/
theorem schur_test_norm_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {K : α → α → ℂ} (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal M₁)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal M₂)
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => ∫ y, K x y * f y ∂μ) 2 μ ∧
      ∫ x, ‖∫ y, K x y * f y ∂μ‖ ^ 2 ∂μ ≤ M₁ * M₂ * ∫ y, ‖f y‖ ^ 2 ∂μ := by
  have hKf_meas : AEStronglyMeasurable (fun p : α × α => K p.1 p.2 * f p.2) (μ.prod μ) :=
    hK_meas.mul hf.aestronglyMeasurable.comp_snd
  have hTf_meas : AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂μ) μ :=
    hKf_meas.integral_prod_right'
  have hK_row_meas : ∀ᵐ x ∂μ, AEMeasurable (fun y => ‖K x y‖ₑ) μ := by
    obtain ⟨K', hK'm, hK'ae⟩ := hK_meas
    filter_upwards [Measure.ae_ae_of_ae_prod hK'ae] with x hx
    have hsm : StronglyMeasurable (fun y => K' (x, y)) :=
      hK'm.comp_measurable (measurable_const.prodMk measurable_id)
    have hrow_eq : (fun y => K x y) =ᵐ[μ] fun y => K' (x, y) := hx
    exact (hsm.aestronglyMeasurable.congr hrow_eq.symm).enorm
  have hlin_bound : ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal M₁ * ENNReal.ofReal M₂ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
    have hstep1 : ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ ≤
        ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ∂μ) * (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hK_row_meas] with x hKx
      have htri : ‖∫ y, K x y * f y ∂μ‖ₑ ≤ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ := by
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        refine lintegral_congr fun y => enorm_mul _ _
      have hsq : ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ≤ (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 :=
        pow_le_pow_left' htri 2
      have ha : AEMeasurable (fun y => ‖K x y‖ₑ ^ ((2 : ℝ)⁻¹)) μ := hKx.pow_const _
      have hb : AEMeasurable (fun y => ‖K x y‖ₑ ^ ((2 : ℝ)⁻¹) * ‖f y‖ₑ) μ :=
        ha.mul hf.aestronglyMeasurable.enorm
      have hcs := lintegral_mul_sq_le_sq_mul_sq ha hb
      have hprod_eq : (fun y => ‖K x y‖ₑ ^ ((2 : ℝ)⁻¹) * (‖K x y‖ₑ ^ ((2 : ℝ)⁻¹) * ‖f y‖ₑ)) =
          fun y => ‖K x y‖ₑ * ‖f y‖ₑ := by
        ext y
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        norm_num
      have hsq1 : (fun y => (‖K x y‖ₑ ^ ((2 : ℝ)⁻¹)) ^ 2) = fun y => ‖K x y‖ₑ := by
        ext y; rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]; norm_num
      have hsq2 : (fun y => (‖K x y‖ₑ ^ ((2 : ℝ)⁻¹) * ‖f y‖ₑ) ^ 2) =
          fun y => ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 := by
        ext y; rw [mul_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]; norm_num
      rw [hprod_eq, hsq1, hsq2] at hcs
      exact hsq.trans hcs
    have hstep2 : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ∂μ) * (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ) ∂μ ≤
        ENNReal.ofReal M₁ * ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hrow] with x hx
      gcongr
    have hswap' : ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ =
        ∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ∂μ) * ‖f y‖ₑ ^ 2 ∂μ := by
      have hm : AEMeasurable (fun p : α × α => ‖K p.1 p.2‖ₑ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
        hK_meas.enorm.mul ((hf.aestronglyMeasurable.comp_snd.enorm).pow_const 2)
      rw [lintegral_lintegral_swap hm]
      refine lintegral_congr fun y => lintegral_mul_const' (‖f y‖ₑ ^ 2) _ (by finiteness)
    have hstep3 : ∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ∂μ) * ‖f y‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal M₂ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hcol] with y hy
      gcongr
    calc ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ
        ≤ ENNReal.ofReal M₁ * ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ := hstep1.trans hstep2
      _ = ENNReal.ofReal M₁ * ∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ∂μ) * ‖f y‖ₑ ^ 2 ∂μ := by rw [hswap']
      _ ≤ ENNReal.ofReal M₁ * (ENNReal.ofReal M₂ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) := by gcongr
      _ = ENNReal.ofReal M₁ * ENNReal.ofReal M₂ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by rw [mul_assoc]
  have hf_fin : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat] at hlt
    have hsq : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_congr fun y => (ENNReal.rpow_two _).symm
    rw [hsq]
    exact hlt.ne
  have hmem : MemLp (fun x => ∫ y, K x y * f y ∂μ) 2 μ := by
    change eLpNorm (fun x => ∫ y, K x y * f y ∂μ) 2 μ < (⊤ : ℝ≥0∞)
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hTf_meas]
    simp only [ENNReal.toReal_ofNat]
    have hsq : ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ :=
      lintegral_congr fun x => ENNReal.rpow_two _
    rw [hsq]
    exact lt_of_le_of_lt hlin_bound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hf_fin.lt_top)
  refine ⟨hmem, ?_⟩
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hf_fin)
    hlin_bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₁, ENNReal.toReal_ofReal hM₂] at htoReal
  have hint_eq : ∀ {g : α → ℂ}, MemLp g 2 μ →
      (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ).toReal = ∫ x, ‖g x‖ ^ 2 ∂μ := fun {g} hg => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hg.norm.integrable_sq.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint_eq hmem, hint_eq hf] at htoReal
  exact htoReal

private lemma quasiMeasurePreserving_sub_vec (d : ℕ) :
    QuasiMeasurePreserving (fun p : Vec d × Vec d => p.1 - p.2) (volume.prod volume) volume := by
  let shear : Vec d × Vec d ≃ᵐ Vec d × Vec d :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨z, y⟩ => by ext <;> simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hmp_shear : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    refine ⟨shear.measurable, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply shear.measurable hs,
      ← lintegral_indicator_one hs, ← lintegral_indicator_one (shear.measurable hs),
      lintegral_prod_symm _ (measurable_one.indicator (shear.measurable hs)).aemeasurable,
      lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
    refine lintegral_congr fun y => ?_
    have hcomp : (fun x => (shear ⁻¹' s).indicator (1 : Vec d × Vec d → ENNReal) (x, y)) =
        fun x => s.indicator (1 : Vec d × Vec d → ENNReal) (x - y, y) := by
      ext x
      by_cases h : (x - y, y) ∈ s
      · rw [Set.indicator_of_mem (show (x, y) ∈ shear ⁻¹' s from h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (show (x, y) ∉ shear ⁻¹' s from h), Set.indicator_of_notMem h]
    rw [hcomp]
    exact lintegral_sub_right_eq_self (fun z => s.indicator (1 : Vec d × Vec d → ENNReal) (z, y)) y
  refine ⟨measurable_fst.sub measurable_snd, ?_⟩
  have hcomp_eq : (fun p : Vec d × Vec d => p.1 - p.2) = Prod.fst ∘ shear := rfl
  rw [hcomp_eq, ← Measure.map_map measurable_fst shear.measurable, hmp_shear.map_eq]
  exact (Measure.map_fst_prod (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))).symm ▸
    Measure.smul_absolutelyContinuous

/-- **Young's `L¹ * L² → L²` Convolution Inequality** on `ℝ^d`:
for `k ∈ L¹(Vec d)` and `f ∈ L²(Vec d)`, the convolution `(k * f)(x) = ∫ y, k(x - y) f(y) dy`
belongs to `L²(Vec d)` and satisfies `∫ ‖(k * f) x‖² dx ≤ (∫ ‖k z‖ dz)² ∫ ‖f y‖² dy`. -/
theorem young_convolution_L1_L2 {d : ℕ} {k f : Vec d → ℂ}
    (hk : Integrable k volume) (hf : MemLp f 2 volume) :
    MemLp (fun x => ∫ y, k (x - y) * f y) 2 volume ∧
      ∫ x, ‖∫ y, k (x - y) * f y‖ ^ 2 ≤ (∫ z, ‖k z‖) ^ 2 * ∫ y, ‖f y‖ ^ 2 := by
  have hK_meas : AEStronglyMeasurable (fun p : Vec d × Vec d => k (p.1 - p.2)) (volume.prod volume) :=
    hk.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_vec d)
  have hM : 0 ≤ ∫ z, ‖k z‖ := integral_nonneg fun _ => norm_nonneg _
  have hk_lin : ∫⁻ z, ‖k z‖ₑ = ENNReal.ofReal (∫ z, ‖k z‖) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hk]
  have hrow : ∀ x : Vec d, ∫⁻ y, ‖k (x - y)‖ₑ = ENNReal.ofReal (∫ z, ‖k z‖) := fun x => by
    rw [lintegral_sub_left_eq_self (fun z => ‖k z‖ₑ) x, hk_lin]
  have hcol : ∀ y : Vec d, ∫⁻ x, ‖k (x - y)‖ₑ = ENNReal.ofReal (∫ z, ‖k z‖) := fun y => by
    rw [lintegral_sub_right_eq_self (fun z => ‖k z‖ₑ) y, hk_lin]
  have hschur := schur_test_norm_sq_le (K := fun x y => k (x - y)) hK_meas hM hM
    (Eventually.of_forall fun x => (hrow x).le)
    (Eventually.of_forall fun y => (hcol y).le) hf
  simpa only [sq] using hschur

/-! ### 4. Householder Rotation and Exact 3D Radial Fourier Transform -/

/-- Householder reflection linear isometry equivalence on `Vec d` sending `stdBasis 0 ↦ u`
for any unit vector `u : Vec d` (`‖u‖ = 1`, `d ≥ 1`). -/
def householderToUnit {d : ℕ} (hd : 0 < d) (u : Vec d) (_hu : ‖u‖ = 1) :
    Vec d ≃ₗᵢ[ℝ] Vec d := by
  classical
  let e0 : Vec d := stdBasis ⟨0, hd⟩
  by_cases h : u = e0
  · exact LinearIsometryEquiv.refl ℝ (Vec d)
  · let w : Vec d := ‖u - e0‖⁻¹ • (u - e0)
    have hne : u - e0 ≠ 0 := sub_ne_zero.mpr h
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
    have hw_sq : ⟪w, w⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    let f : Vec d → Vec d := fun x => x - (2 * ⟪w, x⟫_ℝ) • w
    have hf_add : ∀ x y, f (x + y) = f x + f y := fun x y => by
      simp only [f, inner_add_right, mul_add, add_smul]; abel
    have hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x := fun c x => by
      simp only [f, inner_smul_right, smul_sub, smul_smul]; ring_nf
    have hf_inv : ∀ x, f (f x) = x := fun x => by
      have hwx : ⟪w, f x⟫_ℝ = -⟪w, x⟫_ℝ := by
        simp only [f, inner_sub_right, inner_smul_right, hw_sq]; ring
      simp only [f]
      rw [hwx]
      simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [f, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw_norm, mul_one, sq_abs,
          inner_smul_right, real_inner_comm x w]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    exact
      { toLinearEquiv :=
          { toFun := f
            invFun := f
            map_add' := hf_add
            map_smul' := hf_smul
            left_inv := hf_inv
            right_inv := hf_inv }
        norm_map' := hf_norm }

lemma householderToUnit_apply_zero {d : ℕ} (hd : 0 < d) (u : Vec d) (hu : ‖u‖ = 1) :
    householderToUnit hd u hu (stdBasis ⟨0, hd⟩) = u := by
  classical
  let e0 : Vec d := stdBasis ⟨0, hd⟩
  dsimp only [householderToUnit]
  split_ifs with h
  · exact h.symm
  · dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hne : ‖u - e0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have he0 : ‖e0‖ = 1 := norm_stdBasis ⟨0, hd⟩
    have hdiff_sq : ‖u - e0‖ ^ 2 = 2 * (1 - ⟪u, e0⟫_ℝ) := by
      rw [norm_sub_sq_real, hu, he0]; ring
    have hinner : ⟪u - e0, e0⟫_ℝ = -(1 - ⟪u, e0⟫_ℝ) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]; ring
    have hcoeff : 2 * ⟪‖u - e0‖⁻¹ • (u - e0), e0⟫_ℝ * ‖u - e0‖⁻¹ = -1 := by
      rw [inner_smul_left, RCLike.conj_to_real, hinner]
      have hsq_ne : ‖u - e0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have : 2 * (‖u - e0‖⁻¹ * -(1 - ⟪u, e0⟫_ℝ)) * ‖u - e0‖⁻¹ =
          -(2 * (1 - ⟪u, e0⟫_ℝ)) / ‖u - e0‖ ^ 2 := by ring
      rw [this, ← hdiff_sq, neg_div_self hsq_ne]
    rw [smul_smul, hcoeff, neg_one_smul, sub_neg_eq_add]
    abel

/-- Measure-preserving splitting `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` via `k ↦ (k 0, (k 1, k 2))`. -/
private def vec3Split : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun := fun k => (k 0, (k 1, k 2))
  invFun := fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, p.2.1, p.2.2]
  left_inv := fun k => by
    ext i; fin_cases i <;> rfl
  right_inv := fun ⟨x, y, z⟩ => rfl
  measurable_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)
  measurable_invFun := by
    have hcont : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, p.2.1, p.2.2]) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    exact hcont.measurable

private lemma vec3Split_symm_apply (x y z : ℝ) :
    vec3Split.symm (x, (y, z)) = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z] := rfl

private lemma measurePreserving_vec3Split :
    MeasurePreserving vec3Split (volume : Measure Vec3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  let e1 : Vec3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving e3 volume (volume.prod volume) :=
    volume_preserving_finTwoArrow ℝ
  have hcomp : MeasurePreserving ((e1.trans e2).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3))
      volume (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)
  have heq : ⇑((e1.trans e2).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)) =
      ⇑vec3Split := by
    ext k <;> rfl
  rwa [heq] at hcomp

private lemma norm_vec3Split_symm (x y z : ℝ) :
    ‖vec3Split.symm (x, (y, z))‖ = Real.sqrt (x ^ 2 + (y ^ 2 + z ^ 2)) := by
  rw [vec3Split_symm_apply, EuclideanSpace.norm_eq]
  simp only [WithLp.equiv_symm_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- Exact 1D exponential integral `∫_{-ρ}^{ρ} e^{i r x} dx = 2 sin(ρ r) / r` for `r ≠ 0`. -/
private lemma intervalIntegral_cexp_I_mul_symm {r : ℝ} (hr : r ≠ 0) (ρ : ℝ) :
    ∫ x in (-ρ)..ρ, Complex.exp (Complex.I * ((r * x : ℝ) : ℂ)) =
      (((2 * Real.sin (ρ * r) / r : ℝ)) : ℂ) := by
  let F : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((r * x : ℝ) : ℂ)) / (Complex.I * (r : ℂ))
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hIr : Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hrC
  have hderiv : ∀ x ∈ Set.uIcc (-ρ) ρ,
      HasDerivAt F (Complex.exp (Complex.I * ((r * x : ℝ) : ℂ))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((r * t : ℝ) : ℂ)) (Complex.I * (r : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 := h1.const_mul (Complex.I * (r : ℂ))
      convert h2 using 1
      · ext t; push_cast; ring
      · ring
    have hexp := hlin.cexp
    have hdiv := hexp.div_const (Complex.I * (r : ℂ))
    convert hdiv using 1
    field_simp [hIr, hrC]
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * ((r * x : ℝ) : ℂ))) volume (-ρ) ρ :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  rw [← sub_div]
  have hsin : (Real.sin (ρ * r) : ℂ) =
      (Complex.exp (Complex.I * ((r * ρ : ℝ) : ℂ)) - Complex.exp (Complex.I * ((r * (-ρ) : ℝ) : ℂ))) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((ρ * r : ℝ) : ℂ) * Complex.I = Complex.I * ((r * ρ : ℝ) : ℂ) := by push_cast; ring
    have h2 : -((ρ * r : ℝ) : ℂ) * Complex.I = Complex.I * ((r * (-ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  rw [Complex.ofReal_div, Complex.ofReal_mul (2 : ℝ) (Real.sin (ρ * r)), hsin]
  push_cast
  field_simp [hIr, Complex.I_ne_zero, hrC]

/-- **Exact 3D Radial Fourier Transform on a Ball** (`z ≠ 0`):
for any `R > 0`, any continuous radial profile `g : ℝ → ℂ` on `[0, R]`, and any `z ≠ 0` in `ℝ³`:
`∫_{‖k‖ < R} g(‖k‖) e^{i ⟪k, z⟫} dk = (4π / ‖z‖) ∫₀^R ρ g(ρ) sin(ρ ‖z‖) dρ`. -/
theorem radialFourier3D_ball {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc 0 R)) {z : Vec3} (hz : z ≠ 0) :
    ∫ k in Metric.ball (0 : Vec3) R, g ‖k‖ * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
      (((4 * Real.pi / ‖z‖ : ℝ)) : ℂ) *
        ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) * g ρ * (Real.sin (ρ * ‖z‖) : ℂ) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : Vec3 := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
  let Q : Vec3 ≃ₗᵢ[ℝ] Vec3 := householderToUnit (by norm_num) u hu
  have hQ0 : Q (stdBasis (0 : Fin 3)) = u := householderToUnit_apply_zero (by norm_num) u hu
  -- Step 1: Rotate `z` to `‖z‖ • e₀` using `Q`
  have hrot : ∫ k in Metric.ball (0 : Vec3) R, g ‖k‖ * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) =
      ∫ k in Metric.ball (0 : Vec3) R, g ‖k‖ * Complex.exp (Complex.I * ((‖z‖ * k 0 : ℝ) : ℂ)) := by
    have hball : Q ⁻¹' Metric.ball (0 : Vec3) R = Metric.ball (0 : Vec3) R := by
      ext k; simp [Metric.mem_ball, dist_zero_right]
    have hmp := Q.measurePreserving
    have hset := hmp.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding
      (fun k : Vec3 => g ‖k‖ * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))) (Metric.ball 0 R)
    rw [hball] at hset
    rw [← hset]
    refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
    rw [Q.norm_map]
    have hinner : ⟪Q k, z⟫_ℝ = ‖z‖ * k 0 := by
      have hz_eq : z = ‖z‖ • Q (stdBasis (0 : Fin 3)) := by
        rw [hQ0, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      conv_lhs => rw [hz_eq]
      rw [inner_smul_right, Q.inner_map_map, real_inner_comm]
      have hstd : ⟪stdBasis (0 : Fin 3), k⟫_ℝ = k 0 := by
        simp [stdBasis, PiLp.inner_apply]
      rw [hstd]
    rw [hinner]
  rw [hrot]
  -- Step 2: Split `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` and apply 2D polar coordinates in `(k 1, k 2)`
  let F : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    (Metric.ball (0 : Vec3) R).indicator
      (fun k => g ‖k‖ * Complex.exp (Complex.I * ((‖z‖ * k 0 : ℝ) : ℂ))) (vec3Split.symm p)
  have hF_int : Integrable F (volume.prod (volume.prod volume)) := by
    have hball_int : Integrable
        ((Metric.ball (0 : Vec3) R).indicator
          (fun k => g ‖k‖ * Complex.exp (Complex.I * ((‖z‖ * k 0 : ℝ) : ℂ)))) volume := by
      rw [integrable_indicator_iff measurableSet_ball]
      have hcont : ContinuousOn (fun k : Vec3 => g ‖k‖ * Complex.exp (Complex.I * ((‖z‖ * k 0 : ℝ) : ℂ)))
          (Metric.closedBall 0 R) := by
        refine (hg.comp continuous_norm.continuousOn ?_).mul ?_
        · intro k hk; exact ⟨norm_nonneg k, by simpa [Metric.mem_closedBall, dist_zero_right] using hk⟩
        · exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)))).continuousOn
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    exact measurePreserving_vec3Split.symm.integrable_comp_emb vec3Split.symm.measurableEmbedding |>.mpr hball_int
  have hsplit : ∫ k in Metric.ball (0 : Vec3) R,
        g ‖k‖ * Complex.exp (Complex.I * ((‖z‖ * k 0 : ℝ) : ℂ)) =
      ∫ x : ℝ, ∫ p : ℝ × ℝ, F (x, p) := by
    rw [← integral_indicator measurableSet_ball,
      ← measurePreserving_vec3Split.symm.integral_comp vec3Split.symm.measurableEmbedding,
      integral_prod F hF_int]
    rfl
  rw [hsplit]
  -- Evaluate the inner 2D integral `∫ p : ℝ × ℝ, F (x, p)` for each `x` via `polarCoord` + `s ↦ √(x² + s²)`
  have hinner_x : ∀ x : ℝ, ∫ p : ℝ × ℝ, F (x, p) =
      if |x| < R then
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * ((‖z‖ * x : ℝ) : ℂ)) *
          ∫ ρ in |x|..R, (ρ : ℂ) * g ρ
      else 0 := by
    intro x
    split_ifs with hx
    · rw [← integral_comp_polarCoord_symm]
      have hrad : ∀ p ∈ polarCoord.target,
          p.1 • F (x, polarCoord.symm p) =
            Complex.exp (Complex.I * ((‖z‖ * x : ℝ) : ℂ)) *
              if p.1 < Real.sqrt (R ^ 2 - x ^ 2) then
                (p.1 : ℂ) * g (Real.sqrt (x ^ 2 + p.1 ^ 2))
              else 0 := by
        rintro ⟨s, θ⟩ ⟨hs, _hθ⟩
        dsimp only [F]
        rw [polarCoord_symm_apply]
        have htrig : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
          have := Real.cos_sq_add_sin_sq θ
          nlinarith
        have hnorm_p : ‖vec3Split.symm (x, (s * Real.cos θ, s * Real.sin θ))‖ = Real.sqrt (x ^ 2 + s ^ 2) := by
          rw [norm_vec3Split_symm, htrig]
        have hcond : Real.sqrt (x ^ 2 + s ^ 2) < R ↔ s < Real.sqrt (R ^ 2 - x ^ 2) := by
          have hx2 : x ^ 2 < R ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
          constructor
          · intro h1
            have h2 : x ^ 2 + s ^ 2 < R ^ 2 := by
              have := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + s ^ 2)
              nlinarith [Real.sqrt_nonneg (x ^ 2 + s ^ 2)]
            rw [Real.lt_sqrt (le_of_lt hs)]
            linarith
          · intro h1
            rw [Real.lt_sqrt (le_of_lt hs)] at h1
            rw [Real.sqrt_lt' hR]
            linarith
        by_cases hc : s < Real.sqrt (R ^ 2 - x ^ 2)
        · have hmem : vec3Split.symm (x, (s * Real.cos θ, s * Real.sin θ)) ∈ Metric.ball (0 : Vec3) R := by
            rw [Metric.mem_ball, dist_zero_right, hnorm_p]; exact hcond.mpr hc
          rw [Set.indicator_of_mem hmem, hnorm_p, Complex.real_smul]
          simp only [hc, ↓reduceIte]
          have h0 : (vec3Split.symm (x, (s * Real.cos θ, s * Real.sin θ))) 0 = x := rfl
          rw [h0]; ring
        · have hnot : vec3Split.symm (x, (s * Real.cos θ, s * Real.sin θ)) ∉ Metric.ball (0 : Vec3) R := by
            rw [Metric.mem_ball, dist_zero_right, hnorm_p]; exact mt hcond.mp hc
          rw [Set.indicator_of_notMem hnot, smul_zero]
          simp only [hc, ↓reduceIte, mul_zero]
      rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrad, polarCoord_target]
      have hθ_int : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        rw [setIntegral_const, Complex.real_smul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
        push_cast; ring
      have hfactor : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
            Complex.exp (Complex.I * ((‖z‖ * x : ℝ) : ℂ)) *
              (if p.1 < Real.sqrt (R ^ 2 - x ^ 2) then
                (p.1 : ℂ) * g (Real.sqrt (x ^ 2 + p.1 ^ 2))
              else 0) =
          (∫ s in Set.Ioi (0 : ℝ),
              Complex.exp (Complex.I * ((‖z‖ * x : ℝ) : ℂ)) *
                (if s < Real.sqrt (R ^ 2 - x ^ 2) then
                  (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2))
                else 0)) * (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) := by
        rw [Measure.volume_eq_prod, ← setIntegral_prod_mul]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => by simp
      rw [hfactor, hθ_int, integral_const_mul]
      set S : ℝ := Real.sqrt (R ^ 2 - x ^ 2)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (by nlinarith [sq_abs x, abs_nonneg x])
      have hcut : ∫ s in Set.Ioi (0 : ℝ), (if s < S then (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2)) else 0) =
          ∫ s in (0 : ℝ)..S, (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2)) := by
        rw [intervalIntegral.integral_of_le hS_pos.le, integral_Ioc_eq_integral_Ioo]
        have hsub : Set.Ioo 0 S ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
        have hind : ∫ s in Set.Ioi (0 : ℝ), (if s < S then (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2)) else 0) =
            ∫ s in Set.Ioi (0 : ℝ), (Set.Ioo 0 S).indicator (fun s => (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2))) s := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioi.mp hs, true_and]
        rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
      rw [hcut]
      have hsubst : ∫ s in (0 : ℝ)..S, (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2)) =
          ∫ ρ in |x|..R, (ρ : ℂ) * g ρ := by
        let h_sq : ℝ → ℂ := fun t => g (Real.sqrt t)
        have hh_sq_cont : ContinuousOn h_sq (Set.Icc (x ^ 2) (R ^ 2)) := by
          refine hg.comp Real.continuous_sqrt.continuousOn fun t ht => ?_
          exact ⟨Real.sqrt_nonneg t, (Real.sqrt_le_left hR.le).mpr ht.2⟩
        have hsub_C : ∀ {a b : ℝ} {f f' : ℝ → ℝ},
            (∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t) →
            ContinuousOn f' (Set.uIcc a b) →
            ContinuousOn h_sq (f '' Set.uIcc a b) →
            Set.uIcc (f a) (f b) ⊆ Set.Icc (x ^ 2) (R ^ 2) →
            ∫ t in a..b, (f' t : ℝ) • h_sq (f t) = ∫ u in (f a)..(f b), h_sq u := by
          intro a b f f' hderiv hf' hh hsub
          have hf_cont : ContinuousOn f (Set.uIcc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
          have hintL : IntervalIntegrable (fun t => (f' t : ℝ) • h_sq (f t)) volume a b :=
            (hf'.smul (hh.comp hf_cont (Set.mapsTo_image f _))).intervalIntegrable
          have hintR : IntervalIntegrable h_sq volume (f a) (f b) :=
            (hh_sq_cont.mono hsub).intervalIntegrable
          apply Complex.ext
          · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintL,
              ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintR]
            have hre := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
              (f := f) (f' := f') (g := fun u => (h_sq u).re) hderiv hf'
              (Complex.continuous_re.comp_continuousOn hh)
            simpa only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Function.comp_apply, mul_comm] using hre
          · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hintL,
              ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hintR]
            have him := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
              (f := f) (f' := f') (g := fun u => (h_sq u).im) hderiv hf'
              (Complex.continuous_im.comp_continuousOn hh)
            simpa only [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Function.comp_apply, mul_comm] using him
        have hS2_add : x ^ 2 + S ^ 2 = R ^ 2 := by
          rw [Real.sq_sqrt (by nlinarith [sq_abs x, abs_nonneg x] : 0 ≤ R ^ 2 - x ^ 2)]; ring
        have hx2_le_R2 : x ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
        have hL_sub : ∫ s in (0 : ℝ)..S, (2 * s : ℝ) • h_sq (x ^ 2 + s ^ 2) =
            ∫ t in (x ^ 2)..(R ^ 2), h_sq t := by
          have h1 := hsub_C (a := 0) (b := S)
            (f := fun s => x ^ 2 + s ^ 2) (f' := fun s => 2 * s)
            (fun s _ => by
              have := ((hasDerivAt_pow 2 s).const_add (x ^ 2))
              simpa using this)
            (continuous_const.mul continuous_id).continuousOn
            (hh_sq_cont.mono (by
              intro t ht
              rcases ht with ⟨s, hs, rfl⟩
              rw [Set.uIcc_of_le hS_pos.le] at hs
              have hS2 : S ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs x, abs_nonneg x])
              exact ⟨by nlinarith [sq_nonneg s], by nlinarith [hs.1, hs.2]⟩))
            (by simp only [zero_pow two_ne_zero, add_zero, hS2_add, Set.uIcc_of_le hx2_le_R2]; exact subset_rfl)
          simpa only [zero_pow two_ne_zero, add_zero, hS2_add] using h1
        have hR_sub : ∫ ρ in |x|..R, (2 * ρ : ℝ) • h_sq (ρ ^ 2) =
            ∫ t in (x ^ 2)..(R ^ 2), h_sq t := by
          have h1 := hsub_C (a := |x|) (b := R)
            (f := fun ρ => ρ ^ 2) (f' := fun ρ => 2 * ρ)
            (fun ρ _ => by simpa using hasDerivAt_pow 2 ρ)
            (continuous_const.mul continuous_id).continuousOn
            (hh_sq_cont.mono (by
              intro t ht
              rcases ht with ⟨ρ, hρ, rfl⟩
              rw [Set.uIcc_of_le hx.le] at hρ
              exact ⟨by nlinarith [abs_nonneg x, sq_abs x, hρ.1], by nlinarith [hR.le, hρ.1, hρ.2, abs_nonneg x]⟩))
            (by rw [sq_abs, Set.uIcc_of_le hx2_le_R2])
          simpa only [sq_abs] using h1
        have heq2 : ∫ s in (0 : ℝ)..S, (2 * s : ℝ) • h_sq (x ^ 2 + s ^ 2) =
            ∫ ρ in |x|..R, (2 * ρ : ℝ) • h_sq (ρ ^ 2) := hL_sub.trans hR_sub.symm
        have hL2 : ∫ s in (0 : ℝ)..S, (2 * s : ℝ) • h_sq (x ^ 2 + s ^ 2) =
            (2 : ℂ) * ∫ s in (0 : ℝ)..S, (s : ℂ) * g (Real.sqrt (x ^ 2 + s ^ 2)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ => ?_
          simp only [h_sq, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        have hR2 : ∫ ρ in |x|..R, (2 * ρ : ℝ) • h_sq (ρ ^ 2) =
            (2 : ℂ) * ∫ ρ in |x|..R, (ρ : ℂ) * g ρ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ρ hρ => ?_
          rw [Set.uIcc_of_le hx.le] at hρ
          have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg x) hρ.1
          simp only [h_sq, Real.sqrt_sq hρ0, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        rw [hL2, hR2] at heq2
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) heq2
      rw [hsubst]
      ring
    · have hzero : ∀ p : ℝ × ℝ, F (x, p) = 0 := fun ⟨y, w⟩ => by
        dsimp only [F]
        refine Set.indicator_of_notMem ?_ _
        simp only [Metric.mem_ball, dist_zero_right, norm_vec3Split_symm, not_lt]
        have h2 : R ^ 2 ≤ x ^ 2 := by
          rw [not_lt] at hx
          have := sq_abs x
          nlinarith [abs_nonneg x]
        rw [Real.le_sqrt (le_of_lt hR) (by positivity)]
        nlinarith [sq_nonneg y, sq_nonneg w]
      simp [hzero]
  simp_rw [hinner_x]
  let T : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < R ∧ -p.2 < p.1 ∧ p.1 < p.2}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        ((measurableSet_lt measurable_snd.neg measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd)))
  let H : ℝ × ℝ → ℂ := fun p =>
    T.indicator (fun p => Complex.exp (Complex.I * ((‖z‖ * p.1 : ℝ) : ℂ)) * ((p.2 : ℂ) * g p.2)) p
  have hH_int : Integrable H (volume.prod volume) := by
    rw [integrable_indicator_iff hT_meas]
    have hsub : T ⊆ Set.Icc (-R) R ×ˢ Set.Icc 0 R := by
      rintro ⟨x, ρ⟩ ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨h1.le, h2.le⟩⟩
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((‖z‖ * p.1 : ℝ) : ℂ)) * ((p.2 : ℂ) * g p.2))
        (Set.Icc (-R) R ×ˢ Set.Icc 0 R) := by
      refine Continuous.continuousOn ?_ |>.mul ?_
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))
      · exact (Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
          (hg.comp continuous_snd.continuousOn fun p hp => hp.2)
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hL_fub : ∫ x : ℝ, (if |x| < R then
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * ((‖z‖ * x : ℝ) : ℂ)) *
          ∫ ρ in |x|..R, (ρ : ℂ) * g ρ else 0) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ x : ℝ, ∫ ρ : ℝ, H (x, ρ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    split_ifs with hx
    · rw [mul_assoc, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only [H]
      simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Set.mem_Ioo]
      have hiff : (0 < ρ ∧ ρ < R ∧ -ρ < x ∧ x < ρ) ↔ (|x| < ρ ∧ ρ < R) := by
        rw [abs_lt]
        constructor
        · rintro ⟨_, h2, h3, h4⟩; exact ⟨⟨h3, h4⟩, h2⟩
        · rintro ⟨⟨h3, h4⟩, h2⟩
          exact ⟨lt_of_le_of_lt (abs_nonneg x) (abs_lt.mpr ⟨h3, h4⟩), h2, h3, h4⟩
      simp only [hiff]
    · have hzero : ∀ ρ : ℝ, H (x, ρ) = 0 := fun ρ => by
        dsimp only [H]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨_, h2, h3, h4⟩
        exact hx ((abs_lt.mpr ⟨h3, h4⟩).trans h2)
      simp [hzero]
  rw [hL_fub, integral_integral_swap hH_int]
  have hR_fub : ∫ ρ : ℝ, ∫ x : ℝ, H (x, ρ) =
      ∫ ρ in (0 : ℝ)..R, (((2 * Real.sin (ρ * ‖z‖) / ‖z‖ : ℝ)) : ℂ) * ((ρ : ℂ) * g ρ) := by
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    by_cases hρ : ρ ∈ Set.Ioo 0 R
    · rw [Set.indicator_of_mem hρ]
      have hslice : (fun x : ℝ => H (x, ρ)) =
          (Set.Ioo (-ρ) ρ).indicator (fun x =>
            Complex.exp (Complex.I * ((‖z‖ * x : ℝ) : ℂ)) * ((ρ : ℂ) * g ρ)) := by
        ext x
        dsimp only [H]
        simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Set.mem_Ioo, hρ.1, hρ.2, true_and]
      rw [hslice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [hρ.1]),
        intervalIntegral.integral_mul_const, intervalIntegral_cexp_I_mul_symm hz_pos.ne' ρ]
    · rw [Set.indicator_of_notMem hρ]
      have hzero : ∀ x : ℝ, H (x, ρ) = 0 := fun x => by
        dsimp only [H]
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨h1, h2, _, _⟩
        exact hρ ⟨h1, h2⟩
      simp [hzero]
  rw [hR_fub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
  ring

/-- **Exact 3D Radial Integral on a Ball** (`z = 0`):
`∫_{‖k‖ < R} g(‖k‖) dk = 4π ∫₀^R ρ² g(ρ) dρ`. -/
theorem radialFourier3D_ball_zero {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc 0 R)) :
    ∫ k in Metric.ball (0 : Vec3) R, g ‖k‖ =
      ((4 * Real.pi : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ) * g ρ := by
  have hlim_L : Tendsto (fun t : ℝ => ∫ k in Metric.ball (0 : Vec3) R,
        g ‖k‖ * Complex.exp (Complex.I * (⟪k, t • stdBasis (0 : Fin 3)⟫_ℝ : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ k in Metric.ball (0 : Vec3) R, g ‖k‖)) := by
    have hg_int : Integrable (fun k : Vec3 => ‖g ‖k‖‖) (volume.restrict (Metric.ball 0 R)) := by
      have hcont : ContinuousOn (fun k : Vec3 => ‖g ‖k‖‖) (Metric.closedBall 0 R) :=
        (hg.comp continuous_norm.continuousOn fun k hk =>
          ⟨norm_nonneg k, by simpa [Metric.mem_closedBall, dist_zero_right] using hk⟩).norm
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖g ‖k‖‖) ?_ ?_ hg_int ?_
    · refine Eventually.of_forall fun t => ?_
      have hcont : ContinuousOn (fun k : Vec3 =>
            g ‖k‖ * Complex.exp (Complex.I * (⟪k, t • stdBasis (0 : Fin 3)⟫_ℝ : ℂ)))
          (Metric.ball 0 R) :=
        (hg.comp continuous_norm.continuousOn fun k hk =>
          ⟨norm_nonneg k, (by simpa [Metric.mem_ball, dist_zero_right] using hk : ‖k‖ < R).le⟩).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_ball
    · refine Eventually.of_forall fun t => Eventually.of_forall fun k => ?_
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    · refine Eventually.of_forall fun k => ?_
      have hinner_eq : ∀ t : ℝ, ⟪k, t • stdBasis (0 : Fin 3)⟫_ℝ = t * k 0 := fun t => by
        rw [inner_smul_right]; simp [stdBasis, PiLp.inner_apply]
      have hc_t : Continuous (fun t : ℝ =>
          g ‖k‖ * Complex.exp (Complex.I * ((t * k 0 : ℝ) : ℂ))) := by fun_prop
      have h0 : g ‖k‖ = g ‖k‖ * Complex.exp (Complex.I * (((0 : ℝ) * k 0 : ℝ) : ℂ)) := by simp
      simp_rw [hinner_eq]
      conv_rhs => rw [h0]
      exact (hc_t.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun t : ℝ => (((4 * Real.pi / t : ℝ)) : ℂ) *
        ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) * g ρ * (Real.sin (ρ * t) : ℂ))
      (𝓝[>] 0) (𝓝 (((4 * Real.pi : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..R, ((ρ ^ 2 : ℝ) : ℂ) * g ρ)) := by
    have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (((4 * Real.pi / t : ℝ)) : ℂ) * ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) * g ρ * (Real.sin (ρ * t) : ℂ) =
        ((4 * Real.pi : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) * g ρ * ((Real.sin (ρ * t) / t : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ => ?_
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt ht)]
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    refine tendsto_const_nhds.mul ?_
    have hdom : Integrable (fun ρ : ℝ => ρ ^ 2 * ‖g ρ‖) (volume.restrict (Set.Ioc 0 R)) := by
      have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ 2 * ‖g ρ‖) (Set.Icc 0 R) :=
        (continuous_pow 2).continuousOn.mul hg.norm
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    simp_rw [intervalIntegral.integral_of_le hR.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun ρ => ρ ^ 2 * ‖g ρ‖) ?_ ?_ hdom ?_
    · refine Eventually.of_forall fun t => ?_
      have hcont : ContinuousOn (fun ρ : ℝ => (ρ : ℂ) * g ρ * ((Real.sin (ρ * t) / t : ℝ) : ℂ)) (Set.Ioc 0 R) :=
        ((Complex.continuous_ofReal.continuousOn.mul (hg.mono Set.Ioc_subset_Icc_self)).mul
          (Complex.continuous_ofReal.comp
            ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).div_const t)).continuousOn)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Real.norm_eq_abs, abs_div, abs_of_pos ht]
      have hsin : |Real.sin (ρ * t)| ≤ ρ * t := by
        calc |Real.sin (ρ * t)| ≤ |ρ * t| := Real.abs_sin_le_abs
          _ = ρ * t := abs_of_nonneg (mul_nonneg hρ.1.le ht.le)
      have hdiv : |Real.sin (ρ * t)| / t ≤ ρ := (div_le_iff₀ ht).mpr hsin
      calc ρ * ‖g ρ‖ * (|Real.sin (ρ * t)| / t)
          ≤ ρ * ‖g ρ‖ * ρ := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hρ.1.le (norm_nonneg _))
        _ = ρ ^ 2 * ‖g ρ‖ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ _
      have hsin_lim : Tendsto (fun t : ℝ => Real.sin (ρ * t) / t) (𝓝[>] 0) (𝓝 ρ) := by
        have hd : HasDerivAt (fun t : ℝ => Real.sin (ρ * t)) ρ 0 := by
          have hmul : HasDerivAt (fun t : ℝ => ρ * t) ρ 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ρ
          have hcomp := (Real.hasDerivAt_sin (ρ * 0)).comp 0 hmul
          have hfn : Real.sin ∘ (fun t : ℝ => ρ * t) = fun t => Real.sin (ρ * t) := rfl
          rw [hfn] at hcomp
          simpa using hcomp
        have hsl := hd.tendsto_slope_zero_right
        simpa [slope_def_field, div_eq_inv_mul] using hsl
      have htarget : ((ρ ^ 2 : ℝ) : ℂ) * g ρ = (ρ : ℂ) * g ρ * (ρ : ℂ) := by push_cast; ring
      rw [htarget]
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto ρ |>.comp hsin_lim)
  have hagree : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ k in Metric.ball (0 : Vec3) R,
        g ‖k‖ * Complex.exp (Complex.I * (⟪k, t • stdBasis (0 : Fin 3)⟫_ℝ : ℂ))) =
      (((4 * Real.pi / t : ℝ)) : ℂ) *
        ∫ ρ in (0 : ℝ)..R, (ρ : ℂ) * g ρ * (Real.sin (ρ * t) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hne : t • stdBasis (0 : Fin 3) ≠ 0 := by
      intro h0
      have hnorm : ‖t • stdBasis (0 : Fin 3)‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg ht.le] at hnorm
      linarith
    have hnorm : ‖t • stdBasis (0 : Fin 3)‖ = t := by
      rw [norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg ht.le]
    simpa only [hnorm] using radialFourier3D_ball hR hg hne
  exact tendsto_nhds_unique (hlim_L.congr' hagree) hlim_R

end PauliFierzUV.Foundations.Analysis.Fourier
