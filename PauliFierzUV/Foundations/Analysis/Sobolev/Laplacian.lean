import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PauliFierzUV.Foundations.Operators.Unbounded
import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import PauliFierzUV.Foundations.Operators.QuadraticForm
import PauliFierzUV.Foundations.Operators.Friedrichs
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.Density
import PauliFierzUV.Foundations.Analysis.Sobolev.HardyRellich
import PauliFierzUV.Foundations.Analysis.Sobolev.YukawaKernel

/-!
# Self-Adjoint Negative Laplacian `-Δ` on `L²(ℝ^d; ℂ)`

This module constructs:
1. General self-adjoint real multiplication operators `multOpReal μ m hm` on `Lp ℂ 2 μ`,
   together with lower semiboundedness and explicit real resolvents.
2. The momentum-space multiplier `momSqOp d` (`M_{‖k‖²}`) and the full-space self-adjoint
   negative Laplacian `negLaplacian d := (momSqOp d).conjUnitary (physFourierₗᵢ d).symm`,
   proving `IsSemiboundedBelow 0` and `infSpectrum (negLaplacian d).toPMap = 0`.
3. Fourier derivative identities on `C¹_c(ℝ^d)` / `C²_c(ℝ^d)` and Plancherel's identity for
   weak gradients on `H¹(ℝ^d)`:
   `InH1D d ψ ↔ MemLp (fun k => (‖k‖ : ℂ) * (physFourierₗᵢ d ψ) k) 2 volume` and
   `∫ ‖weakGradD d ψ x‖² dx = ∫ ‖k‖² ‖(physFourierₗᵢ d ψ) k‖² dk`.
4. Exact identification of the canonical quadratic form `(negLaplacian d).form` with the closed
   Dirichlet form on `H¹(ℝ^d)`.
5. Exact identification of the shifted resolvent `(-Δ + λ)⁻¹` (`λ > 0`) with convolution by
   `yukawaKernel d 2 lam`, yielding positivity preservation and positivity improvement.
-/

noncomputable section

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators InnerProductSpace ContDiff

namespace PauliFierzUV.Foundations.Analysis

open PauliFierzUV.Foundations.Operators
open PauliFierzUV.Foundations.Analysis.Fourier
open PauliFierzUV.Foundations.Analysis.Sobolev

/-! ### 1. General Self-Adjoint Real Multiplication Operators on `Lp ℂ 2 μ` -/

section MultOpReal

variable {α : Type*} [MeasurableSpace α]

/-- Domain of the multiplication operator `f ↦ (m : ℂ) * f` on `Lp ℂ 2 μ`. -/
def multOpRealDomain (μ : Measure α) (m : α → ℝ) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f : Lp ℂ 2 μ | MemLp (fun x => (m x : ℂ) * (f : α → ℂ) x) 2 μ}
  add_mem' := fun {f g} hf hg => by
    refine (hf.add hg).ae_eq ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [Pi.add_apply, hx, mul_add]
  zero_mem' := by
    refine (MemLp.zero (p := 2) (μ := μ) : MemLp (fun _ : α => (0 : ℂ)) 2 μ).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    change (0 : ℂ) = (m x : ℂ) * ((0 : Lp ℂ 2 μ) : α → ℂ) x
    rw [hx, Pi.zero_apply, mul_zero]
  smul_mem' := fun c {f} hf => by
    refine (hf.const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul]
    ring

/-- The multiplication operator `f ↦ (m : ℂ) * f` as a `LinearPMap` on `Lp ℂ 2 μ`. -/
def multOpRealPMap (μ : Measure α) (m : α → ℝ) : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ where
  domain := multOpRealDomain μ m
  toFun :=
    { toFun := fun f => f.2.toLp (fun x => (m x : ℂ) * (f.1 : α → ℂ) x)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(f + g).2.coeFn_toLp,
          Lp.coeFn_add (f.2.toLp _) (g.2.toLp _), f.2.coeFn_toLp, g.2.coeFn_toLp,
          Lp.coeFn_add f.1 g.1] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4]
        change (m x : ℂ) * ((f.1 + g.1 : Lp ℂ 2 μ) : α → ℂ) x = _
        rw [h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(c • f).2.coeFn_toLp,
          Lp.coeFn_smul c (f.2.toLp _), f.2.coeFn_toLp, Lp.coeFn_smul c f.1] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3]
        change (m x : ℂ) * ((c • f.1 : Lp ℂ 2 μ) : α → ℂ) x = _
        rw [h4]; ring }

lemma multOpRealPMap_coeFn_ae (μ : Measure α) (m : α → ℝ) (f : (multOpRealPMap μ m).domain) :
    ((multOpRealPMap μ m f : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x => (m x : ℂ) * (f.1 : α → ℂ) x :=
  f.2.coeFn_toLp

theorem multOpRealPMap_isSymmetric (μ : Measure α) (m : α → ℝ) :
    (multOpRealPMap μ m).IsSymmetric := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multOpRealPMap_coeFn_ae μ m f, multOpRealPMap_coeFn_ae μ m g] with x hf hg
  simp only [RCLike.inner_apply, hf, hg, map_mul, Complex.conj_ofReal]
  ring

private lemma multOpRealPMap_range_subScalar_eq_top (μ : Measure α) {m : α → ℝ}
    (hm : AEStronglyMeasurable m μ) (z : ℂ) (hz : z.im ≠ 0) :
    LinearMap.range ((multOpRealPMap μ m).subScalar z).toFun = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro g
  have hden_ge : ∀ x : α, |z.im| ≤ ‖(m x : ℂ) - z‖ := fun x => by
    have h1 : |z.im| = |((m x : ℂ) - z).im| := by simp
    rw [h1]
    exact Complex.abs_im_le_norm _
  have hden_pos : ∀ x : α, 0 < ‖(m x : ℂ) - z‖ := fun x =>
    lt_of_lt_of_le (abs_pos.mpr hz) (hden_ge x)
  have hinv_meas : AEStronglyMeasurable (fun x : α => ((m x : ℂ) - z)⁻¹) μ :=
    (measurable_inv.comp_aemeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable
  let fFn : α → ℂ := fun x => ((m x : ℂ) - z)⁻¹ * (g : α → ℂ) x
  have hf_mem : MemLp fFn 2 μ := by
    refine ((Lp.memLp g).norm.const_mul |z.im|⁻¹).mono'
      (hinv_meas.mul (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun x => ?_)
    dsimp only [fFn]
    rw [norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact inv_anti₀ (abs_pos.mpr hz) (hden_ge x)
  let f : Lp ℂ 2 μ := hf_mem.toLp fFn
  have hmf_mem : f ∈ (multOpRealPMap μ m).domain := by
    change MemLp (fun x => (m x : ℂ) * (f : α → ℂ) x) 2 μ
    have hbd : ∀ x : α, ‖(m x : ℂ) * ((m x : ℂ) - z)⁻¹‖ ≤ 1 + ‖z‖ / |z.im| := fun x => by
      have hne : (m x : ℂ) - z ≠ 0 := norm_ne_zero_iff.mp (hden_pos x).ne'
      have hrew : (m x : ℂ) * ((m x : ℂ) - z)⁻¹ = 1 + z * ((m x : ℂ) - z)⁻¹ := by
        field_simp [hne]; ring
      rw [hrew]
      calc ‖(1 : ℂ) + z * ((m x : ℂ) - z)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖z * ((m x : ℂ) - z)⁻¹‖ := norm_add_le _ _
        _ = 1 + ‖z‖ * ‖(m x : ℂ) - z‖⁻¹ := by rw [norm_one, norm_mul, norm_inv]
        _ ≤ 1 + ‖z‖ * |z.im|⁻¹ := by
            gcongr
            exact hden_ge x
        _ = 1 + ‖z‖ / |z.im| := by rw [div_eq_mul_inv]
    have hFn_mem : MemLp (fun x => (m x : ℂ) * fFn x) 2 μ := by
      refine ((Lp.memLp g).norm.const_mul (1 + ‖z‖ / |z.im|)).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul hf_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      dsimp only [fFn]
      rw [← mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
    refine hFn_mem.ae_eq ?_
    filter_upwards [hf_mem.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨⟨f, hmf_mem⟩, ?_⟩
  change multOpRealPMap μ m ⟨f, hmf_mem⟩ - z • f = g
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (multOpRealPMap μ m ⟨f, hmf_mem⟩) (z • f),
    multOpRealPMap_coeFn_ae μ m ⟨f, hmf_mem⟩, Lp.coeFn_smul z f, hf_mem.coeFn_toLp] with x h1 h2 h3 h4
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h3
  rw [h1, h2, h3, h4]
  dsimp only [fFn]
  have hne : (m x : ℂ) - z ≠ 0 := norm_ne_zero_iff.mp (hden_pos x).ne'
  calc (m x : ℂ) * (((m x : ℂ) - z)⁻¹ * (g : α → ℂ) x) -
        z * (((m x : ℂ) - z)⁻¹ * (g : α → ℂ) x)
      = ((m x : ℂ) - z) * ((m x : ℂ) - z)⁻¹ * (g : α → ℂ) x := by ring
    _ = (g : α → ℂ) x := by rw [mul_inv_cancel₀ hne, one_mul]

theorem multOpRealPMap_isSelfAdjoint (μ : Measure α) {m : α → ℝ}
    (hm : AEStronglyMeasurable m μ) :
    IsSelfAdjoint (multOpRealPMap μ m) := by
  refine isSelfAdjoint_of_range_subScalar_pm_I (multOpRealPMap_isSymmetric μ m) (μ := 1) one_ne_zero ?_ ?_
  · exact multOpRealPMap_range_subScalar_eq_top μ hm _ (by simp)
  · exact multOpRealPMap_range_subScalar_eq_top μ hm _ (by simp)

/-- Bundled self-adjoint multiplication operator `f ↦ (m : ℂ) * f` on `Lp ℂ 2 μ`. -/
def multOpReal (μ : Measure α) (m : α → ℝ) (hm : AEStronglyMeasurable m μ) :
    SelfAdjointOperator (Lp ℂ 2 μ) where
  toPMap := multOpRealPMap μ m
  isSelfAdjoint := multOpRealPMap_isSelfAdjoint μ hm

theorem multOpReal_isSemiboundedBelow (μ : Measure α) {m : α → ℝ}
    (hm : AEStronglyMeasurable m μ) {c : ℝ} (hc : ∀ᵐ x ∂μ, c ≤ m x) :
    (multOpReal μ m hm).toPMap.IsSemiboundedBelow c := by
  refine ⟨multOpRealPMap_isSymmetric μ m, fun f => ?_⟩
  have hnorm_sq : ‖(f : Lp ℂ 2 μ)‖ ^ 2 = ∫ x, ‖(f.1 : α → ℂ) x‖ ^ 2 ∂μ := by
    have h1 : ((‖(f : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) = ⟪(f : Lp ℂ 2 μ), (f : Lp ℂ 2 μ)⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f : Lp ℂ 2 μ)).symm
    have h2 : ⟪(f : Lp ℂ 2 μ), (f : Lp ℂ 2 μ)⟫_ℂ = ((∫ x, ‖(f.1 : α → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun x => ⟪(f.1 : α → ℂ) x, (f.1 : α → ℂ) x⟫_ℂ) =
          fun x => ((‖(f.1 : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [hpt]
      exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f.1).norm.integrable_sq)
    exact Complex.ofReal_inj.mp (h1.trans h2)
  have hre : (⟪(f : Lp ℂ 2 μ), (multOpReal μ m hm).toPMap f⟫_ℂ).re =
      ∫ x, m x * ‖(f.1 : α → ℂ) x‖ ^ 2 ∂μ := by
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [multOpRealPMap_coeFn_ae μ m f] with x hx
    dsimp only [multOpReal]
    simp only [Complex.reCLM_apply, RCLike.inner_apply, hx]
    have hrew : (m x : ℂ) * (f.1 : α → ℂ) x * (starRingEnd ℂ) ((f.1 : α → ℂ) x) =
        (((m x * ‖(f.1 : α → ℂ) x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hrew, Complex.ofReal_re]
  rw [hnorm_sq, hre, ← integral_const_mul]
  have hintR : Integrable (fun x => m x * ‖(f.1 : α → ℂ) x‖ ^ 2) μ := by
    have h1 := (L2.integrable_inner (𝕜 := ℂ) f.1 (multOpRealPMap μ m f)).re
    refine h1.congr ?_
    filter_upwards [multOpRealPMap_coeFn_ae μ m f] with x hx
    simp only [RCLike.inner_apply, hx]
    change ((m x : ℂ) * (f.1 : α → ℂ) x * (starRingEnd ℂ) ((f.1 : α → ℂ) x)).re = _
    have hrew : (m x : ℂ) * (f.1 : α → ℂ) x * (starRingEnd ℂ) ((f.1 : α → ℂ) x) =
        (((m x * ‖(f.1 : α → ℂ) x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hrew, Complex.ofReal_re]
  refine integral_mono_ae (((Lp.memLp f.1).norm.integrable_sq).const_mul c) hintR ?_
  filter_upwards [hc] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- Explicit pointwise formula for the real resolvent `(M_m - rI)⁻¹` when `r < c ≤ m` a.e. -/
theorem multOpReal_resolvent_coe_ae (μ : Measure α) {m : α → ℝ}
    (hm : AEStronglyMeasurable m μ) {c r : ℝ} (hc : ∀ᵐ x ∂μ, c ≤ m x) (hr : r < c)
    (g : Lp ℂ 2 μ) :
    ((resolvent (multOpReal μ m hm).toPMap (r : ℂ) g : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
      fun x => (((m x - r)⁻¹ : ℝ) : ℂ) * (g : α → ℂ) x := by
  have hcr : 0 < c - r := sub_pos.mpr hr
  have hinv_meas : AEStronglyMeasurable (fun x : α => (((m x - r)⁻¹ : ℝ) : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_inv.comp_aemeasurable (hm.sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable
  have hmem_fn : ∀ y : Lp ℂ 2 μ,
      MemLp (fun x => (((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x) 2 μ := fun y => by
    refine ((Lp.memLp y).norm.const_mul (c - r)⁻¹).mono'
      (hinv_meas.mul (Lp.aestronglyMeasurable y)) ?_
    filter_upwards [hc] with x hx
    have hpos : 0 < m x - r := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hcr (by linarith)) (norm_nonneg _)
  let Rlin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun y => (hmem_fn y).toLp _
      map_add' := fun y₁ y₂ => by
        apply Lp.ext
        filter_upwards [(hmem_fn (y₁ + y₂)).coeFn_toLp, Lp.coeFn_add ((hmem_fn y₁).toLp _) ((hmem_fn y₂).toLp _),
          (hmem_fn y₁).coeFn_toLp, (hmem_fn y₂).coeFn_toLp, Lp.coeFn_add y₁ y₂] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun a y => by
        apply Lp.ext
        filter_upwards [(hmem_fn (a • y)).coeFn_toLp, Lp.coeFn_smul a ((hmem_fn y).toLp _),
          (hmem_fn y).coeFn_toLp, Lp.coeFn_smul a y] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
  have hR_bd : ∀ y : Lp ℂ 2 μ, ‖Rlin y‖ ≤ (c - r)⁻¹ * ‖y‖ := fun y => by
    have h1 : eLpNorm (Rlin y : α → ℂ) 2 μ ≤ ENNReal.ofReal (c - r)⁻¹ * eLpNorm (y : α → ℂ) 2 μ := by
      have h2 := eLpNorm_mono_ae (p := 2) (μ := μ)
        (f := fun x => (((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x)
        (g := fun x => (c - r)⁻¹ * ‖(y : α → ℂ) x‖)
        (hmem_fn y).aestronglyMeasurable (by
          filter_upwards [hc] with x hx
          have hpos : 0 < m x - r := by linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hcr.le) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hcr (by linarith)) (norm_nonneg _))
      have heq : eLpNorm (Rlin y : α → ℂ) 2 μ =
          eLpNorm (fun x => (((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x) 2 μ :=
        eLpNorm_congr_ae (hmem_fn y).coeFn_toLp
      rw [heq]
      refine h2.trans_eq ?_
      rw [show (fun x => (c - r)⁻¹ * ‖(y : α → ℂ) x‖) = (c - r)⁻¹ • fun x => ‖(y : α → ℂ) x‖ from rfl,
        eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hcr.le), eLpNorm_norm (y : α → ℂ)]
      exact Lp.aestronglyMeasurable y
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (inv_nonneg.mpr hcr.le), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top y)) h1
  let R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := LinearMap.mkContinuous Rlin (c - r)⁻¹ hR_bd
  have hReq : resolvent (multOpReal μ m hm).toPMap (r : ℂ) = R := by
    refine resolvent_eq_of_spec (fun y => ?_) (fun x => ?_)
    · have hdom : R y ∈ (multOpReal μ m hm).toPMap.domain := by
        change MemLp (fun x => (m x : ℂ) * (R y : α → ℂ) x) 2 μ
        have hfn : MemLp (fun x => (y : α → ℂ) x + (r : ℂ) * ((((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x)) 2 μ :=
          (Lp.memLp y).add ((hmem_fn y).const_mul (r : ℂ))
        refine hfn.ae_eq ?_
        filter_upwards [hc, (hmem_fn y).coeFn_toLp] with x hx hcoe
        have hpos : m x - r ≠ 0 := (show 0 < m x - r by linarith).ne'
        change (y : α → ℂ) x + (r : ℂ) * ((((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x) =
          (m x : ℂ) * (((hmem_fn y).toLp _ : Lp ℂ 2 μ) : α → ℂ) x
        rw [hcoe]
        have halg : (1 : ℂ) + (r : ℂ) * (((m x - r)⁻¹ : ℝ) : ℂ) =
            (m x : ℂ) * (((m x - r)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
          congr 1; field_simp [hpos]; ring
        calc (y : α → ℂ) x + (r : ℂ) * ((((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x)
            = ((1 : ℂ) + (r : ℂ) * (((m x - r)⁻¹ : ℝ) : ℂ)) * (y : α → ℂ) x := by ring
          _ = (m x : ℂ) * (((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x := by rw [halg]
          _ = (m x : ℂ) * ((((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x) := by ring
      refine ⟨hdom, ?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((multOpReal μ m hm).toPMap ⟨R y, hdom⟩) ((r : ℂ) • R y),
        multOpRealPMap_coeFn_ae μ m ⟨R y, hdom⟩, Lp.coeFn_smul (r : ℂ) (R y),
        (hmem_fn y).coeFn_toLp, hc] with x h1 h2 h3 h4 hx
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h3
      rw [h1]
      change ((multOpRealPMap μ m ⟨R y, hdom⟩ : Lp ℂ 2 μ) : α → ℂ) x - (((r : ℂ) • R y : Lp ℂ 2 μ) : α → ℂ) x = _
      rw [h2, h3]
      change (m x : ℂ) * (((hmem_fn y).toLp _ : Lp ℂ 2 μ) : α → ℂ) x -
        (r : ℂ) * (((hmem_fn y).toLp _ : Lp ℂ 2 μ) : α → ℂ) x = (y : α → ℂ) x
      rw [h4]
      have hpos : m x - r ≠ 0 := (show 0 < m x - r by linarith).ne'
      have halg : ((m x : ℂ) - (r : ℂ)) * (((m x - r)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one]
      calc (m x : ℂ) * ((((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x) -
            (r : ℂ) * ((((m x - r)⁻¹ : ℝ) : ℂ) * (y : α → ℂ) x)
          = (((m x : ℂ) - (r : ℂ)) * (((m x - r)⁻¹ : ℝ) : ℂ)) * (y : α → ℂ) x := by ring
        _ = (y : α → ℂ) x := by rw [halg, one_mul]
    · apply Lp.ext
      filter_upwards [(hmem_fn ((multOpReal μ m hm).toPMap x - (r : ℂ) • (x : Lp ℂ 2 μ))).coeFn_toLp,
        Lp.coeFn_sub ((multOpReal μ m hm).toPMap x) ((r : ℂ) • (x : Lp ℂ 2 μ)),
        multOpRealPMap_coeFn_ae μ m x, Lp.coeFn_smul (r : ℂ) (x : Lp ℂ 2 μ), hc] with t h1 h2 h3 h4 ht
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h4
      change (((hmem_fn ((multOpReal μ m hm).toPMap x - (r : ℂ) • (x : Lp ℂ 2 μ))).toLp _ : Lp ℂ 2 μ) : α → ℂ) t = _
      rw [h1, h2]
      change (((m t - r)⁻¹ : ℝ) : ℂ) *
        (((multOpRealPMap μ m x : Lp ℂ 2 μ) : α → ℂ) t - (((r : ℂ) • (x : Lp ℂ 2 μ) : Lp ℂ 2 μ) : α → ℂ) t) = _
      rw [h3, h4]
      have hpos : m t - r ≠ 0 := (show 0 < m t - r by linarith).ne'
      have halg : (((m t - r)⁻¹ : ℝ) : ℂ) * ((m t : ℂ) - (r : ℂ)) = 1 := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one]
      calc (((m t - r)⁻¹ : ℝ) : ℂ) * ((m t : ℂ) * (x.1 : α → ℂ) t - (r : ℂ) * (x.1 : α → ℂ) t)
          = ((((m t - r)⁻¹ : ℝ) : ℂ) * ((m t : ℂ) - (r : ℂ))) * (x.1 : α → ℂ) t := by ring
        _ = (x.1 : α → ℂ) t := by rw [halg, one_mul]
  rw [hReq]
  exact (hmem_fn g).coeFn_toLp

end MultOpReal

/-! ### 2. Momentum-Space Multiplier `momSqOp` and Position-Space `negLaplacian` -/

/-- Momentum-space self-adjoint multiplication operator `M_{‖k‖²}` on `L²(ℝ^d; ℂ)`. -/
def momSqOp (d : ℕ) : SelfAdjointOperator (Lp ℂ 2 (volume : Measure (Vec d))) :=
  multOpReal volume (fun k : Vec d => ‖k‖ ^ 2) (continuous_norm.pow 2).aestronglyMeasurable

/-- Momentum-space self-adjoint multiplication operator `M_{‖k‖}` on `L²(ℝ^d; ℂ)`. -/
def momNormOp (d : ℕ) : SelfAdjointOperator (Lp ℂ 2 (volume : Measure (Vec d))) :=
  multOpReal volume (fun k : Vec d => ‖k‖) continuous_norm.aestronglyMeasurable

/-- Full-space self-adjoint negative Laplacian `-Δ` on `L²(ℝ^d; ℂ)`, defined via unitary
Fourier conjugation of multiplication by `‖k‖²`. -/
def negLaplacian (d : ℕ) : SelfAdjointOperator (Lp ℂ 2 (volume : Measure (Vec d))) :=
  (momSqOp d).conjUnitary (physFourierₗᵢ d).symm

/-- Self-adjoint square root `(-Δ)^{1/2}` on `L²(ℝ^d; ℂ)` via unitary Fourier conjugation
of multiplication by `‖k‖`. -/
def negLaplacianSqrt (d : ℕ) : SelfAdjointOperator (Lp ℂ 2 (volume : Measure (Vec d))) :=
  (momNormOp d).conjUnitary (physFourierₗᵢ d).symm

theorem mem_negLaplacian_domain_iff {d : ℕ} (ψ : Lp ℂ 2 (volume : Measure (Vec d))) :
    ψ ∈ (negLaplacian d).toPMap.domain ↔
      MemLp (fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k) 2 volume := by
  change ψ ∈ (momSqOp d).toPMap.domain.map (physFourierₗᵢ d).symm.toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hinv : physFourierₗᵢ d ((physFourierₗᵢ d).symm.toLinearMap φ) = φ :=
      (physFourierₗᵢ d).apply_symm_apply φ
    rw [hinv]
    exact hφ
  · intro h
    exact ⟨physFourierₗᵢ d ψ, h, (physFourierₗᵢ d).symm_apply_apply ψ⟩

theorem physFourierₗᵢ_negLaplacian_ae {d : ℕ} (ψ : (negLaplacian d).toPMap.domain) :
    ((physFourierₗᵢ d ((negLaplacian d).toPMap ψ) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * (physFourierₗᵢ d ψ.1 : Vec d → ℂ) k := by
  have hmem : physFourierₗᵢ d ψ.1 ∈ (momSqOp d).toPMap.domain :=
    (mem_negLaplacian_domain_iff ψ.1).mp ψ.2
  have happ : (negLaplacian d).toPMap ψ =
      (physFourierₗᵢ d).symm ((momSqOp d).toPMap ⟨physFourierₗᵢ d ψ.1, hmem⟩) := rfl
  rw [happ, LinearIsometryEquiv.apply_symm_apply]
  exact multOpRealPMap_coeFn_ae volume (fun k : Vec d => ‖k‖ ^ 2) ⟨physFourierₗᵢ d ψ.1, hmem⟩

theorem momSqOp_isSemiboundedBelow (d : ℕ) : (momSqOp d).toPMap.IsSemiboundedBelow 0 :=
  multOpReal_isSemiboundedBelow volume (continuous_norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)

theorem negLaplacian_isSemiboundedBelow (d : ℕ) : (negLaplacian d).toPMap.IsSemiboundedBelow 0 :=
  conjUnitary_isSemiboundedBelow (physFourierₗᵢ d).symm (momSqOp_isSemiboundedBelow d)

theorem negLaplacian_bddBelow (d : ℕ) : (negLaplacian d).toPMap.BddBelow :=
  ⟨0, negLaplacian_isSemiboundedBelow d⟩

/-- `L²(ℝ^d; ℂ)` is nontrivial for every `d : ℕ` (including `d = 0`). -/
instance nontrivial_Lp_vec (d : ℕ) : Nontrivial (Lp ℂ 2 (volume : Measure (Vec d))) := by
  let s : Set (Vec d) := Metric.ball 0 1
  have hs_meas : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hs_pos : 0 < volume s := Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hs_lt : volume s < ⊤ := measure_ball_lt_top
  have hmem : MemLp (s.indicator fun _ : Vec d => (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet (1 : ℂ) (Or.inr hs_lt.ne)
  refine ⟨⟨hmem.toLp _, 0, fun h0 => ?_⟩⟩
  have hnorm0 : ‖hmem.toLp _‖ = 0 := by rw [h0, norm_zero]
  have hsq : ‖hmem.toLp _‖ ^ 2 = (volume s).toReal := by
    have h1 : ((‖hmem.toLp _‖ ^ 2 : ℝ) : ℂ) = ⟪hmem.toLp _, hmem.toLp _⟫_ℂ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hmem.toLp _)).symm
    have h2 : ⟪hmem.toLp _, hmem.toLp _⟫_ℂ = (((volume s).toReal : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have h3 : ∫ x : Vec d, ⟪(hmem.toLp _ : Vec d → ℂ) x, (hmem.toLp _ : Vec d → ℂ) x⟫_ℂ =
          ∫ x : Vec d, s.indicator (fun _ => (1 : ℂ)) x := by
        refine integral_congr_ae ?_
        filter_upwards [hmem.coeFn_toLp] with x hx
        rw [hx]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [h3, integral_indicator hs_meas, setIntegral_const]
      simp [Measure.real_def, Complex.real_smul]
    exact Complex.ofReal_inj.mp (h1.trans h2)
  rw [hnorm0, zero_pow two_ne_zero] at hsq
  have hpos_real : 0 < (volume s).toReal := ENNReal.toReal_pos hs_pos.ne' hs_lt.ne
  linarith

theorem momSqOp_infSpectrum (d : ℕ) : infSpectrum (momSqOp d).toPMap = 0 := by
  have hge : 0 ≤ infSpectrum (momSqOp d).toPMap :=
    (le_infSpectrum_iff (momSqOp d).isSelfAdjoint ⟨0, momSqOp_isSemiboundedBelow d⟩ 0).mpr
      (momSqOp_isSemiboundedBelow d)
  have hle : infSpectrum (momSqOp d).toPMap ≤ 0 := by
    rw [infSpectrum_eq_rayleighInf (momSqOp d).isSelfAdjoint ⟨0, momSqOp_isSemiboundedBelow d⟩]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let r : ℝ := Real.sqrt ε
    have hr : 0 < r := Real.sqrt_pos.mpr hε
    let s : Set (Vec d) := Metric.ball 0 r
    have hs_meas : MeasurableSet s := Metric.isOpen_ball.measurableSet
    have hs_pos : 0 < volume s := Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩
    have hs_lt : volume s < ⊤ := measure_ball_lt_top
    have hV_pos : 0 < (volume s).toReal := ENNReal.toReal_pos hs_pos.ne' hs_lt.ne
    let c : ℝ := (Real.sqrt (volume s).toReal)⁻¹
    let fFn : Vec d → ℂ := s.indicator fun _ => (c : ℂ)
    have hf_mem : MemLp fFn 2 volume :=
      memLp_indicator_const 2 hs_meas.nullMeasurableSet (c : ℂ) (Or.inr hs_lt.ne)
    let f : Lp ℂ 2 (volume : Measure (Vec d)) := hf_mem.toLp fFn
    have hf_norm : ‖f‖ = 1 := by
      have hsq : ‖f‖ ^ 2 = 1 := by
        have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
          rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
        have h2 : ⟪f, f⟫_ℂ = 1 := by
          rw [L2.inner_def]
          have h3 : ∫ x : Vec d, ⟪(f : Vec d → ℂ) x, (f : Vec d → ℂ) x⟫_ℂ =
              ∫ x : Vec d, s.indicator (fun _ => ((c ^ 2 : ℝ) : ℂ)) x := by
            refine integral_congr_ae ?_
            filter_upwards [hf_mem.coeFn_toLp] with x hx
            change ⟪(hf_mem.toLp fFn : Vec d → ℂ) x, (hf_mem.toLp fFn : Vec d → ℂ) x⟫_ℂ = _
            rw [hx]
            by_cases hxs : x ∈ s
            · dsimp only [fFn]
              rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, RCLike.inner_apply,
                Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
            · simp [fFn, hxs]
          rw [h3, integral_indicator hs_meas, setIntegral_const, Measure.real_def]
          simp only [Complex.real_smul, ← Complex.ofReal_mul]
          norm_cast
          dsimp only [c]
          rw [inv_pow, Real.sq_sqrt hV_pos.le, mul_inv_cancel₀ hV_pos.ne']
        exact Complex.ofReal_inj.mp (h1.trans h2)
      nlinarith [norm_nonneg f]
    have hf_dom : f ∈ (momSqOp d).toPMap.domain := by
      change MemLp (fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * (f : Vec d → ℂ) k) 2 volume
      have hfn : MemLp (fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * fFn k) 2 volume := by
        refine (hf_mem.norm.const_mul ε).mono'
          ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
            hf_mem.aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hks : k ∈ s
        · have hkr : ‖k‖ < r := by simpa [s, Metric.mem_ball, dist_zero_right] using hks
          have hkr2 : ‖k‖ ^ 2 ≤ ε := by
            have := pow_le_pow_left₀ (norm_nonneg k) hkr.le 2
            rwa [Real.sq_sqrt hε.le] at this
          exact mul_le_mul_of_nonneg_right hkr2 (norm_nonneg _)
        · simp [fFn, hks]
      refine hfn.ae_eq ?_
      filter_upwards [hf_mem.coeFn_toLp] with k hk
      rw [hk]
    have hray : (⟪f, (momSqOp d).toPMap ⟨f, hf_dom⟩⟫_ℂ).re ≤ ε := by
      rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      have hL : ∫ k : Vec d, Complex.reCLM (⟪(f : Vec d → ℂ) k, ((momSqOp d).toPMap ⟨f, hf_dom⟩ : Vec d → ℂ) k⟫_ℂ) =
          ∫ k : Vec d, ‖k‖ ^ 2 * ‖fFn k‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hf_mem.coeFn_toLp, multOpRealPMap_coeFn_ae volume (fun k : Vec d => ‖k‖ ^ 2) ⟨f, hf_dom⟩]
          with k hk1 hk2
        simp only [Complex.reCLM_apply, RCLike.inner_apply]
        change (((multOpRealPMap volume (fun k : Vec d => ‖k‖ ^ 2) ⟨f, hf_dom⟩ : Lp ℂ 2 volume) : Vec d → ℂ) k *
          (starRingEnd ℂ) ((hf_mem.toLp fFn : Vec d → ℂ) k)).re = _
        rw [hk2]
        change ((((‖k‖ ^ 2 : ℝ) : ℂ) * (hf_mem.toLp fFn : Vec d → ℂ) k) *
          (starRingEnd ℂ) ((hf_mem.toLp fFn : Vec d → ℂ) k)).re = _
        rw [hk1]
        have hrew : ((‖k‖ ^ 2 : ℝ) : ℂ) * fFn k * (starRingEnd ℂ) (fFn k) =
            (((‖k‖ ^ 2 * ‖fFn k‖ ^ 2 : ℝ)) : ℂ) := by
          rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        rw [hrew, Complex.ofReal_re]
      rw [hL]
      have hbound : ∫ k : Vec d, ‖k‖ ^ 2 * ‖fFn k‖ ^ 2 ≤ ∫ k : Vec d, ε * ‖fFn k‖ ^ 2 := by
        have hintL : Integrable (fun k : Vec d => ‖k‖ ^ 2 * ‖fFn k‖ ^ 2) volume := by
          refine (hf_mem.norm.integrable_sq.const_mul ε).mono'
            (((continuous_norm.pow 2).aestronglyMeasurable).mul (hf_mem.norm.aestronglyMeasurable.pow 2))
            (Eventually.of_forall fun k => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          by_cases hks : k ∈ s
          · have hkr : ‖k‖ < r := by simpa [s, Metric.mem_ball, dist_zero_right] using hks
            have hkr2 : ‖k‖ ^ 2 ≤ ε := by
              have := pow_le_pow_left₀ (norm_nonneg k) hkr.le 2
              rwa [Real.sq_sqrt hε.le] at this
            exact mul_le_mul_of_nonneg_right hkr2 (sq_nonneg _)
          · simp [fFn, hks]
        refine integral_mono hintL (hf_mem.norm.integrable_sq.const_mul ε) fun k => ?_
        by_cases hks : k ∈ s
        · have hkr : ‖k‖ < r := by simpa [s, Metric.mem_ball, dist_zero_right] using hks
          have hkr2 : ‖k‖ ^ 2 ≤ ε := by
            have := pow_le_pow_left₀ (norm_nonneg k) hkr.le 2
            rwa [Real.sq_sqrt hε.le] at this
          exact mul_le_mul_of_nonneg_right hkr2 (sq_nonneg _)
        · simp [fFn, hks]
      refine hbound.trans_eq ?_
      rw [integral_const_mul]
      have hint_eq : ∫ k : Vec d, ‖fFn k‖ ^ 2 = 1 := by
        have hpt : (fun k : Vec d => ‖fFn k‖ ^ 2) = s.indicator (fun _ => c ^ 2) := by
          ext k
          by_cases hks : k ∈ s
          · simp [fFn, hks, Complex.norm_real]
          · simp [fFn, hks]
        rw [hpt, integral_indicator hs_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt hV_pos.le, mul_inv_cancel₀ hV_pos.ne']
      rw [hint_eq, mul_one]
    have hbdd : BddBelow {t : ℝ | ∃ x : (momSqOp d).toPMap.domain,
        ‖(x : Lp ℂ 2 (volume : Measure (Vec d)))‖ = 1 ∧
          t = (⟪(x : Lp ℂ 2 (volume : Measure (Vec d))), (momSqOp d).toPMap x⟫_ℂ).re} := by
      refine ⟨0, ?_⟩
      rintro t ⟨x, hx1, rfl⟩
      simpa [hx1] using (momSqOp_isSemiboundedBelow d).2 x
    exact (csInf_le hbdd ⟨⟨f, hf_dom⟩, hf_norm, rfl⟩).trans hray
  exact le_antisymm hle hge

theorem negLaplacian_infSpectrum (d : ℕ) : infSpectrum (negLaplacian d).toPMap = 0 := by
  change infSpectrum ((momSqOp d).toPMap.conjUnitary (physFourierₗᵢ d).symm) = 0
  rw [infSpectrum_conjUnitary, momSqOp_infSpectrum]

/-! ### 3. Fourier Derivative Identities and `H¹(ℝ^d)` Plancherel Identity -/

/-- For `u ∈ C¹_c(ℝ^d; ℂ)`, the physics Fourier integral converts `∂_i u` to `i k_i û(k)`. -/
theorem physFourierInt_partial_contDiff {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (i : Fin d) (k : Vec d) :
    physFourierInt (fun x => fderiv ℝ u x (stdBasis i)) k =
      (Complex.I * (k i : ℂ)) * physFourierInt u k := by
  unfold physFourierInt
  let e : Vec d → ℂ := fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))
  have he_diff : ∀ x : Vec d, HasFDerivAt e
      (((-Complex.I * (e x)) • (Complex.ofRealCLM.comp (innerSL ℝ k)))) x := fun x => by
    have h1 : HasFDerivAt (fun y : Vec d => (⟪k, y⟫_ℝ : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ k)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Vec d => -Complex.I * (⟪k, y⟫_ℝ : ℂ))
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k))) x :=
      h1.const_mul (-Complex.I)
    have h3 := h2.cexp
    convert h3 using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, e]
    ring
  have he_fd : ∀ x : Vec d, fderiv ℝ e x (stdBasis i) = (-Complex.I * (k i : ℂ)) * e x := fun x => by
    rw [(he_diff x).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    have hki : ⟪k, stdBasis i⟫_ℝ = k i := by
      simp [stdBasis, EuclideanSpace.inner_single_right]
    rw [hki]
    ring
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hde_cont : Continuous (fun x => fderiv ℝ e x (stdBasis i)) := by
    have : (fun x => fderiv ℝ e x (stdBasis i)) = fun x => (-Complex.I * (k i : ℂ)) * e x :=
      funext he_fd
    rw [this]; exact continuous_const.mul he_cont
  have hdu_cont : Continuous (fun x => fderiv ℝ u x (stdBasis i)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdu_cs : HasCompactSupport (fun x => fderiv ℝ u x (stdBasis i)) :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := e) (g := u) (v := stdBasis i)
    ((hde_cont.mul hu.continuous).integrable_of_hasCompactSupport hcs.mul_left)
    ((he_cont.mul hdu_cont).integrable_of_hasCompactSupport hdu_cs.mul_left)
    ((he_cont.mul hu.continuous).integrable_of_hasCompactSupport hcs.mul_left)
    (fun x _ => (he_diff x).differentiableAt)
    (fun x _ => hu.differentiable (by simp) x)
  change ∫ x : Vec d, e x * fderiv ℝ u x (stdBasis i) = (Complex.I * (k i : ℂ)) * ∫ x : Vec d, e x * u x
  rw [hibp, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [he_fd x]
  ring

/-- For `u ∈ C²_c(ℝ^d; ℂ)`, `physFourierInt (laplacianC u) k = -‖k‖² physFourierInt u k`. -/
theorem physFourierInt_laplacianC_contDiff {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) (k : Vec d) :
    physFourierInt (laplacianC u) k = -((‖k‖ ^ 2 : ℝ) : ℂ) * physFourierInt u k := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
  have hdu_cs : ∀ i : Fin d, HasCompactSupport (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  have hd2u_int : ∀ i : Fin d, Integrable (fun x : Vec d =>
      Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) volume := fun i => by
    have he_cont : Continuous (fun x : Vec d => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hd2_cont : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) :=
      ((hdu_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hd2_cs : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) :=
      ((hdu_cs i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
    exact (he_cont.mul hd2_cont).integrable_of_hasCompactSupport hd2_cs.mul_left
  unfold physFourierInt laplacianC
  have hdist : (fun x : Vec d => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) =
      fun x => ∑ i : Fin d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
        fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i) := by
    ext x; rw [Finset.mul_sum]
  rw [hdist, integral_finsetSum Finset.univ fun i _ => hd2u_int i]
  have hterm : ∀ i : Fin d,
      ∫ x : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
          fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i) =
        -((k i : ℂ) ^ 2) * physFourierInt u k := fun i => by
    change physFourierInt (fun x => fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)) x (stdBasis i)) k = _
    rw [physFourierInt_partial_contDiff (hdu_cd i) (hdu_cs i) i k,
      physFourierInt_partial_contDiff hu1 hcs i k]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (Complex.I * (k i : ℂ)) * ((Complex.I * (k i : ℂ)) * physFourierInt u k)
        = (Complex.I * Complex.I) * (k i : ℂ) ^ 2 * physFourierInt u k := by ring
      _ = -((k i : ℂ) ^ 2) * physFourierInt u k := by rw [hI2]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have hnorm_k : ∑ i : Fin d, (k i : ℂ) ^ 2 = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  rw [hnorm_k]
  rfl

/-- Every `u ∈ C²_c(ℝ^d; ℂ)` lies in `D(negLaplacian d)` and satisfies
`negLaplacian d u = -laplacianC u`. -/
theorem negLaplacian_apply_contDiff {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u) :
    let hu2 : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hcs
    let hlap2 : MemLp (fun x => -laplacianC u x) 2 volume := by
      have hdu_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
        (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
      have hcont : Continuous (fun x => -laplacianC u x) :=
        (continuous_finsetSum Finset.univ fun i _ =>
          ((hdu_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).neg
      have hcsL : HasCompactSupport (fun x => -laplacianC u x) := by
        refine (HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_).neg
        rw [Function.mem_support] at hx
        by_contra hnot
        apply hx
        unfold laplacianC
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : x ∉ tsupport (fun y => fderiv ℝ u y (stdBasis i)) := fun hm =>
          hnot ((tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp) (fderiv ℝ u)) hm)
        have h := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)))
          (fun hm => hi (tsupport_fderiv_subset ℝ hm))
        simp [h]
      exact hcont.memLp_of_hasCompactSupport hcsL
    ∃ hdom : hu2.toLp u ∈ (negLaplacian d).toPMap.domain,
      (negLaplacian d).toPMap ⟨hu2.toLp u, hdom⟩ = hlap2.toLp (fun x => -laplacianC u x) := by
  intro hu2 hlap2
  have hu1_int : Integrable u volume := hu.continuous.integrable_of_hasCompactSupport hcs
  have hlap1_int : Integrable (fun x => -laplacianC u x) volume := by
    have hdu_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun x => fderiv ℝ u x (stdBasis i)) := fun i =>
      (ContinuousLinearMap.apply ℝ ℂ (stdBasis i)).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
    have hcont : Continuous (fun x => -laplacianC u x) :=
      (continuous_finsetSum Finset.univ fun i _ =>
        ((hdu_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).neg
    have hcsL : HasCompactSupport (fun x => -laplacianC u x) := by
      refine (HasCompactSupport.of_support_subset_isCompact (hcs.fderiv (𝕜 := ℝ)) fun x hx => ?_).neg
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      unfold laplacianC
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : x ∉ tsupport (fun y => fderiv ℝ u y (stdBasis i)) := fun hm =>
        hnot ((tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp) (fderiv ℝ u)) hm)
      have h := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fun y => fderiv ℝ u y (stdBasis i)))
        (fun hm => hi (tsupport_fderiv_subset ℝ hm))
      simp [h]
    exact hcont.integrable_of_hasCompactSupport hcsL
  have hFu := physFourierₗᵢ_eq_physFourierInt_ae hu1_int hu2
  have hFlap := physFourierₗᵢ_eq_physFourierInt_ae hlap1_int hlap2
  have hF_eq : ((physFourierₗᵢ d (hlap2.toLp (fun x => -laplacianC u x)) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k := by
    filter_upwards [hFlap, hFu] with k hkL hkU
    rw [hkL, hkU]
    have hneg : physFourierInt (fun x => -laplacianC u x) k = -physFourierInt (laplacianC u) k := by
      unfold physFourierInt
      simp_rw [mul_neg, integral_neg]
    rw [hneg, physFourierInt_laplacianC_contDiff hu hcs k]
    ring
  have hdom : hu2.toLp u ∈ (negLaplacian d).toPMap.domain := by
    rw [mem_negLaplacian_domain_iff]
    exact (Lp.memLp (physFourierₗᵢ d (hlap2.toLp _))).ae_eq hF_eq
  refine ⟨hdom, ?_⟩
  apply (physFourierₗᵢ d).injective
  apply Lp.ext
  filter_upwards [physFourierₗᵢ_negLaplacian_ae ⟨hu2.toLp u, hdom⟩, hF_eq] with k hk1 hk2
  rw [hk1, hk2]

/-- Fourier partial-derivative identity for `C¹_c(ℝ^d; ℂ)` in unitary `physFourierₗᵢ`. -/
lemma physFourierₗᵢ_partial_contDiff_ae {d : ℕ} {u : Vec d → ℂ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (i : Fin d)
    (hu2 : MemLp u 2 volume) (hdu2 : MemLp (fun x => fderiv ℝ u x (stdBasis i)) 2 volume) :
    ((physFourierₗᵢ d (hdu2.toLp (fun x => fderiv ℝ u x (stdBasis i))) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun k : Vec d => (Complex.I * (k i : ℂ)) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k := by
  have hu1 : Integrable u volume := hu.continuous.integrable_of_hasCompactSupport hcs
  have hdu_cont : Continuous (fun x => fderiv ℝ u x (stdBasis i)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdu_cs : HasCompactSupport (fun x => fderiv ℝ u x (stdBasis i)) :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
  have hdu1 : Integrable (fun x => fderiv ℝ u x (stdBasis i)) volume :=
    hdu_cont.integrable_of_hasCompactSupport hdu_cs
  filter_upwards [physFourierₗᵢ_eq_physFourierInt_ae hdu1 hdu2,
    physFourierₗᵢ_eq_physFourierInt_ae hu1 hu2] with k hk1 hk2
  rw [hk1, hk2, physFourierInt_partial_contDiff hu hcs i k]
  ring

/-- **Fourier Weak-Gradient Identity** on `H¹(ℝ^d)`: for any `HasWeakGradOn Set.univ u g` and
coordinate `i : Fin d`, `(physFourierₗᵢ d g_i)(k) = i k_i (physFourierₗᵢ d u)(k)` a.e. -/
theorem physFourierₗᵢ_weakGrad_ae {d : ℕ} {u : Vec d → ℂ} {g : Vec d → VecC d}
    (hu : HasWeakGradOn Set.univ u g) (i : Fin d)
    (hu2 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1)
    (hgi2 : MemLp (fun x => g x i) 2 volume := by
      simpa [Measure.restrict_univ] using hasWeakGradOn_coord_memLp hu.2.1 i) :
    ((physFourierₗᵢ d (hgi2.toLp (fun x => g x i)) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun k : Vec d => (Complex.I * (k i : ℂ)) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k := by
  -- Prove a.e. equality on every ball `closedBall 0 R` (`R : ℕ`), then take countable union!
  have hball : ∀ R : ℕ,
      ∀ᵐ k : Vec d ∂volume, k ∈ Metric.closedBall (0 : Vec d) (R : ℝ) →
        ((physFourierₗᵢ d (hgi2.toLp (fun x => g x i)) : Lp ℂ 2 volume) : Vec d → ℂ) k =
          (Complex.I * (k i : ℂ)) * (physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k := fun R => by
    let B : Set (Vec d) := Metric.closedBall 0 (R : ℝ)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    -- Bounded multiplication operators on `L²`: `M_1B` and `M_{i k_i 1_B}`
    have hmul_mem : ∀ (w : Vec d → ℂ) (C : ℝ), AEStronglyMeasurable w volume →
        (∀ k, ‖w k‖ ≤ C) → ∀ f : Lp ℂ 2 volume, MemLp (fun k => w k * (f : Vec d → ℂ) k) 2 volume :=
      fun w C hw hC f =>
        ((Lp.memLp f).norm.const_mul C).mono' (hw.mul (Lp.aestronglyMeasurable f))
          (Eventually.of_forall fun k => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
    let w1 : Vec d → ℂ := B.indicator (fun _ => 1)
    let w2 : Vec d → ℂ := B.indicator (fun k => Complex.I * (k i : ℂ))
    have hw1_m : AEStronglyMeasurable w1 volume := aestronglyMeasurable_const.indicator hB_meas
    have hw2_m : AEStronglyMeasurable w2 volume :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).aestronglyMeasurable.indicator hB_meas
    have hw1_bd : ∀ k, ‖w1 k‖ ≤ 1 := fun k => by by_cases h : k ∈ B <;> simp [w1, h]
    have hw2_bd : ∀ k, ‖w2 k‖ ≤ (R : ℝ) := fun k => by
      by_cases h : k ∈ B
      · simp only [w2, Set.indicator_of_mem h, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        have hkR : ‖k‖ ≤ (R : ℝ) := by simpa [B, Metric.mem_closedBall, dist_zero_right] using h
        exact (PiLp.norm_apply_le k i).trans hkR
      · simp [w2, h, Nat.cast_nonneg]
    -- Approximate `(u, g)` by `φ_n ∈ C_c^∞(ℝ^d)` in `H¹(ℝ^d)`
    have happrox : ∀ n : ℕ, ∃ φ : Vec d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        ∫ x : Vec d, ‖φ x - u x‖ ^ 2 < 1 / ((n : ℝ) + 1) ∧
        ∫ x : Vec d, ‖gradCComplex φ x - g x‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n =>
      exists_contDiff_hasCompactSupport_approx_H1 hu (by positivity)
    choose φn hφ_cd hφ_cs hφ_L2 hφ_G2 using happrox
    have hnorm_sq : ∀ {f : Vec d → ℂ} (hf : MemLp f 2 volume),
        ‖hf.toLp f‖ ^ 2 = ∫ x : Vec d, ‖f x‖ ^ 2 := fun {f} hf => by
      have h1 : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ⟪hf.toLp f, hf.toLp f⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
      have h2 : ⟪hf.toLp f, hf.toLp f⟫_ℂ = ((∫ x : Vec d, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have h3 : ∫ x : Vec d, ⟪(hf.toLp f : Vec d → ℂ) x, (hf.toLp f : Vec d → ℂ) x⟫_ℂ =
            ∫ x : Vec d, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [hf.coeFn_toLp] with x hx
          rw [hx, Complex.ofReal_pow]
          exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)
        rw [h3]
        exact Complex.ofRealCLM.integral_comp_comm hf.norm.integrable_sq
      exact Complex.ofReal_inj.mp (h1.trans h2)
    -- Show `L²` distance between `w1 * F(g_i)` and `w2 * F(u)` is `0`!
    let A : Lp ℂ 2 (volume : Measure (Vec d)) :=
      (hmul_mem w1 1 hw1_m hw1_bd (physFourierₗᵢ d (hgi2.toLp _))).toLp _
    let C : Lp ℂ 2 (volume : Measure (Vec d)) :=
      (hmul_mem w2 (R : ℝ) hw2_m hw2_bd (physFourierₗᵢ d (hu2.toLp _))).toLp _
    have hAC : A = C := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rw [zero_add]
      -- Pick `n` so `(1 + R) * √(1 / (n + 1)) ≤ ε`
      obtain ⟨n, hn⟩ := exists_nat_gt (((1 + (R : ℝ)) / ε) ^ 2)
      have hφ2 : MemLp (φn n) 2 volume := (hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)
      have hdφ_cont : Continuous (fun x => fderiv ℝ (φn n) x (stdBasis i)) :=
        ((hφ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const
      have hdφ_cs : HasCompactSupport (fun x => fderiv ℝ (φn n) x (stdBasis i)) :=
        ((hφ_cs n).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
      have hdφ2 : MemLp (fun x => fderiv ℝ (φn n) x (stdBasis i)) 2 volume :=
        hdφ_cont.memLp_of_hasCompactSupport hdφ_cs
      let An : Lp ℂ 2 (volume : Measure (Vec d)) :=
        (hmul_mem w1 1 hw1_m hw1_bd (physFourierₗᵢ d (hdφ2.toLp _))).toLp _
      let Cn : Lp ℂ 2 (volume : Measure (Vec d)) :=
        (hmul_mem w2 (R : ℝ) hw2_m hw2_bd (physFourierₗᵢ d (hφ2.toLp _))).toLp _
      have hAnCn : An = Cn := by
        apply Lp.ext
        filter_upwards [(hmul_mem w1 1 hw1_m hw1_bd _).coeFn_toLp,
          (hmul_mem w2 (R : ℝ) hw2_m hw2_bd _).coeFn_toLp,
          physFourierₗᵢ_partial_contDiff_ae ((hφ_cd n).of_le (by simp)) (hφ_cs n) i hφ2 hdφ2] with k hk1 hk2 hk3
        rw [hk1, hk2, hk3]
        by_cases hkB : k ∈ B <;> simp [w1, w2, hkB]
      have hnorm_mul_le : ∀ (w : Vec d → ℂ) (M : ℝ) (hM : 0 ≤ M) (hw : AEStronglyMeasurable w volume)
          (hbd : ∀ k, ‖w k‖ ≤ M) (f₁ f₂ : Lp ℂ 2 volume),
          ‖(hmul_mem w M hw hbd f₁).toLp _ - (hmul_mem w M hw hbd f₂).toLp _‖ ≤ M * ‖f₁ - f₂‖ :=
        fun w M hM hw hbd f₁ f₂ => by
          have hsq : ‖(hmul_mem w M hw hbd f₁).toLp _ - (hmul_mem w M hw hbd f₂).toLp _‖ ^ 2 ≤
              (M * ‖f₁ - f₂‖) ^ 2 := by
            have hdiff : (hmul_mem w M hw hbd f₁).toLp _ - (hmul_mem w M hw hbd f₂).toLp _ =
                (hmul_mem w M hw hbd (f₁ - f₂)).toLp _ := by
              apply Lp.ext
              filter_upwards [Lp.coeFn_sub ((hmul_mem w M hw hbd f₁).toLp _) ((hmul_mem w M hw hbd f₂).toLp _),
                (hmul_mem w M hw hbd f₁).coeFn_toLp, (hmul_mem w M hw hbd f₂).coeFn_toLp,
                (hmul_mem w M hw hbd (f₁ - f₂)).coeFn_toLp, Lp.coeFn_sub f₁ f₂] with k h1 h2 h3 h4 h5
              simp only [Pi.sub_apply] at h1 h5
              rw [h1, h2, h3, h4, h5, mul_sub]
            rw [hdiff, hnorm_sq (hmul_mem w M hw hbd (f₁ - f₂)), mul_pow]
            have h2 : ‖f₁ - f₂‖ ^ 2 = ∫ k : Vec d, ‖((f₁ - f₂ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2 := by
              have h := hnorm_sq (Lp.memLp (f₁ - f₂))
              rwa [Lp.toLp_coeFn (f₁ - f₂) (Lp.memLp (f₁ - f₂))] at h
            rw [h2, ← integral_const_mul]
            refine integral_mono (hmul_mem w M hw hbd (f₁ - f₂)).norm.integrable_sq
              ((Lp.memLp (f₁ - f₂)).norm.integrable_sq.const_mul (M ^ 2)) fun k => ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd k) 2) (sq_nonneg _)
          nlinarith [norm_nonneg ((hmul_mem w M hw hbd f₁).toLp _ - (hmul_mem w M hw hbd f₂).toLp _),
            mul_nonneg hM (norm_nonneg (f₁ - f₂))]
      have h1 : ‖A - An‖ ≤ Real.sqrt (1 / ((n : ℝ) + 1)) := by
        have hle := hnorm_mul_le w1 1 zero_le_one hw1_m hw1_bd
          (physFourierₗᵢ d (hgi2.toLp _)) (physFourierₗᵢ d (hdφ2.toLp _))
        rw [one_mul, ← map_sub, norm_physFourierₗᵢ] at hle
        have hsub_eq : hgi2.toLp _ - hdφ2.toLp _ = (hgi2.sub hdφ2).toLp _ := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (hgi2.toLp _) (hdφ2.toLp _), hgi2.coeFn_toLp,
            hdφ2.coeFn_toLp, (hgi2.sub hdφ2).coeFn_toLp] with x a1 a2 a3 a4
          simp only [Pi.sub_apply] at a1 a4 ⊢; rw [a1, a2, a3, a4]
        have hsq_le : ‖hgi2.toLp _ - hdφ2.toLp _‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
          rw [hsub_eq, hnorm_sq (hgi2.sub hdφ2)]
          have hgi_mono : ∫ x : Vec d, ‖((fun x => g x i) - fun x => fderiv ℝ (φn n) x (stdBasis i)) x‖ ^ 2 ≤
              ∫ x : Vec d, ‖gradCComplex (φn n) x - g x‖ ^ 2 := by
            have hgrad_cont : Continuous (gradCComplex (φn n)) :=
              (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
                (continuous_pi fun j => ((hφ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const)
            have hgrad_cs : HasCompactSupport (gradCComplex (φn n)) := by
              refine HasCompactSupport.of_support_subset_isCompact ((hφ_cs n).fderiv (𝕜 := ℝ)) fun x hx => ?_
              rw [Function.mem_support] at hx
              refine subset_tsupport (fderiv ℝ (φn n)) fun h0 => hx ?_
              ext j; simp [gradCComplex_apply, h0]
            have hgrad2 : MemLp (gradCComplex (φn n)) 2 volume :=
              hgrad_cont.memLp_of_hasCompactSupport hgrad_cs
            have hg2 : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hu.2.1
            refine integral_mono (hgi2.sub hdφ2).norm.integrable_sq (hgrad2.sub hg2).norm.integrable_sq fun x => ?_
            have hcoord : ‖g x i - fderiv ℝ (φn n) x (stdBasis i)‖ ≤ ‖gradCComplex (φn n) x - g x‖ := by
              rw [norm_sub_rev]
              have := PiLp.norm_apply_le (gradCComplex (φn n) x - g x) i
              simpa [PiLp.sub_apply, gradCComplex_apply] using this
            exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
          exact hgi_mono.trans (hφ_G2 n).le
        exact hle.trans (by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt hsq_le)
      have h2 : ‖Cn - C‖ ≤ (R : ℝ) * Real.sqrt (1 / ((n : ℝ) + 1)) := by
        have hle := hnorm_mul_le w2 (R : ℝ) (Nat.cast_nonneg R) hw2_m hw2_bd
          (physFourierₗᵢ d (hφ2.toLp _)) (physFourierₗᵢ d (hu2.toLp _))
        rw [← map_sub, norm_physFourierₗᵢ] at hle
        have hsub_eq : hφ2.toLp _ - hu2.toLp _ = (hφ2.sub hu2).toLp _ := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (hφ2.toLp _) (hu2.toLp _), hφ2.coeFn_toLp,
            hu2.coeFn_toLp, (hφ2.sub hu2).coeFn_toLp] with x a1 a2 a3 a4
          simp only [Pi.sub_apply] at a1 a4 ⊢; rw [a1, a2, a3, a4]
        have hsq_le : ‖hφ2.toLp _ - hu2.toLp _‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
          rw [hsub_eq, hnorm_sq (hφ2.sub hu2)]
          exact (hφ_L2 n).le
        refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R))
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq_le
      have htri : ‖A - C‖ ≤ ‖A - An‖ + ‖Cn - C‖ := by
        rw [← hAnCn]
        calc ‖A - C‖ = ‖(A - An) + (An - C)‖ := by congr 1; abel
          _ ≤ ‖A - An‖ + ‖An - C‖ := norm_add_le _ _
      have hsmall : (1 + (R : ℝ)) * Real.sqrt (1 / ((n : ℝ) + 1)) ≤ ε := by
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1R : 0 < 1 + (R : ℝ) := by positivity
        have hsq : ((1 + (R : ℝ)) * Real.sqrt (1 / ((n : ℝ) + 1))) ^ 2 ≤ ε ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_one_div, div_le_iff₀ hpos1]
          have hn' : ((1 + (R : ℝ)) / ε) ^ 2 < (n : ℝ) + 1 := by linarith
          rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hε)] at hn'
          linarith
        nlinarith [mul_nonneg h1R.le (Real.sqrt_nonneg (1 / ((n : ℝ) + 1)))]
      linarith
    have hae := Lp.ext_iff.mp hAC
    filter_upwards [hae, (hmul_mem w1 1 hw1_m hw1_bd _).coeFn_toLp,
      (hmul_mem w2 (R : ℝ) hw2_m hw2_bd _).coeFn_toLp] with k hk h1 h2 hkB
    rw [h1, h2] at hk
    simp only [w1, w2] at hk
    rw [Set.indicator_of_mem hkB, Set.indicator_of_mem hkB, one_mul] at hk
    exact hk
  filter_upwards [ae_all_iff.mpr hball] with k hk
  obtain ⟨R, hR⟩ := exists_nat_ge ‖k‖
  exact hk R (by simpa [Metric.mem_closedBall, dist_zero_right] using hR)

/-- **Plancherel Identity for Weak Gradients** on `H¹(ℝ^d)`:
`∫ ‖g x‖² dx = ∫ ‖k‖² ‖(physFourierₗᵢ d u) k‖² dk`. -/
theorem plancherel_weakGrad_norm_sq {d : ℕ} {u : Vec d → ℂ} {g : Vec d → VecC d}
    (hu : HasWeakGradOn Set.univ u g)
    (hu2 : MemLp u 2 volume := by simpa [Measure.restrict_univ] using hu.1) :
    ∫ x : Vec d, ‖g x‖ ^ 2 =
      ∫ k : Vec d, ‖k‖ ^ 2 * ‖(physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k‖ ^ 2 := by
  have hgi2 : ∀ i : Fin d, MemLp (fun x => g x i) 2 volume := fun i => by
    simpa [Measure.restrict_univ] using hasWeakGradOn_coord_memLp hu.2.1 i
  have hL : ∫ x : Vec d, ‖g x‖ ^ 2 = ∑ i : Fin d, ∫ x : Vec d, ‖g x i‖ ^ 2 := by
    have hpt : (fun x : Vec d => ‖g x‖ ^ 2) = fun x => ∑ i : Fin d, ‖g x i‖ ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]
    rw [hpt, integral_finsetSum Finset.univ fun i _ => (hgi2 i).norm.integrable_sq]
  have hcoord : ∀ i : Fin d, ∫ x : Vec d, ‖g x i‖ ^ 2 =
      ∫ k : Vec d, (k i) ^ 2 * ‖(physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k‖ ^ 2 := fun i => by
    have hnorm_sq : ∀ (f : Lp ℂ 2 (volume : Measure (Vec d))),
        ‖f‖ ^ 2 = ∫ x : Vec d, ‖(f : Vec d → ℂ) x‖ ^ 2 := fun f => by
      have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
      have h2 : ⟪f, f⟫_ℂ = ((∫ x : Vec d, ‖(f : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hpt : (fun x : Vec d => ⟪(f : Vec d → ℂ) x, (f : Vec d → ℂ) x⟫_ℂ) =
            fun x => ((‖(f : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
        rw [hpt]
        exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).norm.integrable_sq)
      exact Complex.ofReal_inj.mp (h1.trans h2)
    have h1 : ∫ x : Vec d, ‖g x i‖ ^ 2 = ‖(hgi2 i).toLp (fun x => g x i)‖ ^ 2 := by
      rw [hnorm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(hgi2 i).coeFn_toLp] with x hx
      rw [hx]
    rw [h1, ← norm_physFourierₗᵢ, hnorm_sq]
    refine integral_congr_ae ?_
    filter_upwards [physFourierₗᵢ_weakGrad_ae hu i hu2 (hgi2 i)] with k hk
    rw [hk, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hint_k : ∀ i : Fin d,
      Integrable (fun k : Vec d => (k i) ^ 2 * ‖(physFourierₗᵢ d (hu2.toLp u) : Vec d → ℂ) k‖ ^ 2) volume :=
    fun i => by
      have h1 := (Lp.memLp (physFourierₗᵢ d ((hgi2 i).toLp _))).norm.integrable_sq
      refine h1.congr ?_
      filter_upwards [physFourierₗᵢ_weakGrad_ae hu i hu2 (hgi2 i)] with k hk
      rw [hk, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow,
        Real.norm_eq_abs, sq_abs]
  rw [hL]
  simp_rw [hcoord]
  rw [← integral_finsetSum Finset.univ fun i _ => hint_k i]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]

/-- **Fourier Characterization of `H¹(ℝ^d)`**: an `L²` function `ψ` belongs to `H¹(ℝ^d)` if and
only if `k ↦ ‖k‖ · (physFourierₗᵢ d ψ)(k)` belongs to `L²(ℝ^d)`. -/
theorem inH1D_iff_memLp_norm_mul_physFourierₗᵢ {d : ℕ} (ψ : Lp ℂ 2 (volume : Measure (Vec d))) :
    InH1D d (ψ : Vec d → ℂ) ↔
      MemLp (fun k : Vec d => (‖k‖ : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k) 2 volume := by
  constructor
  · rintro ⟨g, hg⟩
    have hto : (Lp.memLp ψ).toLp (ψ : Vec d → ℂ) = ψ := Lp.toLp_coeFn ψ (Lp.memLp ψ)
    have hgi2 : ∀ i : Fin d, MemLp (fun x => g x i) 2 volume := fun i => by
      simpa [Measure.restrict_univ] using hasWeakGradOn_coord_memLp hg.2.1 i
    have hki_mem : ∀ i : Fin d,
        MemLp (fun k : Vec d => ((k i : ℝ) : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k) 2 volume := fun i => by
      have hae := physFourierₗᵢ_weakGrad_ae hg i (Lp.memLp ψ) (hgi2 i)
      rw [hto] at hae
      have h1 := ((Lp.memLp (physFourierₗᵢ d ((hgi2 i).toLp _))).ae_eq hae).const_mul (-Complex.I)
      refine h1.ae_eq (Eventually.of_forall fun k => ?_)
      have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      calc -Complex.I * (Complex.I * (k i : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k)
          = ((-Complex.I) * Complex.I) * ((k i : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k) := by ring
        _ = (k i : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k := by rw [hI2, one_mul]
    have hmeas : AEStronglyMeasurable (fun k : Vec d => (‖k‖ : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k) volume :=
      (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (physFourierₗᵢ d ψ))
    have hsum_mem : MemLp (fun k : Vec d => ∑ i : Fin d, ‖((k i : ℝ) : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k‖) 2 volume :=
      memLp_finsetSum Finset.univ fun i _ => (hki_mem i).norm
    refine hsum_mem.mono' hmeas (Eventually.of_forall fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
    have hle : ‖k‖ ≤ ∑ i : Fin d, |k i| := by
      have hsq : ‖k‖ ^ 2 ≤ (∑ i : Fin d, |k i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∑ i : Fin d, ‖k i‖ ^ 2 = ∑ i : Fin d, |k i| ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs]
        rw [h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
      nlinarith [norm_nonneg k, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (k i)]
    calc ‖k‖ * ‖(physFourierₗᵢ d ψ : Vec d → ℂ) k‖
        ≤ (∑ i : Fin d, |k i|) * ‖(physFourierₗᵢ d ψ : Vec d → ℂ) k‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = ∑ i : Fin d, ‖((k i : ℝ) : ℂ) * (physFourierₗᵢ d ψ : Vec d → ℂ) k‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · intro hmem
    have hki_mem : ∀ i : Fin d,
        MemLp (fun k : Vec d => (Complex.I * (k i : ℂ)) * (physFourierₗᵢ d ψ : Vec d → ℂ) k) 2 volume := fun i => by
      refine hmem.norm.mono'
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (physFourierₗᵢ d ψ)))
        (Eventually.of_forall fun k => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg k)]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k i) (norm_nonneg _)
    let gi : Fin d → Lp ℂ 2 (volume : Measure (Vec d)) := fun i =>
      (physFourierₗᵢ d).symm ((hki_mem i).toLp _)
    let g : Vec d → VecC d := fun x => WithLp.toLp 2 (fun i => (gi i : Vec d → ℂ) x)
    refine ⟨g, ?_, ?_, ?_⟩
    · simpa [Measure.restrict_univ] using Lp.memLp ψ
    · rw [Measure.restrict_univ]
      have hmeas_g : AEStronglyMeasurable g volume := by
        have hg_sum : g = fun x => ∑ i : Fin d, (gi i : Vec d → ℂ) x • EuclideanSpace.single i (1 : ℂ) := by
          ext x j
          simp [g, Pi.single_apply]
        rw [hg_sum]
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          (Lp.aestronglyMeasurable (gi i)).smul_const (EuclideanSpace.single i (1 : ℂ))
      have hsum_mem : MemLp (fun x : Vec d => ∑ i : Fin d, ‖(gi i : Vec d → ℂ) x‖) 2 volume :=
        memLp_finsetSum Finset.univ fun i _ => (Lp.memLp (gi i)).norm
      refine hsum_mem.mono' hmeas_g (Eventually.of_forall fun x => ?_)
      have hsq : ‖g x‖ ^ 2 ≤ (∑ i : Fin d, ‖(gi i : Vec d → ℂ) x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      nlinarith [norm_nonneg (g x), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg ((gi i : Vec d → ℂ) x)]
    · intro φ hφ hcs _ i
      simp only [Measure.restrict_univ]
      let φC : Vec d → ℂ := fun x => (φ x : ℂ)
      have hφC_cd : ContDiff ℝ 1 φC := (Complex.ofRealCLM.contDiff.comp hφ).of_le (by simp)
      have hφC_cs : HasCompactSupport φC := hcs.comp_left Complex.ofReal_zero
      have hφC2 : MemLp φC 2 volume := hφC_cd.continuous.memLp_of_hasCompactSupport hφC_cs
      have hdφC_eq : ∀ x : Vec d, fderiv ℝ φC x (stdBasis i) = (fderiv ℝ φ x (stdBasis i) : ℂ) := fun x => by
        have h1 : HasFDerivAt φC (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt
        rw [h1.fderiv]; rfl
      have hdφC2 : MemLp (fun x => fderiv ℝ φC x (stdBasis i)) 2 volume := by
        have hcont : Continuous (fun x => fderiv ℝ φC x (stdBasis i)) :=
          (hφC_cd.continuous_fderiv (by simp)).clm_apply continuous_const
        have hcs' : HasCompactSupport (fun x => fderiv ℝ φC x (stdBasis i)) :=
          (hφC_cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℂ => L (stdBasis i)) (by simp)
        exact hcont.memLp_of_hasCompactSupport hcs'
      have hL : ∫ x : Vec d, (fderiv ℝ φ x (stdBasis i) : ℂ) * (ψ : Vec d → ℂ) x =
          ⟪hdφC2.toLp (fun x => fderiv ℝ φC x (stdBasis i)), ψ⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hdφC2.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, hx, hdφC_eq x, Complex.conj_ofReal, mul_comm]
      have hR : ∫ x : Vec d, (φ x : ℂ) * g x i = ⟪hφC2.toLp φC, gi i⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφC2.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, hx]
        simp only [φC, g, Complex.conj_ofReal, mul_comm]
      rw [hL, hR, ← inner_physFourierₗᵢ (hdφC2.toLp _) ψ, ← inner_physFourierₗᵢ (hφC2.toLp φC) (gi i)]
      have hFgi : physFourierₗᵢ d (gi i) = (hki_mem i).toLp _ :=
        (physFourierₗᵢ d).apply_symm_apply _
      rw [hFgi, L2.inner_def, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [physFourierₗᵢ_partial_contDiff_ae hφC_cd hφC_cs i hφC2 hdφC2,
        (hki_mem i).coeFn_toLp] with k hk1 hk2
      simp only [RCLike.inner_apply, hk1, hk2, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring

/-! ### 4. Canonical Quadratic Form of `negLaplacian d` = `H¹(ℝ^d)` Dirichlet Form -/

/-- Closed Dirichlet quadratic form `q(ψ) = ‖(-Δ)^{1/2} ψ‖²` on `L²(ℝ^d; ℂ)`. -/
def negLaplacianDirichletForm (d : ℕ) :
    SemiboundedForm (Lp ℂ 2 (volume : Measure (Vec d))) :=
  SemiboundedForm.ofLinearPMap (negLaplacianSqrt d).toPMap

theorem negLaplacianDirichletForm_isClosed (d : ℕ) :
    (negLaplacianDirichletForm d).IsClosed :=
  SemiboundedForm.ofLinearPMap_isClosed (negLaplacianSqrt d).isClosed

theorem mem_negLaplacianDirichletForm_domain_iff {d : ℕ}
    (ψ : Lp ℂ 2 (volume : Measure (Vec d))) :
    ψ ∈ (negLaplacianDirichletForm d).domain ↔ InH1D d (ψ : Vec d → ℂ) := by
  rw [inH1D_iff_memLp_norm_mul_physFourierₗᵢ]
  change ψ ∈ (momNormOp d).toPMap.domain.map (physFourierₗᵢ d).symm.toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hinv : physFourierₗᵢ d ((physFourierₗᵢ d).symm.toLinearMap φ) = φ :=
      (physFourierₗᵢ d).apply_symm_apply φ
    rw [hinv]
    exact hφ
  · intro h
    exact ⟨physFourierₗᵢ d ψ, h, (physFourierₗᵢ d).symm_apply_apply ψ⟩

theorem negLaplacianDirichletForm_eval_eq_weakGrad {d : ℕ}
    (ψ : (negLaplacianDirichletForm d).domain) :
    (negLaplacianDirichletForm d).eval ψ =
      ∫ x : Vec d, ‖weakGradD d (ψ.1 : Vec d → ℂ) x‖ ^ 2 := by
  have hH1 : InH1D d (ψ.1 : Vec d → ℂ) := (mem_negLaplacianDirichletForm_domain_iff ψ.1).mp ψ.2
  have hwg : HasWeakGradOn Set.univ (ψ.1 : Vec d → ℂ) (weakGradD d (ψ.1 : Vec d → ℂ)) :=
    InH1On.hasWeakGradOn_weakGradOn hH1
  have hto : (Lp.memLp ψ.1).toLp (ψ.1 : Vec d → ℂ) = ψ.1 := Lp.toLp_coeFn ψ.1 (Lp.memLp ψ.1)
  have hpl := plancherel_weakGrad_norm_sq hwg (Lp.memLp ψ.1)
  rw [hto] at hpl
  rw [hpl]
  have hev : (negLaplacianDirichletForm d).eval ψ = ‖(negLaplacianSqrt d).toPMap ψ‖ ^ 2 :=
    SemiboundedForm.ofLinearPMap_eval (negLaplacianSqrt d).toPMap ψ
  rw [hev]
  have hmem : physFourierₗᵢ d ψ.1 ∈ (momNormOp d).toPMap.domain :=
    (inH1D_iff_memLp_norm_mul_physFourierₗᵢ ψ.1).mp hH1
  have happ : (negLaplacianSqrt d).toPMap ψ =
      (physFourierₗᵢ d).symm ((momNormOp d).toPMap ⟨physFourierₗᵢ d ψ.1, hmem⟩) := rfl
  rw [happ, LinearIsometryEquiv.norm_map]
  have hnorm_sq : ∀ (f : Lp ℂ 2 (volume : Measure (Vec d))),
      ‖f‖ ^ 2 = ∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 := fun f => by
    have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
    have h2 : ⟪f, f⟫_ℂ = ((∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun k : Vec d => ⟪(f : Vec d → ℂ) k, (f : Vec d → ℂ) k⟫_ℂ) =
          fun k => ((‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
        ext k; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [hpt]
      exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).norm.integrable_sq)
    exact Complex.ofReal_inj.mp (h1.trans h2)
  rw [hnorm_sq]
  refine integral_congr_ae ?_
  filter_upwards [multOpRealPMap_coeFn_ae volume (fun k : Vec d => ‖k‖) ⟨physFourierₗᵢ d ψ.1, hmem⟩] with k hk
  change ‖((multOpRealPMap volume (fun k : Vec d => ‖k‖) ⟨physFourierₗᵢ d ψ.1, hmem⟩ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2 = _
  rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]

/-- The canonical quadratic form of `negLaplacian d` equals `negLaplacianDirichletForm d`. -/
theorem negLaplacian_form_eq_dirichletForm (d : ℕ) :
    (negLaplacian d).form (negLaplacian_bddBelow d) = negLaplacianDirichletForm d := by
  have hsub : (negLaplacian d).toPMap.domain ≤ (negLaplacianDirichletForm d).domain := by
    intro ψ hψ
    rw [mem_negLaplacian_domain_iff] at hψ
    rw [mem_negLaplacianDirichletForm_domain_iff, inH1D_iff_memLp_norm_mul_physFourierₗᵢ]
    refine ((Lp.memLp (physFourierₗᵢ d ψ)).norm.add hψ.norm).mono'
      ((Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (physFourierₗᵢ d ψ))) (Eventually.of_forall fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), Pi.add_apply,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖k‖)]
    nlinarith [sq_nonneg (‖k‖ - 1), norm_nonneg ((physFourierₗᵢ d ψ : Vec d → ℂ) k)]
  have hcore : (negLaplacianDirichletForm d).HasFormCore (negLaplacian d).toPMap.domain := by
    have hγ1 : (negLaplacianDirichletForm d).IsCoerciveShift 1 := fun x => by
      have hev : (negLaplacianDirichletForm d).eval x = ‖(negLaplacianSqrt d).toPMap x‖ ^ 2 :=
        SemiboundedForm.ofLinearPMap_eval _ x
      rw [hev, one_mul]; linarith [sq_nonneg ‖(negLaplacianSqrt d).toPMap x‖]
    rw [SemiboundedForm.hasFormCore_iff_of_shift hγ1]
    refine ⟨hsub, fun x => ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- Truncate `φ = physFourierₗᵢ d x.val` to `closedBall 0 R` for large `R : ℕ`
    let φ : Lp ℂ 2 (volume : Measure (Vec d)) := physFourierₗᵢ d x.val.1
    have hφ_mem : MemLp (fun k : Vec d => (‖k‖ : ℂ) * (φ : Vec d → ℂ) k) 2 volume :=
      (inH1D_iff_memLp_norm_mul_physFourierₗᵢ x.val.1).mp
        ((mem_negLaplacianDirichletForm_domain_iff x.val.1).mp x.val.2)
    -- Dominated convergence of tail integrals as `R → ∞`
    let tail : ℕ → Vec d → ℝ := fun R =>
      ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ).indicator fun k => (1 + ‖k‖ ^ 2) * ‖(φ : Vec d → ℂ) k‖ ^ 2
    have hdom_int : Integrable (fun k : Vec d => (1 + ‖k‖ ^ 2) * ‖(φ : Vec d → ℂ) k‖ ^ 2) volume := by
      have h1 := (Lp.memLp φ).norm.integrable_sq
      have h2 : Integrable (fun k : Vec d => ‖k‖ ^ 2 * ‖(φ : Vec d → ℂ) k‖ ^ 2) volume := by
        refine hφ_mem.norm.integrable_sq.congr (Eventually.of_forall fun k => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]
      have heq : (fun k : Vec d => (1 + ‖k‖ ^ 2) * ‖(φ : Vec d → ℂ) k‖ ^ 2) =
          fun k => ‖(φ : Vec d → ℂ) k‖ ^ 2 + ‖k‖ ^ 2 * ‖(φ : Vec d → ℂ) k‖ ^ 2 := by ext k; ring
      rw [heq]; exact h1.add h2
    have htail_lim : Tendsto (fun R : ℕ => ∫ k : Vec d, tail R k) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _k : Vec d, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun k => (1 + ‖k‖ ^ 2) * ‖(φ : Vec d → ℂ) k‖ ^ 2)
        (fun R => by
          have hset : MeasurableSet ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ) :=
            (isClosed_le continuous_norm continuous_const).measurableSet.compl
          exact hdom_int.aestronglyMeasurable.indicator hset)
        hdom_int (fun R => Eventually.of_forall fun k => by
          dsimp only [tail]
          by_cases hk : ‖k‖ ≤ (R : ℝ)
          · have hnm : k ∉ ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ) := by simp [hk]
            rw [Set.indicator_of_notMem hnm, norm_zero]; positivity
          · have hm : k ∈ ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ) := by simp [hk]
            rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (by positivity)])
        (Eventually.of_forall fun k => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖k‖)
          fun R hR => by
            dsimp only [tail]
            have hnm : k ∉ ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ) := by
              simp [(Nat.le_ceil ‖k‖).trans (Nat.cast_le.mpr hR)]
            exact Set.indicator_of_notMem hnm _)
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htail_lim (ε ^ 2) (sq_pos_of_pos hε)
    have hRlt : ∫ k : Vec d, tail R k < ε ^ 2 := by
      have h := hR R le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun k =>
        Set.indicator_nonneg (fun _ _ => by positivity) k)] at h
      exact h
    let B : Set (Vec d) := Metric.closedBall 0 (R : ℝ)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hφR_mem : MemLp (B.indicator (φ : Vec d → ℂ)) 2 volume :=
      (Lp.memLp φ).indicator hB_meas.nullMeasurableSet
    let φR : Lp ℂ 2 (volume : Measure (Vec d)) := hφR_mem.toLp _
    let ψR : Lp ℂ 2 (volume : Measure (Vec d)) := (physFourierₗᵢ d).symm φR
    have hψR_dom : ψR ∈ (negLaplacian d).toPMap.domain := by
      rw [mem_negLaplacian_domain_iff]
      simp only [ψR, LinearIsometryEquiv.apply_symm_apply]
      have hfn : MemLp (fun k : Vec d => ((‖k‖ ^ 2 : ℝ) : ℂ) * B.indicator (φ : Vec d → ℂ) k) 2 volume := by
        refine ((Lp.memLp φ).norm.const_mul ((R : ℝ) ^ 2)).mono'
          ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
            hφR_mem.aestronglyMeasurable) (Eventually.of_forall fun k => ?_)
        by_cases hk : k ∈ B
        · rw [Set.indicator_of_mem hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          have hkR : ‖k‖ ≤ (R : ℝ) := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hk
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg k) hkR 2) (norm_nonneg _)
        · simp [hk]; positivity
      refine hfn.ae_eq ?_
      filter_upwards [hφR_mem.coeFn_toLp] with k hk; rw [hk]
    let y : SemiboundedForm.FormSpace (negLaplacianDirichletForm d) 1 hγ1 := ⟨⟨ψR, hsub hψR_dom⟩⟩
    refine ⟨y, hψR_dom, ?_⟩
    · rw [dist_eq_norm]
      have hdist_sq : ‖y - x‖ ^ 2 = ∫ k : Vec d, tail R k := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq]
        have hdiff_val : ((y - x).val : Lp ℂ 2 (volume : Measure (Vec d))) = ψR - x.val.1 := rfl
        have hev : (negLaplacianDirichletForm d).eval (y - x).val =
            ‖(negLaplacianSqrt d).toPMap (y - x).val‖ ^ 2 :=
          SemiboundedForm.ofLinearPMap_eval _ _
        rw [hev, one_mul, hdiff_val]
        have hFdiff : physFourierₗᵢ d (ψR - x.val.1) = φR - φ := by
          rw [map_sub]; simp [ψR, φ]
        have h1 : ‖ψR - x.val.1‖ ^ 2 = ∫ k : Vec d, ‖((φR - φ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2 := by
          rw [← norm_physFourierₗᵢ (ψR - x.val.1), hFdiff]
          have hns : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
              ‖f‖ ^ 2 = ∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 := fun f => by
            have ha : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
              rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
            have hb : ⟪f, f⟫_ℂ = ((∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
              rw [L2.inner_def]
              have hpt : (fun k : Vec d => ⟪(f : Vec d → ℂ) k, (f : Vec d → ℂ) k⟫_ℂ) =
                  fun k => ((‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
                ext k; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
              rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).norm.integrable_sq)
            exact Complex.ofReal_inj.mp (ha.trans hb)
          exact hns (φR - φ)
        have h2 : ‖(negLaplacianSqrt d).toPMap (y - x).val‖ ^ 2 =
            ∫ k : Vec d, ‖k‖ ^ 2 * ‖((φR - φ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2 := by
          have hmemD : φR - φ ∈ (momNormOp d).toPMap.domain := by
            rw [← hFdiff]
            exact (inH1D_iff_memLp_norm_mul_physFourierₗᵢ _).mp
              ((mem_negLaplacianDirichletForm_domain_iff _).mp (y - x).val.2)
          have happ : (negLaplacianSqrt d).toPMap (y - x).val =
              (physFourierₗᵢ d).symm ((momNormOp d).toPMap ⟨φR - φ, hmemD⟩) := by
            change (physFourierₗᵢ d).symm ((momNormOp d).toPMap ⟨physFourierₗᵢ d (ψR - x.val.1), _⟩) = _
            congr 2; exact Subtype.ext hFdiff
          rw [happ, LinearIsometryEquiv.norm_map]
          have hns : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
              ‖f‖ ^ 2 = ∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 := fun f => by
            have ha : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
              rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
            have hb : ⟪f, f⟫_ℂ = ((∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
              rw [L2.inner_def]
              have hpt : (fun k : Vec d => ⟪(f : Vec d → ℂ) k, (f : Vec d → ℂ) k⟫_ℂ) =
                  fun k => ((‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
                ext k; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
              rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).norm.integrable_sq)
            exact Complex.ofReal_inj.mp (ha.trans hb)
          rw [hns]
          refine integral_congr_ae ?_
          filter_upwards [multOpRealPMap_coeFn_ae volume (fun k : Vec d => ‖k‖) ⟨φR - φ, hmemD⟩] with k hk
          change ‖((multOpRealPMap volume (fun k : Vec d => ‖k‖) ⟨φR - φ, hmemD⟩ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2 = _
          rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]
        rw [h1, h2]
        have hi2 : Integrable (fun k : Vec d => ‖k‖ ^ 2 * ‖((φR - φ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2) volume := by
          have hmemD : φR - φ ∈ (momNormOp d).toPMap.domain := by
            rw [← hFdiff]
            exact (inH1D_iff_memLp_norm_mul_physFourierₗᵢ _).mp
              ((mem_negLaplacianDirichletForm_domain_iff _).mp (y - x).val.2)
          refine (Lp.memLp ((momNormOp d).toPMap ⟨φR - φ, hmemD⟩)).norm.integrable_sq.congr ?_
          filter_upwards [multOpRealPMap_coeFn_ae volume (fun k : Vec d => ‖k‖) ⟨φR - φ, hmemD⟩] with k hk
          change ‖((multOpRealPMap volume (fun k : Vec d => ‖k‖) ⟨φR - φ, hmemD⟩ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2 = _
          rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]
        rw [← integral_add hi2 (Lp.memLp (φR - φ)).norm.integrable_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub φR φ, hφR_mem.coeFn_toLp] with k hk1 hk2
        simp only [Pi.sub_apply] at hk1
        rw [hk1, hk2]
        dsimp only [tail]
        by_cases hkR : ‖k‖ ≤ (R : ℝ)
        · have hkB : k ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hkR
          have hnm : k ∉ ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ) := by simp [hkR]
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_mem hkB]; simp
        · have hkB : k ∉ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hkR
          have hm : k ∈ ({k : Vec d | ‖k‖ ≤ (R : ℝ)}ᶜ) := by simp [hkR]
          rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hkB, zero_sub, norm_neg]; ring
      rw [norm_sub_rev] at hdist_sq
      nlinarith [norm_nonneg (x - y)]
  refine SemiboundedForm.eq_of_hasFormCore_eq
    ((negLaplacian d).form_isClosed (negLaplacian_bddBelow d))
    (negLaplacianDirichletForm_isClosed d)
    ((negLaplacian d).form_hasFormCore_domain (negLaplacian_bddBelow d))
    hcore fun x => ?_
  rw [(negLaplacian d).form_eval_domain (negLaplacian_bddBelow d) x]
  have hev : (negLaplacianDirichletForm d).eval ⟨x.1, hsub x.2⟩ =
      ‖(negLaplacianSqrt d).toPMap ⟨x.1, hsub x.2⟩‖ ^ 2 :=
    SemiboundedForm.ofLinearPMap_eval (negLaplacianSqrt d).toPMap ⟨x.1, hsub x.2⟩
  rw [hev]
  rw [← inner_physFourierₗᵢ x.1 ((negLaplacian d).toPMap x), L2.inner_def,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have hmemN : physFourierₗᵢ d x.1 ∈ (momNormOp d).toPMap.domain :=
    (inH1D_iff_memLp_norm_mul_physFourierₗᵢ x.1).mp
      ((mem_negLaplacianDirichletForm_domain_iff x.1).mp (hsub x.2))
  have happ : (negLaplacianSqrt d).toPMap ⟨x.1, hsub x.2⟩ =
      (physFourierₗᵢ d).symm ((momNormOp d).toPMap ⟨physFourierₗᵢ d x.1, hmemN⟩) := rfl
  rw [happ, LinearIsometryEquiv.norm_map]
  have hns : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      ‖f‖ ^ 2 = ∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 := fun f => by
    have ha : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
    have hb : ⟪f, f⟫_ℂ = ((∫ k : Vec d, ‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun k : Vec d => ⟪(f : Vec d → ℂ) k, (f : Vec d → ℂ) k⟫_ℂ) =
          fun k => ((‖(f : Vec d → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
        ext k; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp f).norm.integrable_sq)
    exact Complex.ofReal_inj.mp (ha.trans hb)
  rw [hns]
  refine integral_congr_ae ?_
  filter_upwards [physFourierₗᵢ_negLaplacian_ae x,
    multOpRealPMap_coeFn_ae volume (fun k : Vec d => ‖k‖) ⟨physFourierₗᵢ d x.1, hmemN⟩] with k hk1 hk2
  simp only [Complex.reCLM_apply, RCLike.inner_apply, hk1]
  change ((((‖k‖ ^ 2 : ℝ) : ℂ) * (physFourierₗᵢ d x.1 : Vec d → ℂ) k) *
      (starRingEnd ℂ) ((physFourierₗᵢ d x.1 : Vec d → ℂ) k)).re =
    ‖((multOpRealPMap volume (fun k : Vec d => ‖k‖) ⟨physFourierₗᵢ d x.1, hmemN⟩ : Lp ℂ 2 volume) : Vec d → ℂ) k‖ ^ 2
  rw [hk2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), mul_pow]
  have hrew : ((‖k‖ ^ 2 : ℝ) : ℂ) * (physFourierₗᵢ d x.1 : Vec d → ℂ) k *
        (starRingEnd ℂ) ((physFourierₗᵢ d x.1 : Vec d → ℂ) k) =
      (((‖k‖ ^ 2 * ‖(physFourierₗᵢ d x.1 : Vec d → ℂ) k‖ ^ 2 : ℝ)) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hrew, Complex.ofReal_re]

theorem mem_negLaplacian_form_domain_iff {d : ℕ} (ψ : Lp ℂ 2 (volume : Measure (Vec d))) :
    ψ ∈ ((negLaplacian d).form (negLaplacian_bddBelow d)).domain ↔ InH1D d (ψ : Vec d → ℂ) := by
  rw [negLaplacian_form_eq_dirichletForm]
  exact mem_negLaplacianDirichletForm_domain_iff ψ

theorem negLaplacian_form_eval {d : ℕ}
    (ψ : ((negLaplacian d).form (negLaplacian_bddBelow d)).domain) :
    ((negLaplacian d).form (negLaplacian_bddBelow d)).eval ψ =
      ∫ x : Vec d, ‖weakGradD d (ψ.1 : Vec d → ℂ) x‖ ^ 2 := by
  generalize hq : (negLaplacian d).form (negLaplacian_bddBelow d) = q at ψ ⊢
  rw [negLaplacian_form_eq_dirichletForm d] at hq
  subst hq
  exact negLaplacianDirichletForm_eval_eq_weakGrad ψ

/-! ### 5. Shifted Resolvent `(-Δ + λ)⁻¹` = Yukawa Convolution & Positivity -/

private lemma measurePreserving_sub_prod_vec {d : ℕ} :
    MeasurePreserving (fun p : Vec d × Vec d => (p.1 - p.2, p.2))
      ((volume : Measure (Vec d)).prod volume) ((volume : Measure (Vec d)).prod volume) :=
  measurePreserving_sub_prod volume volume

private lemma aestronglyMeasurable_comp_sub_prod_vec {d : ℕ} {E : Type*} [TopologicalSpace E]
    {F : Vec d × Vec d → E} (hF : AEStronglyMeasurable F ((volume : Measure (Vec d)).prod volume)) :
    AEStronglyMeasurable (fun p : Vec d × Vec d => F (p.1 - p.2, p.2))
      ((volume : Measure (Vec d)).prod volume) :=
  hF.comp_measurePreserving measurePreserving_sub_prod_vec

private lemma integrable_comp_sub_prod_vec {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : Vec d × Vec d → E} (hF : Integrable F ((volume : Measure (Vec d)).prod volume)) :
    Integrable (fun p : Vec d × Vec d => F (p.1 - p.2, p.2))
      ((volume : Measure (Vec d)).prod volume) :=
  memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hF).comp_measurePreserving measurePreserving_sub_prod_vec)

private lemma integrable_comp_sub_left_vec {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : Vec d → E} (hF : Integrable F volume) (x : Vec d) :
    Integrable (fun y : Vec d => F (x - y)) volume :=
  memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hF).comp_measurePreserving (Measure.measurePreserving_sub_left volume x))

/-- Convolution with `yukawaKernel d 2 lam` as a bounded linear operator on `L²(ℝ^d; ℂ)`
with operator norm `≤ lam⁻¹`. -/
def yukawaConvCLM (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) :=
  have hmem : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      MemLp (fun x : Vec d => ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y) 2 volume :=
    fun f => (yukawa_conv_memLp_and_norm_sq_le (d := d) two_pos hlam (Lp.memLp f)).1
  let hlin : Lp ℂ 2 (volume : Measure (Vec d)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Vec d)) :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        have hslice : ∀ h : Lp ℂ 2 (volume : Measure (Vec d)), ∀ᵐ x : Vec d ∂volume,
            Integrable (fun y : Vec d => (yukawaKernel d 2 lam (x - y) : ℂ) * (h : Vec d → ℂ) y) volume := fun h => by
          have hK_int : Integrable (fun z : Vec d => yukawaKernel d 2 lam z) volume :=
            integrable_yukawaKernel two_pos hlam
          have hK_nn : ∀ z, 0 ≤ yukawaKernel d 2 lam z := yukawaKernel_nonneg two_pos lam
          have hprod : Integrable (fun p : Vec d × Vec d =>
              yukawaKernel d 2 lam (p.1 - p.2) * ‖(h : Vec d → ℂ) p.2‖ ^ 2)
              ((volume : Measure (Vec d)).prod volume) :=
            integrable_comp_sub_prod_vec (hK_int.mul_prod (Lp.memLp h).norm.integrable_sq)
          have hsq_ae := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.1
          filter_upwards [hsq_ae] with x hx
          have hKx : Integrable (fun y : Vec d => yukawaKernel d 2 lam (x - y)) volume :=
            integrable_comp_sub_left_vec hK_int x
          have hmeas : AEStronglyMeasurable
              (fun y : Vec d => (yukawaKernel d 2 lam (x - y) : ℂ) * (h : Vec d → ℂ) y) volume :=
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hKx.aestronglyMeasurable).mul
              (Lp.aestronglyMeasurable h)
          refine (hKx.add hx).mono' hmeas (Eventually.of_forall fun y => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn _), Pi.add_apply]
          have hle : ‖(h : Vec d → ℂ) y‖ ≤ 1 + ‖(h : Vec d → ℂ) y‖ ^ 2 := by
            nlinarith [sq_nonneg (‖(h : Vec d → ℂ) y‖ - 1)]
          have := mul_le_mul_of_nonneg_left hle (hK_nn (x - y))
          linarith
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, hslice f, hslice g] with x h1 h2 h3 h4 hsf hsg
        simp only [Pi.add_apply] at h2 ⊢
        rw [h1, h2, h3, h4, ← integral_add hsf hsg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        simp only [Pi.add_apply] at hy
        rw [hy, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
        rw [h1, h2, h3, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        simp only [Pi.smul_apply, smul_eq_mul] at hy
        rw [hy]; ring }
  LinearMap.mkContinuous hlin lam⁻¹ fun f => by
    have hbd := (yukawa_conv_memLp_and_norm_sq_le (d := d) two_pos hlam (Lp.memLp f)).2
    have hns : ∀ h : Lp ℂ 2 (volume : Measure (Vec d)),
        ‖h‖ ^ 2 = ∫ x : Vec d, ‖(h : Vec d → ℂ) x‖ ^ 2 := fun h => by
      have ha : ((‖h‖ ^ 2 : ℝ) : ℂ) = ⟪h, h⟫_ℂ := by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h).symm
      have hb : ⟪h, h⟫_ℂ = ((∫ x : Vec d, ‖(h : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hpt : (fun x : Vec d => ⟪(h : Vec d → ℂ) x, (h : Vec d → ℂ) x⟫_ℂ) =
            fun x => ((‖(h : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
        rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp h).norm.integrable_sq)
      exact Complex.ofReal_inj.mp (ha.trans hb)
    have hsq : ‖hlin f‖ ^ 2 ≤ (lam⁻¹ * ‖f‖) ^ 2 := by
      rw [hns (hlin f), mul_pow, hns f]
      have heq : ∫ x : Vec d, ‖(hlin f : Vec d → ℂ) x‖ ^ 2 =
          ∫ x : Vec d, ‖∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(hmem f).coeFn_toLp] with x hx
        change ‖((hmem f).toLp _ : Vec d → ℂ) x‖ ^ 2 = _
        rw [hx]
      rw [heq]
      exact hbd
    nlinarith [norm_nonneg (hlin f), mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg f)]

lemma yukawaConvCLM_coeFn_ae (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    (yukawaConvCLM d hlam f : Vec d → ℂ) =ᵐ[volume]
      fun x : Vec d => ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y :=
  (yukawa_conv_memLp_and_norm_sq_le (d := d) two_pos hlam (Lp.memLp f)).1.coeFn_toLp

/-- **Exact Resolvent Kernel Identity**: `(-Δ + λ)⁻¹` equals convolution with
`yukawaKernel d 2 lam` on `L²(ℝ^d; ℂ)`. -/
theorem shiftedResolvent_negLaplacian_eq_yukawaConvCLM (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    shiftedResolvent (negLaplacian d).toPMap lam = yukawaConvCLM d hlam := by
  -- First show agreement on every `f ∈ L¹ ∩ L²`, then extend by density of truncated balls `1_{B(0,R)} f`!
  have hL1L2 : ∀ f : Lp ℂ 2 (volume : Measure (Vec d)), Integrable (f : Vec d → ℂ) volume →
      shiftedResolvent (negLaplacian d).toPMap lam f = yukawaConvCLM d hlam f := fun f hf1 => by
    apply (physFourierₗᵢ d).injective
    -- LHS Fourier transform: `((‖k‖² + lam)⁻¹ : ℂ) * (physFourierₗᵢ d f) k`
    have hLHS : ((physFourierₗᵢ d (shiftedResolvent (negLaplacian d).toPMap lam f) : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
        fun k : Vec d => (((‖k‖ ^ 2 + lam)⁻¹ : ℝ) : ℂ) * (physFourierₗᵢ d f : Vec d → ℂ) k := by
      have hconj : shiftedResolvent (negLaplacian d).toPMap lam =
          (physFourierₗᵢ d).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            (shiftedResolvent (momSqOp d).toPMap lam ∘L
              (physFourierₗᵢ d).toContinuousLinearEquiv.toContinuousLinearMap) := by
        unfold shiftedResolvent negLaplacian
        have hz : -(lam : ℂ) ∈ operatorResolventSet (momSqOp d).toPMap := by
          have hneg : (-(lam : ℂ)) = ((-lam : ℝ) : ℂ) := by push_cast; rfl
          rw [hneg]
          exact (mem_operatorResolventSet_of_lt_lowerBound (momSqOp d).isSelfAdjoint
            (momSqOp_isSemiboundedBelow d) (neg_lt_zero.mpr hlam)).1
        change resolvent ((momSqOp d).toPMap.conjUnitary (physFourierₗᵢ d).symm) (-(lam : ℂ)) = _
        rw [resolvent_conjUnitary (physFourierₗᵢ d).symm (momSqOp d).toPMap hz]
        rfl
      rw [hconj]
      have happ_eq : physFourierₗᵢ d (((physFourierₗᵢ d).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (shiftedResolvent (momSqOp d).toPMap lam ∘L
            (physFourierₗᵢ d).toContinuousLinearEquiv.toContinuousLinearMap)) f) =
          shiftedResolvent (momSqOp d).toPMap lam (physFourierₗᵢ d f) := by
        change physFourierₗᵢ d ((physFourierₗᵢ d).symm (shiftedResolvent (momSqOp d).toPMap lam (physFourierₗᵢ d f))) = _
        exact (physFourierₗᵢ d).apply_symm_apply _
      rw [happ_eq]
      have hres := multOpReal_resolvent_coe_ae volume (m := fun k : Vec d => ‖k‖ ^ 2)
        (continuous_norm.pow 2).aestronglyMeasurable (c := 0) (r := -lam)
        (Eventually.of_forall fun _ => sq_nonneg _) (neg_lt_zero.mpr hlam) (physFourierₗᵢ d f)
      filter_upwards [hres] with k hk
      change ((resolvent (momSqOp d).toPMap (-(lam : ℂ)) (physFourierₗᵢ d f) : Lp ℂ 2 volume) : Vec d → ℂ) k = _
      have hneg : (-(lam : ℂ)) = ((-lam : ℝ) : ℂ) := by push_cast; rfl
      dsimp only [momSqOp]
      rw [hneg, hk]
      congr 2; ring
    -- RHS Fourier transform via Fubini convolution theorem on `L¹ ∩ L²`
    have hK_int : Integrable (fun z : Vec d => yukawaKernel d 2 lam z) volume :=
      integrable_yukawaKernel two_pos hlam
    have hK_meas_sub : AEStronglyMeasurable (fun p : Vec d × Vec d => (yukawaKernel d 2 lam (p.1 - p.2) : ℂ))
        ((volume : Measure (Vec d)).prod volume) :=
      aestronglyMeasurable_comp_sub_prod_vec
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).comp_fst)
    have hprod_norm : Integrable (fun p : Vec d × Vec d =>
        yukawaKernel d 2 lam (p.1 - p.2) * ‖(f : Vec d → ℂ) p.2‖)
        ((volume : Measure (Vec d)).prod volume) :=
      integrable_comp_sub_prod_vec (hK_int.mul_prod hf1.norm)
    have hconv_int : Integrable
        (fun x : Vec d => ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y) volume := by
      have hprodC : Integrable (fun p : Vec d × Vec d =>
          (yukawaKernel d 2 lam (p.1 - p.2) : ℂ) * (f : Vec d → ℂ) p.2)
          ((volume : Measure (Vec d)).prod volume) := by
        refine hprod_norm.mono' (hK_meas_sub.mul (Lp.aestronglyMeasurable f).comp_snd) (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (yukawaKernel_nonneg two_pos lam _)]
      exact hprodC.integral_prod_left
    have hconv_mem2 := (yukawa_conv_memLp_and_norm_sq_le (d := d) two_pos hlam (Lp.memLp f)).1
    have hconv_fourier : ∀ k : Vec d,
        physFourierInt (fun x : Vec d => ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y) k =
          (((‖k‖ ^ 2 + lam)⁻¹ : ℝ) : ℂ) * physFourierInt (f : Vec d → ℂ) k := fun k => by
      have hprodE : Integrable (fun p : Vec d × Vec d =>
          Complex.exp (-Complex.I * (⟪k, p.1⟫_ℝ : ℂ)) *
            ((yukawaKernel d 2 lam (p.1 - p.2) : ℂ) * (f : Vec d → ℂ) p.2))
          ((volume : Measure (Vec d)).prod volume) := by
        have he_meas : AEStronglyMeasurable (fun p : Vec d × Vec d =>
            Complex.exp (-Complex.I * (⟪k, p.1⟫_ℝ : ℂ))) ((volume : Measure (Vec d)).prod volume) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))).aestronglyMeasurable
        refine hprod_norm.mono' (he_meas.mul (hK_meas_sub.mul (Lp.aestronglyMeasurable f).comp_snd))
          (Eventually.of_forall fun p => ?_)
        have hn1 : ‖Complex.exp (-Complex.I * (⟪k, p.1⟫_ℝ : ℂ))‖ = 1 := by
          have : -Complex.I * (⟪k, p.1⟫_ℝ : ℂ) = ((-⟪k, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hn1, one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (yukawaKernel_nonneg two_pos lam _)]
      unfold physFourierInt
      have hpush : ∫ x : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y =
          ∫ x : Vec d, ∫ y : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            ((yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [← integral_const_mul]
      rw [hpush, integral_integral_swap hprodE]
      have hinner : ∀ y : Vec d,
          ∫ x : Vec d, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
              ((yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y) =
            (((‖k‖ ^ 2 + lam)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (f : Vec d → ℂ) y) := fun y => by
        have hshift := integral_add_right_eq_self (μ := volume)
          (fun z : Vec d => Complex.exp (-Complex.I * (⟪k, z + y⟫_ℝ : ℂ)) *
            ((yukawaKernel d 2 lam z : ℂ) * (f : Vec d → ℂ) y)) (-y)
        have hsimp : (fun z : Vec d => Complex.exp (-Complex.I * (⟪k, z + (-y) + y⟫_ℝ : ℂ)) *
              ((yukawaKernel d 2 lam (z + (-y)) : ℂ) * (f : Vec d → ℂ) y)) =
            fun x => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
              ((yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y) := by
          ext x; simp [sub_eq_add_neg]
        rw [hsimp] at hshift
        rw [hshift]
        have hfac : (fun z : Vec d => Complex.exp (-Complex.I * (⟪k, z + y⟫_ℝ : ℂ)) *
              ((yukawaKernel d 2 lam z : ℂ) * (f : Vec d → ℂ) y)) =
            fun z => (Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)) * (yukawaKernel d 2 lam z : ℂ)) *
              (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (f : Vec d → ℂ) y) := by
          ext z
          rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
          ring
        rw [hfac, integral_mul_const]
        have hK := physFourierInt_yukawaKernel (d := d) two_pos hlam k
        unfold physFourierInt at hK
        rw [hK]
        congr 2; norm_num
      simp_rw [hinner]
      rw [integral_const_mul]
    have hRHS_eq : yukawaConvCLM d hlam f = hconv_mem2.toLp _ := rfl
    have hto_f : (Lp.memLp f).toLp (f : Vec d → ℂ) = f := Lp.toLp_coeFn f (Lp.memLp f)
    have hRHS_F := physFourierₗᵢ_eq_physFourierInt_ae hconv_int hconv_mem2
    have hf_F := physFourierₗᵢ_eq_physFourierInt_ae hf1 (Lp.memLp f)
    rw [hto_f] at hf_F
    apply Lp.ext
    filter_upwards [hLHS, hRHS_F, hf_F] with k hkL hkR hkf
    rw [hRHS_eq, hkL, hkR, hkf, hconv_fourier k]
    ring
  -- Extend from `L¹ ∩ L²` to all `f ∈ L²` via `f_R = (closedBall 0 R).indicator f → f` in `L²`!
  ext1 f
  let fR : ℕ → Lp ℂ 2 (volume : Measure (Vec d)) := fun R =>
    ((Lp.memLp f).indicator (measurableSet_closedBall (x := (0 : Vec d)) (ε := (R : ℝ))).nullMeasurableSet).toLp _
  have hfR_L1 : ∀ R : ℕ, Integrable (fR R : Vec d → ℂ) volume := fun R => by
    have hmem := (Lp.memLp f).indicator (measurableSet_closedBall (x := (0 : Vec d)) (ε := (R : ℝ))).nullMeasurableSet
    have h1 : Integrable ((Metric.closedBall (0 : Vec d) (R : ℝ)).indicator (f : Vec d → ℂ)) volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Vec d) (R : ℝ))) :=
        ⟨by simp [measure_closedBall_lt_top]⟩
      have hres : IntegrableOn (f : Vec d → ℂ) (Metric.closedBall (0 : Vec d) (R : ℝ)) volume :=
        memLp_one_iff_integrable.mp (((Lp.memLp f).restrict (Metric.closedBall (0 : Vec d) (R : ℝ))).mono_exponent one_le_two)
      exact (integrable_indicator_iff measurableSet_closedBall).mpr hres
    exact h1.congr hmem.coeFn_toLp.symm
  have hfR_lim : Tendsto fR atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun R : ℕ => ‖fR R - f‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : Vec d, (0 : ℝ) := by simp
      rw [h0]
      have heq : ∀ R : ℕ, ‖fR R - f‖ ^ 2 =
          ∫ x : Vec d, ({x : Vec d | ‖x‖ ≤ (R : ℝ)}ᶜ).indicator (fun x => ‖(f : Vec d → ℂ) x‖ ^ 2) x := fun R => by
        have hns : ∀ h : Lp ℂ 2 (volume : Measure (Vec d)),
            ‖h‖ ^ 2 = ∫ x : Vec d, ‖(h : Vec d → ℂ) x‖ ^ 2 := fun h => by
          have ha : ((‖h‖ ^ 2 : ℝ) : ℂ) = ⟪h, h⟫_ℂ := by
            rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h).symm
          have hb : ⟪h, h⟫_ℂ = ((∫ x : Vec d, ‖(h : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [L2.inner_def]
            have hpt : (fun x : Vec d => ⟪(h : Vec d → ℂ) x, (h : Vec d → ℂ) x⟫_ℂ) =
                fun x => ((‖(h : Vec d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
              ext x; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
            rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp h).norm.integrable_sq)
          exact Complex.ofReal_inj.mp (ha.trans hb)
        rw [hns]
        refine integral_congr_ae ?_
        have hmem := (Lp.memLp f).indicator (measurableSet_closedBall (x := (0 : Vec d)) (ε := (R : ℝ))).nullMeasurableSet
        filter_upwards [Lp.coeFn_sub (fR R) f, hmem.coeFn_toLp] with x h1 h2
        simp only [Pi.sub_apply] at h1
        rw [h1, h2]
        by_cases hx : ‖x‖ ≤ (R : ℝ)
        · have hxB : x ∈ Metric.closedBall (0 : Vec d) (R : ℝ) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          have hnm : x ∉ ({x : Vec d | ‖x‖ ≤ (R : ℝ)}ᶜ) := by simp [hx]
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_mem hxB]; simp
        · have hxB : x ∉ Metric.closedBall (0 : Vec d) (R : ℝ) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx
          have hm : x ∈ ({x : Vec d | ‖x‖ ≤ (R : ℝ)}ᶜ) := by simp [hx]
          rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hxB, zero_sub, norm_neg]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖(f : Vec d → ℂ) x‖ ^ 2)
        (fun R => (Lp.memLp f).norm.integrable_sq.aestronglyMeasurable.indicator
          (isClosed_le continuous_norm continuous_const).measurableSet.compl)
        (Lp.memLp f).norm.integrable_sq
        (fun R => Eventually.of_forall fun x => by
          by_cases hx : x ∈ ({x : Vec d | ‖x‖ ≤ (R : ℝ)}ᶜ)
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg _)
        (Eventually.of_forall fun x => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖)
          fun R hR => Set.indicator_of_notMem (by simp [(Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hR)]) _)
    have hsqrt := hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have h1 : Tendsto (fun R => shiftedResolvent (negLaplacian d).toPMap lam (fR R)) atTop
      (𝓝 (shiftedResolvent (negLaplacian d).toPMap lam f)) :=
    ((shiftedResolvent (negLaplacian d).toPMap lam).continuous.tendsto f).comp hfR_lim
  have h2 : Tendsto (fun R => yukawaConvCLM d hlam (fR R)) atTop
      (𝓝 (yukawaConvCLM d hlam f)) :=
    ((yukawaConvCLM d hlam).continuous.tendsto f).comp hfR_lim
  have heq : (fun R => shiftedResolvent (negLaplacian d).toPMap lam (fR R)) =
      fun R => yukawaConvCLM d hlam (fR R) := funext fun R => hL1L2 (fR R) (hfR_L1 R)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Pointwise a.e. representation of `(-Δ + λ)⁻¹ f` as convolution with `yukawaKernel d 2 lam`. -/
theorem shiftedResolvent_negLaplacian_coe_ae (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) :
    ((shiftedResolvent (negLaplacian d).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) =ᵐ[volume]
      fun x : Vec d => ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y := by
  rw [shiftedResolvent_negLaplacian_eq_yukawaConvCLM d hlam]
  exact yukawaConvCLM_coeFn_ae d hlam f

/-- **Positivity preservation** of `(-Δ + λ)⁻¹` (`λ > 0`): real nonnegative `L²` functions map
to real nonnegative `L²` functions. -/
theorem shiftedResolvent_negLaplacian_positivityPreserving (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure (Vec d)))
    (hreal : ∀ᵐ x : Vec d ∂volume, ((f : Vec d → ℂ) x).im = 0 ∧ 0 ≤ ((f : Vec d → ℂ) x).re) :
    ∀ᵐ x : Vec d ∂volume,
      (((shiftedResolvent (negLaplacian d).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) x).im = 0 ∧
      0 ≤ (((shiftedResolvent (negLaplacian d).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  filter_upwards [shiftedResolvent_negLaplacian_coe_ae d hlam f] with x hx
  rw [hx]
  have hcongr : ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y =
      ∫ y : Vec d, (((yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re : ℝ)) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hreal] with y hy
    have hfy : (f : Vec d → ℂ) y = (((f : Vec d → ℂ) y).re : ℂ) := Complex.ext rfl (by simp [hy.1])
    conv_lhs => rw [hfy]
    rw [← Complex.ofReal_mul]
  rw [hcongr]
  have hof : ∫ y : Vec d, (((yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re : ℝ)) : ℂ) =
      (((∫ y : Vec d, yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re : ℝ)) : ℂ) :=
    integral_ofReal
  rw [hof]
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_re]
  exact integral_nonneg_of_ae (by
    filter_upwards [hreal] with y hy
    exact mul_nonneg (yukawaKernel_nonneg two_pos lam _) hy.2)

/-- **Positivity improvement** of `(-Δ + λ)⁻¹` (`λ > 0`): if `f ≥ 0` a.e. and `f ≠ 0`, then
`((-Δ + λ)⁻¹ f)(x) > 0` for a.e. `x ∈ ℝ^d`. -/
theorem shiftedResolvent_negLaplacian_positivityImproving (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℂ 2 (volume : Measure (Vec d))) (hf_ne : f ≠ 0)
    (hreal : ∀ᵐ x : Vec d ∂volume, ((f : Vec d → ℂ) x).im = 0 ∧ 0 ≤ ((f : Vec d → ℂ) x).re) :
    ∀ᵐ x : Vec d ∂volume,
      (((shiftedResolvent (negLaplacian d).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) x).im = 0 ∧
      0 < (((shiftedResolvent (negLaplacian d).toPMap lam f : Lp ℂ 2 volume) : Vec d → ℂ) x).re := by
  -- Integrability of the convolution slice for a.e. `x`
  have hK_int : Integrable (fun z : Vec d => yukawaKernel d 2 lam z) volume :=
    integrable_yukawaKernel two_pos hlam
  have hK_nn : ∀ z, 0 ≤ yukawaKernel d 2 lam z := yukawaKernel_nonneg two_pos lam
  have hprod : Integrable (fun p : Vec d × Vec d =>
      yukawaKernel d 2 lam (p.1 - p.2) * ‖(f : Vec d → ℂ) p.2‖ ^ 2)
      ((volume : Measure (Vec d)).prod volume) :=
    integrable_comp_sub_prod_vec (hK_int.mul_prod (Lp.memLp f).norm.integrable_sq)
  have hslice_ae : ∀ᵐ x : Vec d ∂volume,
      Integrable (fun y : Vec d => yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re) volume := by
    filter_upwards [(integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.1] with x hx
    have hKx : Integrable (fun y : Vec d => yukawaKernel d 2 lam (x - y)) volume :=
      integrable_comp_sub_left_vec hK_int x
    have hmeas : AEStronglyMeasurable (fun y : Vec d => yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re) volume :=
      hKx.aestronglyMeasurable.mul (Complex.reCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    refine (hKx.add hx).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn _), Pi.add_apply]
    have hle : |((f : Vec d → ℂ) y).re| ≤ 1 + ‖(f : Vec d → ℂ) y‖ ^ 2 := by
      have h1 : |((f : Vec d → ℂ) y).re| ≤ ‖(f : Vec d → ℂ) y‖ := Complex.abs_re_le_norm _
      nlinarith [sq_nonneg (‖(f : Vec d → ℂ) y‖ - 1)]
    have := mul_le_mul_of_nonneg_left hle (hK_nn (x - y))
    linarith
  -- `yukawaKernel d 2 lam (x - y) > 0` for a.e. `y`!
  have hK_pos_ae : ∀ x : Vec d, ∀ᵐ y : Vec d ∂volume, 0 < yukawaKernel d 2 lam (x - y) := fun x => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine Eventually.of_forall fun y => ?_
      -- For `d = 0`, `heatKernel 0 2 t z = 1`, so `yukawaKernel 0 2 lam z = lam⁻¹ > 0`!
      unfold yukawaKernel heatKernel
      have heq : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) *
            ((2 * Real.pi * 2 * t) ^ (-(0 : ℕ) / 2 : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * 2 * t))) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        have h0 : ‖x - y‖ = 0 := by simp [Subsingleton.elim (x - y) 0]
        simp [h0]
      rw [heq]
      have hpos : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) = lam⁻¹ := by
        have h1 := _root_.integral_exp_neg_mul_rpow (p := 1) (b := lam) zero_lt_one hlam
        simpa [Real.rpow_neg_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] using h1
      rw [hpos]
      exact inv_pos.mpr hlam
    · have hae_ne : ∀ᵐ y : Vec d ∂volume, x - y ≠ 0 := by
        have h0 : (volume : Measure (Vec d)) ({x} : Set (Vec d)) = 0 := by
          have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
          rw [show ({x} : Set (Vec d)) = Metric.closedBall x 0 from (Metric.closedBall_zero).symm,
            EuclideanSpace.volume_closedBall]
          simp [zero_pow hd.ne']
        rw [ae_iff]
        have hset : {y : Vec d | ¬x - y ≠ 0} = ({x} : Set (Vec d)) := by
          ext y; simp [sub_eq_zero, eq_comm]
        rw [hset]; exact h0
      filter_upwards [hae_ne] with y hy
      exact yukawaKernel_pos_of_ne_zero two_pos hlam hy
  filter_upwards [shiftedResolvent_negLaplacian_coe_ae d hlam f, hslice_ae] with x hx hslice
  rw [hx]
  have hcongr : ∫ y : Vec d, (yukawaKernel d 2 lam (x - y) : ℂ) * (f : Vec d → ℂ) y =
      ∫ y : Vec d, (((yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re : ℝ)) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hreal] with y hy
    have hfy : (f : Vec d → ℂ) y = (((f : Vec d → ℂ) y).re : ℂ) := Complex.ext rfl (by simp [hy.1])
    conv_lhs => rw [hfy]
    rw [← Complex.ofReal_mul]
  rw [hcongr]
  have hof : ∫ y : Vec d, (((yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re : ℝ)) : ℂ) =
      (((∫ y : Vec d, yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re : ℝ)) : ℂ) :=
    integral_ofReal
  rw [hof]
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_re]
  have hnn : 0 ≤ ∫ y : Vec d, yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re :=
    integral_nonneg_of_ae (by filter_upwards [hreal] with y hy; exact mul_nonneg (hK_nn _) hy.2)
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso
    have hae0 : (fun y : Vec d => yukawaKernel d 2 lam (x - y) * ((f : Vec d → ℂ) y).re) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [hreal] with y hy; exact mul_nonneg (hK_nn _) hy.2) hslice).mp hzero.symm
    apply hf_ne
    apply Lp.ext
    filter_upwards [hae0, hK_pos_ae x, hreal, Lp.coeFn_zero ℂ 2 volume] with y hy0 hyK hyr hz0
    rw [hz0]
    have hre0 : ((f : Vec d → ℂ) y).re = 0 :=
      (mul_eq_zero.mp hy0).resolve_left hyK.ne'
    exact Complex.ext (by simpa using hre0) (by simpa using hyr.1)
  · exact hpos

end PauliFierzUV.Foundations.Analysis
