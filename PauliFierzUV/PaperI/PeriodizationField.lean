import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Gaussian.SmoothField
import PauliFierzUV.PaperI.ErrorKernel
import PauliFierzUV.PaperI.PeriodizationSobolev
import PauliFierzUV.PaperI.PeriodizationQSpace
import PauliFierzUV.PaperI.FieldEnergy

/-!
# Paper I, Section 5: Continuum & Torus One-Photon Spaces, Splittings, and Continuous Field Versions

Paper I is arXiv:2610.34122. This module builds the analytic and probabilistic infrastructure
for Theorem 5.1 (`thm:periodization`):

1. **Continuum ball one-photon space (`BallPhotonSpace`)**:
   - `BallRegion := Metric.ball (0 : Vec3) π` and `BallPhotonSpace := Lp Vec3C 2 (volume.restrict BallRegion)`,
   - Real-structure conjugation `(ballConj f)(k) = conj (f (-k))` (`Conjugation BallPhotonSpace`),
   - Bounded self-adjoint nonnegative frequency operator `ballOmegaOp` (`(ω f)(k) = ‖k‖ f(k)`),
   - `ω^{-1/2}` Cauchy–Schwarz relative bound (`ballOmegaCLM_inner_sq_le_of_lintegral`).
2. **Continuum, cell, and remainder form factors & inner-mode unitary equivalence**:
   - `contDerivVec`, `cellDerivVec`, `remDerivVec` in `BallPhotonSpace` representing
     `derivFormFactor`, `derivCellFactor`, `derivRemFactor` from `ErrorKernel`,
   - Orthonormal inner-cell basis `innerCellVec`, `innerSubspace L`, `torusInnerSubspace L`,
     `torusOuterSubspace L`, `J`-intertwining unitary `innerUnitary L : torusInnerSubspace L ≃ₗᵢ[ℂ] innerSubspace L`,
   - Orthogonal splittings `ballSplitEquiv L` and `torusSplitEquiv L`,
   - Frequency lower bound `ballOmegaMinOp L ≤ ballOmegaOp` (`(1 - d_L / r_L) ω_ℳ ⊕ 0`) and
     compression upper bound `P_ℳ ω P_ℳ ≤ (1 + d_L / r_L) ω_ℳ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Classical

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### Section 1: Continuum Ball One-Photon Space, Conjugation, and Frequency Operator -/

section BallSpace

/-- Momentum ball `𝒦 = {k ∈ ℝ³ : |k| < π}` of working units (`Λ = π`). -/
abbrev BallRegion : Set Vec3 := Metric.ball (0 : Vec3) π

/-- Measure `volume.restrict BallRegion` on `ℝ³`. -/
abbrev ballMeasure : Measure Vec3 := volume.restrict BallRegion

/-- Continuum one-photon Hilbert space `𝔥 = L²(𝒦; ℂ³)` (Section 5.1). -/
abbrev BallPhotonSpace : Type := Lp Vec3C 2 ballMeasure

lemma measurableSet_ballRegion : MeasurableSet BallRegion :=
  Metric.isOpen_ball.measurableSet

lemma volume_ballRegion_lt_top : volume BallRegion < ⊤ :=
  measure_ball_lt_top

instance : IsFiniteMeasure ballMeasure :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_ballRegion_lt_top⟩

/-- Componentwise complex conjugation on `Vec3C = EuclideanSpace ℂ (Fin 3)` as an antilinear
isometry equivalence. -/
def ballConjVec3C : Vec3C ≃ₗᵢ⋆[ℂ] Vec3C where
  toFun v := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => conj (v j)
  invFun v := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => conj (v j)
  left_inv v := by ext j; simp
  right_inv v := by ext j; simp
  map_add' u v := by ext j; simp
  map_smul' c v := by ext j; simp
  norm_map' v := by
    have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => conj (v j))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖conj (v j)‖ ^ 2 = ‖v j‖ ^ 2
      rw [Complex.norm_conj]
    change ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => conj (v j)‖ = ‖v‖
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => conj (v j)), norm_nonneg v]

@[simp]
lemma ballConjVec3C_apply (v : Vec3C) (j : Fin 3) : ballConjVec3C v j = conj (v j) := rfl

lemma ballConjVec3C_ballConjVec3C (v : Vec3C) : ballConjVec3C (ballConjVec3C v) = v :=
  ballConjVec3C.left_inv v

/-- Negation `k ↦ -k` preserves `ballMeasure = volume.restrict BallRegion`. -/
lemma measurePreserving_neg_ballMeasure :
    MeasurePreserving (fun k : Vec3 => -k) ballMeasure ballMeasure := by
  have hmp : MeasurePreserving (fun k : Vec3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun k : Vec3 => -k) ⁻¹' BallRegion = BallRegion := by
    ext k; simp [BallRegion, Metric.mem_ball, dist_zero_right]
  refine ⟨continuous_neg.measurable, ?_⟩
  unfold ballMeasure
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map continuous_neg.measurable measurableSet_ballRegion, hmp.map_eq]

private lemma ballPhoton_norm_sq_eq (f : BallPhotonSpace) :
    ‖f‖ ^ 2 = ∫ k, ‖(f : Vec3 → Vec3C) k‖ ^ 2 ∂ballMeasure := by
  have hin := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
  have hcast : (RCLike.ofReal ‖f‖ : ℂ) ^ 2 = ((‖f‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [hcast] at hin
  have hc : (fun k => ⟪(f : Vec3 → Vec3C) k, (f : Vec3 → Vec3C) k⟫_ℂ) =
      fun k => ((‖(f : Vec3 → Vec3C) k‖ ^ 2 : ℝ) : ℂ) :=
    funext fun k => by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [hc, integral_complex_ofReal] at hin
  exact Complex.ofReal_injective hin

private lemma memLp_conjNeg (f : BallPhotonSpace) :
    MemLp (fun k : Vec3 => ballConjVec3C ((f : Vec3 → Vec3C) (-k))) 2 ballMeasure := by
  have hneg : MemLp (fun k : Vec3 => (f : Vec3 → Vec3C) (-k)) 2 ballMeasure :=
    (Lp.memLp f).comp_measurePreserving measurePreserving_neg_ballMeasure
  have haesm : AEStronglyMeasurable (fun k : Vec3 => ballConjVec3C ((f : Vec3 → Vec3C) (-k))) ballMeasure :=
    ballConjVec3C.continuous.comp_aestronglyMeasurable hneg.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
  have hint := (memLp_two_iff_integrable_sq_norm hneg.aestronglyMeasurable).1 hneg
  simpa only [ballConjVec3C.norm_map] using hint

/-- Underlying antilinear map `f ↦ (k ↦ conj (f (-k)))` on `BallPhotonSpace`. -/
def ballConjFun (f : BallPhotonSpace) : BallPhotonSpace :=
  (memLp_conjNeg f).toLp (fun k : Vec3 => ballConjVec3C ((f : Vec3 → Vec3C) (-k)))

lemma ballConjFun_coeFn (f : BallPhotonSpace) :
    (ballConjFun f : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => ballConjVec3C ((f : Vec3 → Vec3C) (-k)) :=
  (memLp_conjNeg f).coeFn_toLp

lemma ballConjFun_involutive (f : BallPhotonSpace) : ballConjFun (ballConjFun f) = f := by
  apply Lp.ext
  filter_upwards [ballConjFun_coeFn (ballConjFun f),
    measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (ballConjFun_coeFn f)] with k h1 h2
  rw [h1, h2, neg_neg, ballConjVec3C_ballConjVec3C]

lemma ballConjFun_norm (f : BallPhotonSpace) : ‖ballConjFun f‖ = ‖f‖ := by
  have hsq : ‖ballConjFun f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [ballPhoton_norm_sq_eq, ballPhoton_norm_sq_eq]
    have hcongr : (fun k => ‖(ballConjFun f : Vec3 → Vec3C) k‖ ^ 2) =ᵐ[ballMeasure]
        fun k => ‖(f : Vec3 → Vec3C) (-k)‖ ^ 2 := by
      filter_upwards [ballConjFun_coeFn f] with k hk
      rw [hk, ballConjVec3C.norm_map]
    rw [integral_congr_ae hcongr]
    exact measurePreserving_neg_ballMeasure.integral_comp (MeasurableEquiv.neg Vec3).measurableEmbedding
      (fun k => ‖(f : Vec3 → Vec3C) k‖ ^ 2)
  nlinarith [norm_nonneg (ballConjFun f), norm_nonneg f]

/-- Real structure conjugation `(J f)(k) = conj (f (-k))` on `BallPhotonSpace` (Section 5.1). -/
def ballConj : Conjugation BallPhotonSpace where
  toEquiv :=
    { toFun := ballConjFun
      invFun := ballConjFun
      left_inv := ballConjFun_involutive
      right_inv := ballConjFun_involutive
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [ballConjFun_coeFn (f + g),
          Lp.coeFn_add (ballConjFun f) (ballConjFun g),
          ballConjFun_coeFn f, ballConjFun_coeFn g,
          measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (Lp.coeFn_add f g)]
          with k h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [ballConjFun_coeFn (c • f),
          Lp.coeFn_smul (starRingEnd ℂ c) (ballConjFun f),
          ballConjFun_coeFn f,
          measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)]
          with k h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smulₛₗ]
      norm_map' := ballConjFun_norm }
  involutive := ballConjFun_involutive

lemma ballConj_coeFn (f : BallPhotonSpace) :
    (ballConj.toEquiv f : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => ballConjVec3C ((f : Vec3 → Vec3C) (-k)) :=
  ballConjFun_coeFn f

/-- Bounded multiplication operator `(m f)(k) = (φ k : ℂ) • f(k)` on `BallPhotonSpace`
for any bounded measurable real-valued multiplier `φ : Vec3 → ℝ`. -/
private lemma memLp_realMul {φ : Vec3 → ℝ} (hφ_m : AEStronglyMeasurable φ ballMeasure)
    {M : ℝ} (_hM : 0 ≤ M) (hφ_bd : ∀ᵐ k ∂ballMeasure, |φ k| ≤ M) (f : BallPhotonSpace) :
    MemLp (fun k : Vec3 => (φ k : ℂ) • (f : Vec3 → Vec3C) k) 2 ballMeasure := by
  have haesm : AEStronglyMeasurable (fun k : Vec3 => (φ k : ℂ) • (f : Vec3 → Vec3C) k) ballMeasure :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_m).smul (Lp.aestronglyMeasurable f)
  refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
  have hf_int := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  refine (hf_int.const_mul (M ^ 2)).mono' (haesm.norm.pow 2) ?_
  filter_upwards [hφ_bd] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg _)

/-- Bounded self-adjoint multiplication CLM `f ↦ (φ ·) • f` on `BallPhotonSpace`. -/
def ballMulCLM (φ : Vec3 → ℝ) (hφ_m : AEStronglyMeasurable φ ballMeasure)
    (M : ℝ) (hM : 0 ≤ M) (hφ_bd : ∀ᵐ k ∂ballMeasure, |φ k| ≤ M) :
    BallPhotonSpace →L[ℂ] BallPhotonSpace :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_realMul hφ_m hM hφ_bd f).toLp
        (fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_realMul hφ_m hM hφ_bd (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_realMul hφ_m hM hφ_bd f).toLp _)
            ((memLp_realMul hφ_m hM hφ_bd g).toLp _),
          (memLp_realMul hφ_m hM hφ_bd f).coeFn_toLp,
          (memLp_realMul hφ_m hM hφ_bd g).coeFn_toLp,
          Lp.coeFn_add f g] with k h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_realMul hφ_m hM hφ_bd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_realMul hφ_m hM hφ_bd f).toLp _),
          (memLp_realMul hφ_m hM hφ_bd f).coeFn_toLp,
          Lp.coeFn_smul c f] with k h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    M
    fun f => by
      have hsq : ‖(memLp_realMul hφ_m hM hφ_bd f).toLp
          (fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k)‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        rw [ballPhoton_norm_sq_eq, mul_pow, ballPhoton_norm_sq_eq, ← integral_const_mul]
        have hi1 := (memLp_two_iff_integrable_sq_norm
            (Lp.aestronglyMeasurable ((memLp_realMul hφ_m hM hφ_bd f).toLp
              (fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k)))).1
          (Lp.memLp ((memLp_realMul hφ_m hM hφ_bd f).toLp
            (fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k)))
        have hi2 := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).const_mul (M ^ 2)
        refine integral_mono_ae hi1 hi2 ?_
        filter_upwards [(memLp_realMul hφ_m hM hφ_bd f).coeFn_toLp, hφ_bd] with k hk hφk
        rw [hk, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hφk 2) (sq_nonneg _)
      change ‖(memLp_realMul hφ_m hM hφ_bd f).toLp (fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k)‖ ≤ M * ‖f‖
      nlinarith [norm_nonneg ((memLp_realMul hφ_m hM hφ_bd f).toLp (fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k)),
        mul_nonneg hM (norm_nonneg f)]

lemma ballMulCLM_coeFn {φ : Vec3 → ℝ} (hφ_m : AEStronglyMeasurable φ ballMeasure)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ᵐ k ∂ballMeasure, |φ k| ≤ M) (f : BallPhotonSpace) :
    (ballMulCLM φ hφ_m M hM hφ_bd f : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (φ k : ℂ) • (f : Vec3 → Vec3C) k :=
  (memLp_realMul hφ_m hM hφ_bd f).coeFn_toLp

lemma ballMulCLM_isSelfAdjoint {φ : Vec3 → ℝ} (hφ_m : AEStronglyMeasurable φ ballMeasure)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ᵐ k ∂ballMeasure, |φ k| ≤ M) :
    IsSelfAdjoint (ballMulCLM φ hφ_m M hM hφ_bd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪ballMulCLM φ hφ_m M hM hφ_bd f, g⟫_ℂ = ⟪f, ballMulCLM φ hφ_m M hM hφ_bd g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ballMulCLM_coeFn hφ_m hM hφ_bd f, ballMulCLM_coeFn hφ_m hM hφ_bd g] with k hf hg
  rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

lemma ballMulCLM_inner_re {φ : Vec3 → ℝ} (hφ_m : AEStronglyMeasurable φ ballMeasure)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ᵐ k ∂ballMeasure, |φ k| ≤ M) (f : BallPhotonSpace) :
    (⟪f, ballMulCLM φ hφ_m M hM hφ_bd f⟫_ℂ).re =
      ∫ k, φ k * ‖(f : Vec3 → Vec3C) k‖ ^ 2 ∂ballMeasure := by
  rw [L2.inner_def]
  have hcongr : (fun k => ⟪(f : Vec3 → Vec3C) k, (ballMulCLM φ hφ_m M hM hφ_bd f : Vec3 → Vec3C) k⟫_ℂ)
      =ᵐ[ballMeasure] fun k => ((φ k * ‖(f : Vec3 → Vec3C) k‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ballMulCLM_coeFn hφ_m hM hφ_bd f] with k hk
    rw [hk, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl
  rw [integral_congr_ae hcongr, integral_complex_ofReal, Complex.ofReal_re]

lemma ballMulCLM_inner_nonneg {φ : Vec3 → ℝ} (hφ_m : AEStronglyMeasurable φ ballMeasure)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bd : ∀ᵐ k ∂ballMeasure, |φ k| ≤ M)
    (hφ_nn : ∀ᵐ k ∂ballMeasure, 0 ≤ φ k) (f : BallPhotonSpace) :
    0 ≤ (⟪f, ballMulCLM φ hφ_m M hM hφ_bd f⟫_ℂ).re := by
  rw [ballMulCLM_inner_re]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hφ_nn] with k hk
  exact mul_nonneg hk (sq_nonneg _)

/-- Continuum one-photon frequency operator `(ω f)(k) = ‖k‖ f(k)` on `BallPhotonSpace`. -/
def ballOmegaCLM : BallPhotonSpace →L[ℂ] BallPhotonSpace :=
  ballMulCLM (fun k : Vec3 => ‖k‖) continuous_norm.aestronglyMeasurable π pi_pos.le (by
    filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hk.le)

lemma ballOmegaCLM_coeFn (f : BallPhotonSpace) :
    (ballOmegaCLM f : Vec3 → Vec3C) =ᵐ[ballMeasure] fun k => (‖k‖ : ℂ) • (f : Vec3 → Vec3C) k :=
  ballMulCLM_coeFn _ _ _ f

lemma ballOmegaCLM_isSelfAdjoint : IsSelfAdjoint ballOmegaCLM :=
  ballMulCLM_isSelfAdjoint _ _ _

lemma ballOmegaCLM_inner_re (f : BallPhotonSpace) :
    (⟪f, ballOmegaCLM f⟫_ℂ).re = ∫ k, ‖k‖ * ‖(f : Vec3 → Vec3C) k‖ ^ 2 ∂ballMeasure :=
  ballMulCLM_inner_re _ _ _ f

lemma ballOmegaCLM_inner_nonneg (f : BallPhotonSpace) :
    0 ≤ (⟪f, ballOmegaCLM f⟫_ℂ).re :=
  ballMulCLM_inner_nonneg _ _ _ (ae_of_all _ fun _ => norm_nonneg _) f

/-- Self-adjoint continuum frequency operator `ω` on `BallPhotonSpace`. -/
def ballOmegaOp : SelfAdjointOperator BallPhotonSpace :=
  SelfAdjointOperator.ofCLM ballOmegaCLM ballOmegaCLM_isSelfAdjoint

lemma ballOmegaOp_isSemiboundedBelow_zero : ballOmegaOp.toPMap.IsSemiboundedBelow 0 :=
  ⟨ballOmegaOp.isSymmetric, fun x => by rw [zero_mul]; exact ballOmegaCLM_inner_nonneg x.1⟩

/-- `ballConj` commutes with `ballOmegaCLM` since `‖-k‖ = ‖k‖`. -/
lemma ballOmegaCLM_ballConj (f : BallPhotonSpace) :
    ballOmegaCLM (ballConj.toEquiv f) = ballConj.toEquiv (ballOmegaCLM f) := by
  apply Lp.ext
  filter_upwards [ballOmegaCLM_coeFn (ballConj.toEquiv f), ballConj_coeFn f,
    ballConj_coeFn (ballOmegaCLM f),
    measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (ballOmegaCLM_coeFn f)]
    with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smulₛₗ, Complex.conj_ofReal, norm_neg]

lemma ballOmegaCLM_inner_conj_re (f : BallPhotonSpace) :
    (⟪ballConj.toEquiv f, ballOmegaCLM (ballConj.toEquiv f)⟫_ℂ).re = (⟪f, ballOmegaCLM f⟫_ℂ).re := by
  rw [ballOmegaCLM_ballConj, ballConj.inner_map_map,
    show ⟪ballOmegaCLM f, f⟫_ℂ = conj ⟪f, ballOmegaCLM f⟫_ℂ from (inner_conj_symm _ _).symm,
    Complex.conj_re]

/-- `ω^{-1/2}` Cauchy–Schwarz relative bound on `BallPhotonSpace`:
if `∫⁻_{k ∈ 𝒦} |k|⁻¹ ‖h(k)‖² dk ≤ C²`, then `‖⟪h, x⟫‖² ≤ C² ⟪x, ω x⟫.re` (and the same for `J h`). -/
theorem ballOmegaCLM_inner_sq_le_of_lintegral (h : BallPhotonSpace) {C : ℝ} (_hC : 0 ≤ C)
    (hl : ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ‖(h : Vec3 → Vec3C) k‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2)) :
    (∀ x : BallPhotonSpace, ‖⟪h, x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪x, ballOmegaCLM x⟫_ℂ).re) ∧
    (∀ x : BallPhotonSpace, ‖⟪ballConj.toEquiv h, x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪x, ballOmegaCLM x⟫_ℂ).re) := by
  have hmain : ∀ x : BallPhotonSpace, ‖⟪h, x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪x, ballOmegaCLM x⟫_ℂ).re := fun x => by
    have hzero_ae : ∀ᵐ k ∂ballMeasure, k ≠ 0 := by
      rw [ae_iff]
      have hsub : {k : Vec3 | ¬ k ≠ 0} = ({0} : Set Vec3) := by ext k; simp
      rw [hsub]
      have h0 : volume ({0} : Set Vec3) = 0 := measure_singleton 0
      exact (Measure.restrict_apply_eq_zero (measurableSet_singleton 0).nullMeasurableSet).2
        (measure_mono_null Set.inter_subset_left h0)
    let a : Vec3 → ℝ := fun k => √(‖k‖⁻¹) * ‖(h : Vec3 → Vec3C) k‖
    let b : Vec3 → ℝ := fun k => √‖k‖ * ‖(x : Vec3 → Vec3C) k‖
    have ha_meas : AEStronglyMeasurable a ballMeasure :=
      (continuous_norm.measurable.inv.sqrt.aestronglyMeasurable).mul (Lp.aestronglyMeasurable h).norm
    have hb_meas : AEStronglyMeasurable b ballMeasure :=
      (Real.continuous_sqrt.comp continuous_norm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable x).norm
    have ha_sq_eq : ∀ k : Vec3, (a k) ^ 2 = (‖k‖)⁻¹ * ‖(h : Vec3 → Vec3C) k‖ ^ 2 := fun k => by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hb_sq_eq : ∀ k : Vec3, (b k) ^ 2 = ‖k‖ * ‖(x : Vec3 → Vec3C) k‖ ^ 2 := fun k => by
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have ha_sq_int : Integrable (fun k => (a k) ^ 2) ballMeasure := by
      refine ⟨(ha_meas.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun k => sq_nonneg (a k))]
      simp_rw [ha_sq_eq]
      exact lt_of_le_of_lt hl ENNReal.ofReal_lt_top
    have ha_sq_le : ∫ k, (a k) ^ 2 ∂ballMeasure ≤ C ^ 2 := by
      have h1 : ENNReal.ofReal (∫ k, (a k) ^ 2 ∂ballMeasure) ≤ ENNReal.ofReal (C ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal ha_sq_int (ae_of_all _ fun k => sq_nonneg (a k))]
        simp_rw [ha_sq_eq]
        exact hl
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).1 h1
    have hb_sq_int : Integrable (fun k => (b k) ^ 2) ballMeasure := by
      have hx_int := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)
      refine (hx_int.const_mul π).mono' (hb_meas.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
      rw [Metric.mem_ball, dist_zero_right] at hk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hb_sq_eq]
      exact mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)
    have ha_lp : MemLp a 2 ballMeasure :=
      (memLp_two_iff_integrable_sq_norm ha_meas).2 (by simpa [Real.norm_eq_abs, sq_abs] using ha_sq_int)
    have hb_lp : MemLp b 2 ballMeasure :=
      (memLp_two_iff_integrable_sq_norm hb_meas).2 (by simpa [Real.norm_eq_abs, sq_abs] using hb_sq_int)
    have hab_int : Integrable (fun k => a k * b k) ballMeasure := ha_lp.integrable_mul hb_lp
    have hnorm_le : ‖⟪h, x⟫_ℂ‖ ≤ ∫ k, a k * b k ∂ballMeasure := by
      rw [L2.inner_def]
      calc ‖∫ k, ⟪(h : Vec3 → Vec3C) k, (x : Vec3 → Vec3C) k⟫_ℂ ∂ballMeasure‖
          ≤ ∫ k, ‖⟪(h : Vec3 → Vec3C) k, (x : Vec3 → Vec3C) k⟫_ℂ‖ ∂ballMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ k, a k * b k ∂ballMeasure := by
            have h1 : Integrable (fun k => ‖⟪(h : Vec3 → Vec3C) k, (x : Vec3 → Vec3C) k⟫_ℂ‖) ballMeasure :=
              (L2.integrable_inner (𝕜 := ℂ) h x).norm
            refine integral_mono_ae h1 hab_int ?_
            filter_upwards [hzero_ae] with k hk0
            have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
            have hcs := norm_inner_le_norm (𝕜 := ℂ) ((h : Vec3 → Vec3C) k) ((x : Vec3 → Vec3C) k)
            have hmul : a k * b k = ‖(h : Vec3 → Vec3C) k‖ * ‖(x : Vec3 → Vec3C) k‖ := by
              dsimp only [a, b]
              calc √(‖k‖⁻¹) * ‖(h : Vec3 → Vec3C) k‖ * (√‖k‖ * ‖(x : Vec3 → Vec3C) k‖)
                  = (√(‖k‖⁻¹) * √‖k‖) * (‖(h : Vec3 → Vec3C) k‖ * ‖(x : Vec3 → Vec3C) k‖) := by ring
                _ = 1 * (‖(h : Vec3 → Vec3C) k‖ * ‖(x : Vec3 → Vec3C) k‖) := by
                    rw [← Real.sqrt_mul (inv_nonneg.2 hkn.le), inv_mul_cancel₀ hkn.ne', Real.sqrt_one]
                _ = ‖(h : Vec3 → Vec3C) k‖ * ‖(x : Vec3 → Vec3C) k‖ := one_mul _
            exact hcs.trans_eq hmul.symm
    have hcs_ab : (∫ k, a k * b k ∂ballMeasure) ^ 2 ≤
        (∫ k, (a k) ^ 2 ∂ballMeasure) * (∫ k, (b k) ^ 2 ∂ballMeasure) := by
      have hin : ∫ k, a k * b k ∂ballMeasure = ⟪ha_lp.toLp a, hb_lp.toLp b⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ha_lp.coeFn_toLp, hb_lp.coeFn_toLp] with k ha hb
        rw [ha, hb, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
      have hna : ‖ha_lp.toLp a‖ ^ 2 = ∫ k, (a k) ^ 2 ∂ballMeasure := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ha_lp.coeFn_toLp] with k hk
        rw [hk, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hnb : ‖hb_lp.toLp b‖ ^ 2 = ∫ k, (b k) ^ 2 ∂ballMeasure := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hb_lp.coeFn_toLp] with k hk
        rw [hk, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hin, ← hna, ← hnb, ← mul_pow]
      have h1 : |⟪ha_lp.toLp a, hb_lp.toLp b⟫_ℝ| ≤ ‖ha_lp.toLp a‖ * ‖hb_lp.toLp b‖ :=
        abs_real_inner_le_norm _ _
      rw [← sq_abs (⟪ha_lp.toLp a, hb_lp.toLp b⟫_ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb_eq_omega : ∫ k, (b k) ^ 2 ∂ballMeasure = (⟪x, ballOmegaCLM x⟫_ℂ).re := by
      rw [ballOmegaCLM_inner_re]; simp_rw [hb_sq_eq]
    calc ‖⟪h, x⟫_ℂ‖ ^ 2
        ≤ (∫ k, a k * b k ∂ballMeasure) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∫ k, (a k) ^ 2 ∂ballMeasure) * (∫ k, (b k) ^ 2 ∂ballMeasure) := hcs_ab
      _ = (∫ k, (a k) ^ 2 ∂ballMeasure) * (⟪x, ballOmegaCLM x⟫_ℂ).re := by rw [hb_eq_omega]
      _ ≤ C ^ 2 * (⟪x, ballOmegaCLM x⟫_ℂ).re :=
          mul_le_mul_of_nonneg_right ha_sq_le (ballOmegaCLM_inner_nonneg x)
  refine ⟨hmain, fun x => ?_⟩
  have h1 : ‖⟪ballConj.toEquiv h, x⟫_ℂ‖ = ‖⟪h, ballConj.toEquiv x⟫_ℂ‖ := by
    rw [← inner_conj_symm h (ballConj.toEquiv x), Complex.norm_conj,
      ← ballConj.inner_map_map h (ballConj.toEquiv x), ballConj.involutive]
  rw [h1, ← ballOmegaCLM_inner_conj_re x]
  exact hmain (ballConj.toEquiv x)

end BallSpace

/-! ### Section 2: Form Factors, Inner-Cell Unitary Equivalence, and Frequency Bounds -/

section FormFactorsAndSplittings

/-- Measurability of `Pperp k j i` as a function of `k : Vec3`. -/
lemma measurable_Pperp (j i : Fin 3) : Measurable (fun k : Vec3 => Pperp k j i) := by
  unfold Pperp
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact measurable_const.sub
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable)).div
      (continuous_norm.measurable.pow_const 2))

lemma measurable_kPow (γ : Fin 3 → ℕ) : Measurable (fun k : Vec3 => kPow γ k) := by
  unfold kPow
  exact Finset.measurable_prod Finset.univ fun r _ =>
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r).measurable)).pow_const (γ r)

/-- Measurability of `k ↦ derivFormFactor γ x k i j`. -/
lemma measurable_derivFormFactor (γ : Fin 3 → ℕ) (x : Vec3) (i j : Fin 3) :
    Measurable (fun k : Vec3 => derivFormFactor γ x k i j) := by
  unfold derivFormFactor
  have hset : MeasurableSet {k : Vec3 | k = 0 ∨ π ≤ ‖k‖} :=
    (measurableSet_singleton 0).union (measurableSet_le measurable_const continuous_norm.measurable)
  refine Measurable.ite hset measurable_const ?_
  have h1 : Measurable (fun k : Vec3 =>
      (((√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((continuous_const.mul continuous_norm).measurable.sqrt.inv))
  have h2 : Measurable (fun k : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (continuous_id.inner continuous_const).measurable))
  exact ((h1.mul (measurable_kPow γ)).mul h2).mul
    (Complex.continuous_ofReal.measurable.comp (measurable_Pperp j i))

/-- Measurability of `k ↦ derivCellFactor L γ x k i j`. -/
lemma measurable_derivCellFactor (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i j : Fin 3) :
    Measurable (fun k : Vec3 => derivCellFactor L γ x k i j) := by
  unfold derivCellFactor
  exact Finset.measurable_sum (innerModes L) fun m _ =>
    Measurable.ite (measurableSet_freqCell L m) measurable_const measurable_const

lemma measurable_derivRemFactor (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i j : Fin 3) :
    Measurable (fun k : Vec3 => derivRemFactor L γ x k i j) :=
  (measurable_derivFormFactor γ x i j).sub (measurable_derivCellFactor L γ x i j)

/-- Pointwise bound on `∑ j, ‖derivFormFactor γ x k i j‖²` on `BallRegion \ {0}`. -/
lemma norm_sq_derivFormFactor_le {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2) (x k : Vec3) (i : Fin 3) :
    ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2 ≤
      3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹ := by
  have hpi := pi_pos
  rw [EuclideanSpace.norm_sq_eq]
  by_cases hcond : k = 0 ∨ π ≤ ‖k‖
  · have h0 : ∀ j : Fin 3, derivFormFactor γ x k i j = 0 := fun j => by
      unfold derivFormFactor; simp [hcond]
    simp only [WithLp.equiv_symm_apply, h0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    positivity
  · push Not at hcond
    have hkn : 0 < ‖k‖ := norm_pos_iff.2 hcond.1
    have hterm : ∀ j : Fin 3, ‖derivFormFactor γ x k i j‖ ^ 2 ≤ π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹ := fun j => by
      unfold derivFormFactor
      have hnc : ¬ (k = 0 ∨ π ≤ ‖k‖) := by push Not; exact hcond
      simp only [hnc, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have hexp : ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = (-(⟪k, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, mul_one, Real.norm_of_nonneg (by positivity)]
      have hkpow := norm_kPow_le hγ hcond.2.le
      have hpp : ‖Pperp k j i‖ ≤ 1 := by simpa [Real.norm_eq_abs] using abs_Pperp_le_one k j i
      have hprod : (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ * ‖kPow γ k‖ * ‖Pperp k j i‖ ≤
          (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ * π ^ 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkpow (by positivity)) hpp (norm_nonneg _) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      have heq : ((√(2 * π) ^ 3)⁻¹ * (√(2 * ‖k‖))⁻¹ * π ^ 2 * 1) ^ 2 =
          π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹ := by
        rw [mul_one, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by rfl,
          pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      exact hsq.trans_eq heq
    calc ∑ j : Fin 3, ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)) j‖ ^ 2
        ≤ ∑ _j : Fin 3, (π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹) := Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹ := by simp; ring

/-- Weighted `ω⁻¹` `lintegral` bound for `derivFormFactor`: finite and uniform in `x : Vec3`. -/
lemma lintegral_inv_norm_mul_derivFormFactor_le {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2)
    (x : Vec3) (i : Fin 3) :
    ∫⁻ k in BallRegion,
        ENNReal.ofReal ((‖k‖)⁻¹ * ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2)
      ≤ ENNReal.ofReal (2 * π ^ 3) := by
  have hpi := pi_pos
  have hpt : ∀ k ∈ BallRegion,
      ENNReal.ofReal ((‖k‖)⁻¹ * ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2) ≤
        ENNReal.ofReal (3 * π ^ 4 / (2 * (2 * π) ^ 3)) * ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := fun k _ => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := norm_sq_derivFormFactor_le hγ x k i
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg k))
    have heq : (‖k‖)⁻¹ * (3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹) =
        3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖ ^ 2)⁻¹ := by
      rw [sq, mul_inv]; ring
    exact hmul.trans_eq heq
  calc ∫⁻ k in BallRegion,
          ENNReal.ofReal ((‖k‖)⁻¹ * ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2)
      ≤ ∫⁻ k in BallRegion,
          ENNReal.ofReal (3 * π ^ 4 / (2 * (2 * π) ^ 3)) * ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) :=
        setLIntegral_mono' measurableSet_ballRegion hpt
    _ = ENNReal.ofReal (3 * π ^ 4 / (2 * (2 * π) ^ 3)) *
          ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (3 * π ^ 4 / (2 * (2 * π) ^ 3)) * ENNReal.ofReal (32 * π / 3 * π) := by
        gcongr
        exact lintegral_inv_norm_sq_ball_le hpi
    _ = ENNReal.ofReal (2 * π ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring

/-- `MemLp` of `k ↦ derivFormFactor γ x k i ·` in `BallPhotonSpace` for `multiDeg γ ≤ 2`. -/
lemma memLp_derivFormFactor {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2) (x : Vec3) (i : Fin 3) :
    MemLp (fun k : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x k i j)
      2 ballMeasure := by
  have hpi := pi_pos
  have hmeas : Measurable (fun k : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x k i j) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
      (Measurable.of_eval fun j => measurable_derivFormFactor γ x i j)
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  have hpt : ∀ k ∈ BallRegion,
      ENNReal.ofReal (‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2) ≤
        ENNReal.ofReal π *
          ENNReal.ofReal ((‖k‖)⁻¹ * ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2) := fun k hk => by
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [← ENNReal.ofReal_mul hpi.le]
    apply ENNReal.ofReal_le_ofReal
    by_cases hk0 : k = 0
    · have h0 : ∀ j : Fin 3, derivFormFactor γ x k i j = 0 := fun j => by
        unfold derivFormFactor; simp [hk0]
      simp [EuclideanSpace.norm_sq_eq, h0]
    · have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have h1 : (1 : ℝ) ≤ π * (‖k‖)⁻¹ := by rw [← div_eq_mul_inv, one_le_div hkn]; exact hk.le
      nlinarith [sq_nonneg ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖]
  calc ∫⁻ k in BallRegion,
          ENNReal.ofReal (‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2)
      ≤ ENNReal.ofReal π * ∫⁻ k in BallRegion,
          ENNReal.ofReal ((‖k‖)⁻¹ * ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivFormFactor γ x k i j)‖ ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_ballRegion hpt
    _ ≤ ENNReal.ofReal π * ENNReal.ofReal (2 * π ^ 3) := by
        gcongr
        exact lintegral_inv_norm_mul_derivFormFactor_le hγ x i
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `MemLp` of `k ↦ derivCellFactor L γ x k i ·` in `BallPhotonSpace` (bounded piecewise constant). -/
lemma memLp_derivCellFactor (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) :
    MemLp (fun k : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L γ x k i j)
      2 ballMeasure := by
  have hmeas : Measurable (fun k : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L γ x k i j) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
      (Measurable.of_eval fun j => measurable_derivCellFactor L γ x i j)
  let M : ℝ := ∑ m ∈ innerModes L, ∑ j : Fin 3, ‖derivFormFactor γ x (torusWavevec L m) i j‖
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun k => ?_)
  have hle : ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivCellFactor L γ x k i j)‖ ≤
      ∑ j : Fin 3, ‖derivCellFactor L γ x k i j‖ := by
    have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivCellFactor L γ x k i j)‖ ^ 2 ≤
        (∑ j : Fin 3, ‖derivCellFactor L γ x k i j‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hnonneg : ∀ j : Fin 3, 0 ≤ ‖derivCellFactor L γ x k i j‖ := fun _ => norm_nonneg _
      simp only [WithLp.equiv_symm_apply, Fin.sum_univ_three]
      nlinarith [hnonneg 0, hnonneg 1, hnonneg 2]
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun j => derivCellFactor L γ x k i j)),
      Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (derivCellFactor L γ x k i j))]
  refine hle.trans ?_
  calc ∑ j : Fin 3, ‖derivCellFactor L γ x k i j‖
      ≤ ∑ j : Fin 3, ∑ m ∈ innerModes L, ‖derivFormFactor γ x (torusWavevec L m) i j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold derivCellFactor
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        split_ifs <;> simp
    _ = M := Finset.sum_comm

/-- Continuum form-factor derivative vector `∂^γ_x f^i_x ∈ BallPhotonSpace`. -/
def contDerivVec {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2) (x : Vec3) (i : Fin 3) : BallPhotonSpace :=
  (memLp_derivFormFactor hγ x i).toLp
    (fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x k i j)

/-- Cell form-factor derivative vector `∂^γ_x h^i_x ∈ BallPhotonSpace`. -/
def cellDerivVec (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) : BallPhotonSpace :=
  (memLp_derivCellFactor L γ x i).toLp
    (fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L γ x k i j)

/-- Remainder form-factor derivative vector `∂^γ_x čf^i_x = ∂^γ_x f^i_x - ∂^γ_x h^i_x ∈ BallPhotonSpace`. -/
def remDerivVec (L : ℕ) {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2) (x : Vec3) (i : Fin 3) : BallPhotonSpace :=
  contDerivVec hγ x i - cellDerivVec L γ x i

lemma contDerivVec_coeFn {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2) (x : Vec3) (i : Fin 3) :
    (contDerivVec hγ x i : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x k i j :=
  (memLp_derivFormFactor hγ x i).coeFn_toLp

lemma cellDerivVec_coeFn (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) :
    (cellDerivVec L γ x i : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L γ x k i j :=
  (memLp_derivCellFactor L γ x i).coeFn_toLp

lemma remDerivVec_coeFn (L : ℕ) {γ : Fin 3 → ℕ} (hγ : multiDeg γ ≤ 2) (x : Vec3) (i : Fin 3) :
    (remDerivVec L hγ x i : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivRemFactor L γ x k i j := by
  filter_upwards [Lp.coeFn_sub (contDerivVec hγ x i) (cellDerivVec L γ x i),
    contDerivVec_coeFn hγ x i, cellDerivVec_coeFn L γ x i] with k h1 h2 h3
  unfold remDerivVec
  rw [h1, Pi.sub_apply, h2, h3]
  ext j; rfl

/-- Continuum field vector `f^i_x ∈ BallPhotonSpace` (`γ = 0`). -/
def contFieldVec (x : Vec3) (i : Fin 3) : BallPhotonSpace :=
  contDerivVec (γ := 0) (by simp [multiDeg]) x i

/-- Inner cell field vector `h^i_x ∈ BallPhotonSpace` (`γ = 0`). -/
def cellFieldVec (L : ℕ) (x : Vec3) (i : Fin 3) : BallPhotonSpace :=
  cellDerivVec L 0 x i

/-- Remainder field vector `čf^i_x = f^i_x - h^i_x ∈ BallPhotonSpace` (`γ = 0`). -/
def remFieldVec (L : ℕ) (x : Vec3) (i : Fin 3) : BallPhotonSpace :=
  remDerivVec L (γ := 0) (by simp [multiDeg]) x i

lemma contFieldVec_eq_cell_add_rem (L : ℕ) (x : Vec3) (i : Fin 3) :
    contFieldVec x i = cellFieldVec L x i + remFieldVec L x i := by
  unfold contFieldVec cellFieldVec remFieldVec remDerivVec; abel

private lemma derivFormFactor_zero_neg (x k : Vec3) (i j : Fin 3) :
    derivFormFactor 0 x (-k) i j = conj (derivFormFactor 0 x k i j) := by
  unfold derivFormFactor
  have hiff : (-k = 0 ∨ π ≤ ‖-k‖) ↔ (k = 0 ∨ π ≤ ‖k‖) := by simp
  by_cases h : k = 0 ∨ π ≤ ‖k‖
  · simp [h]
  · simp only [h, hiff.not.2 h, ↓reduceIte]
    have hkp : kPow 0 k = 1 := by simp [kPow]
    have hkp' : kPow 0 (-k) = 1 := by simp [kPow]
    have hPp : Pperp (-k) j i = Pperp k j i := by
      unfold Pperp
      by_cases hk : k = 0
      · subst hk; simp
      · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
        simp [hk, hnk]
    rw [hkp, hkp', hPp, norm_neg, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]
    have hexp_eq : -Complex.I * ((-⟪k, x⟫_ℝ : ℝ) : ℂ) = - -Complex.I * (⟪k, x⟫_ℝ : ℂ) := by
      push_cast; ring
    rw [hexp_eq]

lemma contFieldVec_isReal (x : Vec3) (i : Fin 3) : ballConj.IsReal (contFieldVec x i) := by
  change ballConj.toEquiv (contFieldVec x i) = contFieldVec x i
  apply Lp.ext
  filter_upwards [ballConj_coeFn (contFieldVec x i),
    measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (contDerivVec_coeFn _ x i),
    contDerivVec_coeFn _ x i] with k h1 h2 h3
  rw [h1]
  unfold contFieldVec
  rw [h2, h3]
  ext j
  change conj (derivFormFactor 0 x (-k) i j) = derivFormFactor 0 x k i j
  rw [derivFormFactor_zero_neg, starRingEnd_self_apply]

/-- Negation preserves `innerModes L`. -/
lemma neg_mem_innerModes {L : ℕ} (hL : 1 ≤ L) {m : Fin 3 → ℤ} (hm : m ∈ innerModes L) :
    -m ∈ innerModes L := by
  simp only [innerModes, Finset.mem_filter, Finset.mem_erase, mem_ballLatticeAll_iff_norm_lt_pi hL] at hm ⊢
  rw [torusWavevec_neg, norm_neg]
  exact ⟨⟨neg_ne_zero.2 hm.1.1, hm.1.2⟩, hm.2⟩

/-- Negation preserves `outerModes L`. -/
lemma neg_mem_outerModes {L : ℕ} (hL : 1 ≤ L) {m : Fin 3 → ℤ} (hm : m ∈ outerModes L) :
    -m ∈ outerModes L := by
  simp only [outerModes, Finset.mem_filter, Finset.mem_erase, mem_ballLatticeAll_iff_norm_lt_pi hL] at hm ⊢
  rw [torusWavevec_neg, norm_neg]
  exact ⟨⟨neg_ne_zero.2 hm.1.1, hm.1.2⟩, hm.2⟩

private lemma volume_coord_eq_zero (r : Fin 3) (c : ℝ) :
    volume {k : Vec3 | k r = c} = 0 := by
  have hpre : {k : Vec3 | k r = c} =
      WithLp.ofLp ⁻¹' (Set.univ.pi (Function.update (fun _ : Fin 3 => (Set.univ : Set ℝ)) r {c})) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j; by_cases hj : j = r <;> simp [hj, h]
    · intro h; simpa using h r
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun j => by by_cases hj : j = r <;> simp [hj]).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi (Function.update (fun _ : Fin 3 => (Set.univ : Set ℝ)) r {c})) = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

/-- Almost-everywhere negation of a frequency cell: `-k ∈ freqCell L (-m) ↔ k ∈ freqCell L m`
off the measure-zero boundary hyperplanes. -/
lemma ae_neg_mem_freqCell_iff (L : ℕ) (m : Fin 3 → ℤ) :
    ∀ᵐ k ∂volume, (-k ∈ freqCell L (-m) ↔ k ∈ freqCell L m) := by
  -- The exceptional set is contained in the finite union of 6 coordinate hyperplanes.
  let B : Set Vec3 := ⋃ r : Fin 3,
    ({k : Vec3 | k r = torusWavevec L m r - π / (L : ℝ)} ∪
     {k : Vec3 | k r = torusWavevec L m r + π / (L : ℝ)})
  have hB_null : volume B = 0 :=
    measure_iUnion_null fun r => measure_union_null (volume_coord_eq_zero r _) (volume_coord_eq_zero r _)
  filter_upwards [compl_mem_ae_iff.2 hB_null] with k hk
  have hne : ∀ r : Fin 3, k r ≠ torusWavevec L m r - π / (L : ℝ) ∧
      k r ≠ torusWavevec L m r + π / (L : ℝ) := fun r => by
    have h1 : k ∉ ({k : Vec3 | k r = torusWavevec L m r - π / (L : ℝ)} ∪
        {k : Vec3 | k r = torusWavevec L m r + π / (L : ℝ)}) := fun h => hk (Set.mem_iUnion.2 ⟨r, h⟩)
    exact ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
  simp only [freqCell, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
  refine forall_congr' fun r => ?_
  have hneg_w : torusWavevec L (-m) r = -(torusWavevec L m r) := by
    rw [torusWavevec_neg]; rfl
  have hneg_k : (-k) r = -(k r) := rfl
  change torusWavevec L (-m) r - π / (L : ℝ) ≤ (-k) r ∧ (-k) r < torusWavevec L (-m) r + π / (L : ℝ) ↔
    torusWavevec L m r - π / (L : ℝ) ≤ k r ∧ k r < torusWavevec L m r + π / (L : ℝ)
  rw [hneg_w, hneg_k]
  obtain ⟨hne1, hne2⟩ := hne r
  constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨?_, ?_⟩
  · linarith
  · exact lt_of_le_of_ne (by linarith) hne2
  · linarith
  · exact lt_of_le_of_ne (by linarith) (by intro heq; exact hne1 (by linarith))

lemma cellFieldVec_isReal {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    ballConj.IsReal (cellFieldVec L x i) := by
  change ballConj.toEquiv (cellFieldVec L x i) = cellFieldVec L x i
  have hcell_ae : ∀ᵐ k ∂ballMeasure, ∀ m ∈ innerModes L, (-k ∈ freqCell L (-m) ↔ k ∈ freqCell L m) := by
    have h1 : ∀ᵐ k ∂volume, ∀ m ∈ innerModes L, (-k ∈ freqCell L (-m) ↔ k ∈ freqCell L m) := by
      have hall : ∀ᵐ k ∂volume, ∀ m : {m // m ∈ innerModes L}, (-k ∈ freqCell L (-m.1) ↔ k ∈ freqCell L m.1) :=
        ae_all_iff.2 fun m => ae_neg_mem_freqCell_iff L m.1
      filter_upwards [hall] with k hk m hm
      exact hk ⟨m, hm⟩
    exact ae_restrict_of_ae h1
  apply Lp.ext
  filter_upwards [ballConj_coeFn (cellFieldVec L x i),
    measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (cellDerivVec_coeFn L 0 x i),
    cellDerivVec_coeFn L 0 x i, hcell_ae] with k h1 h2 h3 hcell
  rw [h1]
  unfold cellFieldVec
  rw [h2, h3]
  ext j
  change conj (derivCellFactor L 0 x (-k) i j) = derivCellFactor L 0 x k i j
  unfold derivCellFactor
  rw [map_sum]
  refine Finset.sum_bij (fun m _ => -m) (fun m hm => neg_mem_innerModes hL hm)
    (fun _ _ _ _ h => neg_inj.1 h)
    (fun m hm => ⟨-m, neg_mem_innerModes hL hm, neg_neg m⟩) ?_
  intro m hm
  have hiff : -k ∈ freqCell L m ↔ k ∈ freqCell L (-m) := by
    have h' := hcell (-m) (neg_mem_innerModes hL hm)
    rwa [neg_neg] at h'
  by_cases hk : -k ∈ freqCell L m
  · simp only [hk, hiff.1 hk, ↓reduceIte]
    rw [torusWavevec_neg, derivFormFactor_zero_neg]
  · simp only [hk, hiff.not.1 hk, ↓reduceIte, map_zero]

lemma remFieldVec_isReal {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    ballConj.IsReal (remFieldVec L x i) := by
  change ballConj.toEquiv (contFieldVec x i - cellFieldVec L x i) = contFieldVec x i - cellFieldVec L x i
  rw [map_sub, contFieldVec_isReal x i, cellFieldVec_isReal hL x i]

/-- Volume of each frequency cell `freqCell L m` equals `(2π / L)^3`. -/
lemma volume_freqCell {L : ℕ} (hL : 1 ≤ L) (m : Fin 3 → ℤ) :
    volume (freqCell L m) = ENNReal.ofReal ((2 * π / (L : ℝ)) ^ 3) := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold freqCell
  change volume (WithLp.ofLp ⁻¹'
    (Set.univ.pi fun i => Set.Ico (torusWavevec L m i - π / (L : ℝ)) (torusWavevec L m i + π / (L : ℝ)))) = _
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun i => Set.Ico (torusWavevec L m i - π / (L : ℝ)) (torusWavevec L m i + π / (L : ℝ))) = _
  rw [Measure.pi_pi]
  have hlen : ∀ i : Fin 3,
      volume (Set.Ico (torusWavevec L m i - π / (L : ℝ)) (torusWavevec L m i + π / (L : ℝ))) =
        ENNReal.ofReal (2 * π / (L : ℝ)) := fun i => by
    rw [Real.volume_Ico]; congr 1; ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Every inner cell `freqCell L m` (`m ∈ innerModes L`) is contained in `BallRegion` for `L ≥ 119`. -/
lemma freqCell_subset_ballRegion {L : ℕ} (hL : 119 ≤ L) {m : Fin 3 → ℤ} (hm : m ∈ innerModes L) :
    freqCell L m ⊆ BallRegion := fun k hk => by
  rw [Metric.mem_ball, dist_zero_right]
  exact (innerCell_norm_bounds hL hm hk).2.1

/-- Partition of `TorusModeIdx L` into inner modes `InnerModeIdx L` and outer modes `OuterModeIdx L`. -/
abbrev InnerModeIdx (L : ℕ) : Type := {p : TorusModeIdx L // p.1.1 ∈ innerModes L}
abbrev OuterModeIdx (L : ℕ) : Type := {p : TorusModeIdx L // p.1.1 ∈ outerModes L}

lemma torusModeIdx_mem_inner_or_outer {L : ℕ} (hL : 1 ≤ L) (p : TorusModeIdx L) :
    p.1.1 ∈ innerModes L ↔ p.1.1 ∉ outerModes L := by
  have hm : p.1.1 ∈ (ballLatticeAll L).erase 0 := by
    rw [← torusBallModes_eq_ballLatticeAll_erase hL]; exact p.1.2
  simp [innerModes, outerModes, hm]

/-- Normalized cell basis vector `v_{m, j} = (2π/L)^{-3/2} 1_{B_κ(m)} e_j ∈ BallPhotonSpace`. -/
private lemma memLp_innerCellVec {L : ℕ} (hL : 1 ≤ L) (p : InnerModeIdx L) :
    MemLp (fun k : Vec3 =>
        if k ∈ freqCell L p.1.1.1 then
          ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
        else 0) 2 ballMeasure := by
  have hmeas : Measurable (fun k : Vec3 =>
      if k ∈ freqCell L p.1.1.1 then
        ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
      else 0) :=
    Measurable.ite (measurableSet_freqCell L p.1.1.1) measurable_const measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable ((√((2 * π / (L : ℝ)) ^ 3))⁻¹) (ae_of_all _ fun k => ?_)
  split_ifs
  · have hsing_norm : ‖(EuclideanSpace.single p.1.2 (1 : ℂ) : Vec3C)‖ = 1 := by
      have hsq : ‖(EuclideanSpace.single p.1.2 (1 : ℂ) : Vec3C)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single p.1.2]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg (EuclideanSpace.single p.1.2 (1 : ℂ) : Vec3C)]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hsing_norm, mul_one]
  · rw [norm_zero]; positivity

def innerCellVec {L : ℕ} (hL : 1 ≤ L) (p : InnerModeIdx L) : BallPhotonSpace :=
  (memLp_innerCellVec hL p).toLp fun k : Vec3 =>
    if k ∈ freqCell L p.1.1.1 then
      ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
    else 0

lemma innerCellVec_coeFn {L : ℕ} (hL : 1 ≤ L) (p : InnerModeIdx L) :
    (innerCellVec hL p : Vec3 → Vec3C) =ᵐ[ballMeasure] fun k =>
      if k ∈ freqCell L p.1.1.1 then
        ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
      else 0 :=
  (memLp_innerCellVec hL p).coeFn_toLp

/-- Orthonormality of `{innerCellVec hL p : p ∈ InnerModeIdx L}` for `L ≥ 119`. -/
lemma orthonormal_innerCellVec {L : ℕ} (hL : 119 ≤ L) :
    Orthonormal ℂ (innerCellVec (by omega : 1 ≤ L)) := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by positivity
  rw [orthonormal_iff_ite]
  intro p q
  rw [L2.inner_def]
  have hcongr : (fun k => ⟪(innerCellVec (by omega : 1 ≤ L) p : Vec3 → Vec3C) k,
      (innerCellVec (by omega : 1 ≤ L) q : Vec3 → Vec3C) k⟫_ℂ) =ᵐ[ballMeasure]
      fun k => if k ∈ freqCell L p.1.1.1 ∩ freqCell L q.1.1.1 then
        ((((2 * π / (L : ℝ)) ^ 3)⁻¹ : ℝ) : ℂ) * (if p.1.2 = q.1.2 then 1 else 0)
      else 0 := by
    filter_upwards [innerCellVec_coeFn (by omega : 1 ≤ L) p, innerCellVec_coeFn (by omega : 1 ≤ L) q]
      with k hp hq
    rw [hp, hq]
    by_cases h1 : k ∈ freqCell L p.1.1.1
    · by_cases h2 : k ∈ freqCell L q.1.1.1
      · simp only [h1, h2, Set.mem_inter_iff, and_self, ↓reduceIte]
        rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
        have hsq : ((√((2 * π / (L : ℝ)) ^ 3) : ℂ)⁻¹) * ((√((2 * π / (L : ℝ)) ^ 3) : ℂ)⁻¹) =
            ((((2 * π / (L : ℝ)) ^ 3)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
        have hsing : ⟪EuclideanSpace.single p.1.2 (1 : ℂ), EuclideanSpace.single q.1.2 (1 : ℂ)⟫_ℂ =
            if p.1.2 = q.1.2 then 1 else 0 := by
          rw [PiLp.inner_apply]
          by_cases hj : p.1.2 = q.1.2
          · rw [hj]
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single q.1.2]
            · simp
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : r = p.1.2
            · subst hr; simp [Ne.symm hj]
            · simp [hr]
        rw [← mul_assoc, hsq, hsing]
      · simp only [h1, h2, Set.mem_inter_iff, and_false, ↓reduceIte, inner_zero_right]
    · simp only [h1, Set.mem_inter_iff, false_and, ↓reduceIte, inner_zero_left]
  rw [integral_congr_ae hcongr]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, Set.inter_self, mul_one]
    have heq : (fun k => if k ∈ freqCell L p.1.1.1 then ((((2 * π / (L : ℝ)) ^ 3)⁻¹ : ℝ) : ℂ) else 0) =
        (freqCell L p.1.1.1).indicator (fun _ => ((((2 * π / (L : ℝ)) ^ 3)⁻¹ : ℝ) : ℂ)) := by
      ext k; simp [Set.indicator]
    rw [heq, integral_indicator (measurableSet_freqCell L p.1.1.1), setIntegral_const]
    have hvol : ballMeasure.real (freqCell L p.1.1.1) = (2 * π / (L : ℝ)) ^ 3 := by
      unfold Measure.real ballMeasure
      rw [Measure.restrict_apply (measurableSet_freqCell L p.1.1.1),
        Set.inter_eq_left.2 (freqCell_subset_ballRegion hL p.2), volume_freqCell (by omega),
        ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  · simp only [hpq, ↓reduceIte]
    by_cases hm : p.1.1 = q.1.1
    · have hj : p.1.2 ≠ q.1.2 := fun h => hpq (Subtype.ext (Prod.ext hm h))
      simp [hj]
    · have hm_val : p.1.1.1 ≠ q.1.1.1 := fun h => hm (Subtype.ext h)
      have hdisj : freqCell L p.1.1.1 ∩ freqCell L q.1.1.1 = ∅ :=
        Set.disjoint_iff_inter_eq_empty.1 (pairwiseDisjoint_freqCell (by omega) hm_val)
      simp [hdisj]

/-- Negation involution on `InnerModeIdx L`. -/
def negInnerModeIdx {L : ℕ} (hL : 1 ≤ L) (p : InnerModeIdx L) : InnerModeIdx L :=
  ⟨(negTorusBallMode p.1.1, p.1.2), neg_mem_innerModes hL p.2⟩

/-- `ballConj` sends `innerCellVec hL p` to `innerCellVec hL (negInnerModeIdx hL p)`. -/
lemma ballConj_innerCellVec {L : ℕ} (hL : 1 ≤ L) (p : InnerModeIdx L) :
    ballConj.toEquiv (innerCellVec hL p) = innerCellVec hL (negInnerModeIdx hL p) := by
  apply Lp.ext
  filter_upwards [ballConj_coeFn (innerCellVec hL p),
    measurePreserving_neg_ballMeasure.quasiMeasurePreserving.ae (innerCellVec_coeFn hL p),
    innerCellVec_coeFn hL (negInnerModeIdx hL p),
    ae_restrict_of_ae (ae_neg_mem_freqCell_iff L (-p.1.1.1))] with k h1 h2 h3 hcell
  rw [h1, h2, h3]
  have hiff : -k ∈ freqCell L p.1.1.1 ↔ k ∈ freqCell L (-p.1.1.1) := by
    simpa [neg_neg] using hcell
  by_cases hk : -k ∈ freqCell L p.1.1.1
  · simp only [hk, hiff.1 hk, ↓reduceIte, negInnerModeIdx, negTorusBallMode_val]
    rw [map_smulₛₗ, map_inv₀, Complex.conj_ofReal]
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, ballConjVec3C_apply, PiLp.single_apply]
    split_ifs <;> simp
  · simp only [hk, hiff.not.1 hk, ↓reduceIte, negInnerModeIdx, negTorusBallMode_val, map_zero]

/-- Exact expansion of `cellDerivVec L γ x i` in the orthonormal cell basis `innerCellVec hL`:
`cellDerivVec L γ x i = ∑ p : InnerModeIdx L, derivTorusCoeff L γ x p.1.1.1 i p.1.2 • innerCellVec hL p`. -/
lemma cellDerivVec_eq_sum_innerCellVec {L : ℕ} (hL : 119 ≤ L) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) :
    cellDerivVec L γ x i =
      ∑ p : InnerModeIdx L, (derivTorusCoeff L γ x p.1.1.1 i p.1.2) • innerCellVec (by omega : 1 ≤ L) p := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by positivity
  have hsum_ae : ∀ S : Finset (InnerModeIdx L),
      ((∑ p ∈ S, (derivTorusCoeff L γ x p.1.1.1 i p.1.2) • innerCellVec (by omega : 1 ≤ L) p :
          BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[ballMeasure]
        fun k => ∑ p ∈ S, (derivTorusCoeff L γ x p.1.1.1 i p.1.2) •
          (if k ∈ freqCell L p.1.1.1 then
            ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
          else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero Vec3C 2 ballMeasure).trans (ae_of_all _ fun _ => rfl)
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((derivTorusCoeff L γ x a.1.1.1 i a.1.2) • innerCellVec (by omega : 1 ≤ L) a)
          (∑ p ∈ S, (derivTorusCoeff L γ x p.1.1.1 i p.1.2) • innerCellVec (by omega : 1 ≤ L) p),
        Lp.coeFn_smul (derivTorusCoeff L γ x a.1.1.1 i a.1.2) (innerCellVec (by omega : 1 ≤ L) a),
        innerCellVec_coeFn (by omega : 1 ≤ L) a, ih] with k h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert ha]
  apply Lp.ext
  filter_upwards [cellDerivVec_coeFn L γ x i, hsum_ae Finset.univ] with k h1 h2
  rw [h1, h2]
  ext j
  change derivCellFactor L γ x k i j =
    (∑ p : InnerModeIdx L, (derivTorusCoeff L γ x p.1.1.1 i p.1.2) •
      (if k ∈ freqCell L p.1.1.1 then
        ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
      else 0)) j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hcoeff_eq : ∀ m ∈ innerModes L,
      derivFormFactor γ x (torusWavevec L m) i j =
        derivTorusCoeff L γ x m i j * ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) := fun m hm => by
    have hm' := Finset.mem_erase.1 (Finset.mem_filter.1 hm).1
    have hκ_lt : ‖torusWavevec L m‖ < π := (mem_ballLatticeAll_iff_norm_lt_pi (by omega) m).1 hm'.2
    have hκ_ne : torusWavevec L m ≠ 0 := by
      intro h0
      have hpos : 0 < ‖torusWavevec L m‖ := by
        rw [norm_torusWavevec (by omega)]
        exact mul_pos (by positivity) (Real.sqrt_pos.2 (intSqNorm3_pos hm'.1))
      rw [h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
    unfold derivFormFactor derivTorusCoeff
    have hnc : ¬ (torusWavevec L m = 0 ∨ π ≤ ‖torusWavevec L m‖) := by push Not; exact ⟨hκ_ne, hκ_lt⟩
    simp only [hnc, ↓reduceIte]
    have hconst : (√(2 * π) ^ 3)⁻¹ = (√((L : ℝ) ^ 3))⁻¹ * (√((2 * π / (L : ℝ)) ^ 3))⁻¹ := by
      have hsq3 : √(2 * π) ^ 3 = √((2 * π) ^ 3) := by
        have h1 : (√(2 * π) ^ 3) ^ 2 = (√((2 * π) ^ 3)) ^ 2 := by
          rw [← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by rfl, pow_mul,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [pow_nonneg (Real.sqrt_nonneg (2 * π)) 3, Real.sqrt_nonneg ((2 * π) ^ 3)]
      rw [hsq3, ← mul_inv, ← Real.sqrt_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ hLr.ne']
    rw [hconst]; push_cast; ring
  unfold derivCellFactor
  have hbij : ∑ p : InnerModeIdx L,
        ((derivTorusCoeff L γ x p.1.1.1 i p.1.2) •
          (if k ∈ freqCell L p.1.1.1 then
            ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
          else 0)).ofLp j =
      ∑ m ∈ innerModes L, if k ∈ freqCell L m then
        derivTorusCoeff L γ x m i j * ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) else 0 := by
    let g : InnerModeIdx L → ℂ := fun p =>
      if p.1.2 = j then
        if k ∈ freqCell L p.1.1.1 then
          derivTorusCoeff L γ x p.1.1.1 i j * ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ)
        else 0
      else 0
    have hrew : ∑ p : InnerModeIdx L,
          ((derivTorusCoeff L γ x p.1.1.1 i p.1.2) •
            (if k ∈ freqCell L p.1.1.1 then
              ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
            else 0)).ofLp j = ∑ p : InnerModeIdx L, g p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [g]
      by_cases hk : k ∈ freqCell L p.1.1.1
      · simp only [hk, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hj : p.1.2 = j
        · rw [hj]; simp
        · simp [hj, Ne.symm hj]
      · simp [hk]
    rw [hrew]
    have hfilt : ∑ p : InnerModeIdx L, g p =
        ∑ p ∈ Finset.univ.filter (fun p : InnerModeIdx L => p.1.2 = j),
          (if k ∈ freqCell L p.1.1.1 then
            derivTorusCoeff L γ x p.1.1.1 i j * ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ)
          else 0) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun p _ => p.1.1.1) (fun p _ => p.2)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hj1 : p₁.1.2 = j := (Finset.mem_filter.1 hp₁).2
        have hj2 : p₂.1.2 = j := (Finset.mem_filter.1 hp₂).2
        exact Subtype.ext (Prod.ext (Subtype.ext heq) (hj1.trans hj2.symm)))
      (fun m hm => by
        have hm_ball : m ∈ torusBallModes L := by
          rw [torusBallModes_eq_ballLatticeAll_erase (by omega)]
          exact (Finset.mem_filter.1 hm).1
        exact ⟨⟨(⟨m, hm_ball⟩, j), hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases hk : k ∈ freqCell L m
  · simp only [hk, ↓reduceIte, hcoeff_eq m hm]
  · simp only [hk, ↓reduceIte]

/-- Inner mode subspace `𝔥_c = span { v_p : p ∈ InnerModeIdx L }` of `BallPhotonSpace`. -/
def innerSubspace {L : ℕ} (hL : 1 ≤ L) : Submodule ℂ BallPhotonSpace :=
  Submodule.span ℂ (Set.range (innerCellVec hL))

instance {L : ℕ} (hL : 1 ≤ L) : FiniteDimensional ℂ (innerSubspace hL) := by
  unfold innerSubspace
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance {L : ℕ} (hL : 1 ≤ L) : CompleteSpace (innerSubspace hL) :=
  FiniteDimensional.complete ℂ (innerSubspace hL)

instance {L : ℕ} (hL : 1 ≤ L) : CompleteSpace (innerSubspace hL)ᗮ :=
  (Submodule.isClosed_orthogonal (innerSubspace hL)).completeSpace_coe

/-- Inner and outer torus photon spaces `EuclideanSpace ℂ (InnerModeIdx L)` and
`EuclideanSpace ℂ (OuterModeIdx L)` (direct `EuclideanSpace` realization of the `ℳ ⊕ 𝒪` split). -/
abbrev TorusInnerSpace (L : ℕ) : Type := EuclideanSpace ℂ (InnerModeIdx L)
abbrev TorusOuterSpace (L : ℕ) : Type := EuclideanSpace ℂ (OuterModeIdx L)

/-- Negation involution on `OuterModeIdx L`. -/
def negOuterModeIdx {L : ℕ} (hL : 1 ≤ L) (p : OuterModeIdx L) : OuterModeIdx L :=
  ⟨(negTorusBallMode p.1.1, p.1.2), neg_mem_outerModes hL p.2⟩

lemma negInnerModeIdx_involutive {L : ℕ} (hL : 1 ≤ L) (p : InnerModeIdx L) :
    negInnerModeIdx hL (negInnerModeIdx hL p) = p :=
  Subtype.ext (Prod.ext (negTorusBallMode_neg p.1.1) rfl)

lemma negOuterModeIdx_involutive {L : ℕ} (hL : 1 ≤ L) (p : OuterModeIdx L) :
    negOuterModeIdx hL (negOuterModeIdx hL p) = p :=
  Subtype.ext (Prod.ext (negTorusBallMode_neg p.1.1) rfl)

/-- Restricted conjugation on any `J`-invariant closed subspace `M ≤ ℌ`. -/
def subConj {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (M : Submodule ℂ ℌ) (hM : ∀ x ∈ M, J.toEquiv x ∈ M) :
    Conjugation M where
  toEquiv :=
    { toFun := fun x => ⟨J.toEquiv x.1, hM x.1 x.2⟩
      invFun := fun x => ⟨J.toEquiv x.1, hM x.1 x.2⟩
      left_inv := fun x => Subtype.ext (J.involutive x.1)
      right_inv := fun x => Subtype.ext (J.involutive x.1)
      map_add' := fun x y => Subtype.ext (map_add J.toEquiv x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smulₛₗ J.toEquiv c x.1)
      norm_map' := fun x => J.toEquiv.norm_map x.1 }
  involutive := fun x => Subtype.ext (J.involutive x.1)

lemma subConj_orth_invariant {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (M : Submodule ℂ ℌ) (hM : ∀ x ∈ M, J.toEquiv x ∈ M) :
    ∀ x ∈ Mᗮ, J.toEquiv x ∈ Mᗮ := fun x hx y hy => by
  rw [← J.involutive y, J.inner_map_map]
  have h0 : ⟪J.toEquiv y, x⟫_ℂ = 0 := hx (J.toEquiv y) (hM y hy)
  rw [← inner_conj_symm, h0, map_zero]

lemma ballConj_innerSubspace_inv {L : ℕ} (hL : 1 ≤ L) :
    ∀ x ∈ innerSubspace hL, ballConj.toEquiv x ∈ innerSubspace hL := fun x hx => by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, rfl⟩
    rw [ballConj_innerCellVec hL p]
    exact Submodule.subset_span ⟨negInnerModeIdx hL p, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hu

/-- Conjugations on `innerSubspace`, `(innerSubspace)ᗮ`, `TorusInnerSpace`, `TorusOuterSpace`. -/
def innerBallConj {L : ℕ} (hL : 1 ≤ L) : Conjugation (innerSubspace hL) :=
  subConj ballConj (innerSubspace hL) (ballConj_innerSubspace_inv hL)

def perpBallConj {L : ℕ} (hL : 1 ≤ L) : Conjugation (innerSubspace hL)ᗮ :=
  subConj ballConj (innerSubspace hL)ᗮ (subConj_orth_invariant ballConj _ (ballConj_innerSubspace_inv hL))

def torusInnerConj {L : ℕ} (hL : 1 ≤ L) : Conjugation (TorusInnerSpace L) where
  toEquiv :=
    { toFun := fun v => (WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm fun p => conj (v (negInnerModeIdx hL p))
      invFun := fun v => (WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm fun p => conj (v (negInnerModeIdx hL p))
      left_inv := fun v => by ext p; simp [negInnerModeIdx_involutive hL]
      right_inv := fun v => by ext p; simp [negInnerModeIdx_involutive hL]
      map_add' := fun u v => by ext p; simp
      map_smul' := fun c v => by ext p; simp
      norm_map' := fun v => by
        have hsq : ‖(WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm (fun p => conj (v (negInnerModeIdx hL p)))‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_bij (fun p _ => negInnerModeIdx hL p) (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ h => by
              have h' := congrArg (negInnerModeIdx hL) h
              rwa [negInnerModeIdx_involutive hL, negInnerModeIdx_involutive hL] at h')
            (fun p _ => ⟨negInnerModeIdx hL p, Finset.mem_univ _, negInnerModeIdx_involutive hL p⟩) ?_
          intro p _
          change ‖conj (v (negInnerModeIdx hL p))‖ ^ 2 = ‖v (negInnerModeIdx hL p)‖ ^ 2
          rw [Complex.norm_conj]
        change ‖(WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm (fun p => conj (v (negInnerModeIdx hL p)))‖ = ‖v‖
        nlinarith [norm_nonneg ((WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm (fun p => conj (v (negInnerModeIdx hL p)))),
          norm_nonneg v] }
  involutive := fun v => by ext p; simp [negInnerModeIdx_involutive hL]

def torusOuterConj {L : ℕ} (hL : 1 ≤ L) : Conjugation (TorusOuterSpace L) where
  toEquiv :=
    { toFun := fun v => (WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm fun p => conj (v (negOuterModeIdx hL p))
      invFun := fun v => (WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm fun p => conj (v (negOuterModeIdx hL p))
      left_inv := fun v => by ext p; simp [negOuterModeIdx_involutive hL]
      right_inv := fun v => by ext p; simp [negOuterModeIdx_involutive hL]
      map_add' := fun u v => by ext p; simp
      map_smul' := fun c v => by ext p; simp
      norm_map' := fun v => by
        have hsq : ‖(WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm (fun p => conj (v (negOuterModeIdx hL p)))‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_bij (fun p _ => negOuterModeIdx hL p) (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ h => by
              have h' := congrArg (negOuterModeIdx hL) h
              rwa [negOuterModeIdx_involutive hL, negOuterModeIdx_involutive hL] at h')
            (fun p _ => ⟨negOuterModeIdx hL p, Finset.mem_univ _, negOuterModeIdx_involutive hL p⟩) ?_
          intro p _
          change ‖conj (v (negOuterModeIdx hL p))‖ ^ 2 = ‖v (negOuterModeIdx hL p)‖ ^ 2
          rw [Complex.norm_conj]
        change ‖(WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm (fun p => conj (v (negOuterModeIdx hL p)))‖ = ‖v‖
        nlinarith [norm_nonneg ((WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm (fun p => conj (v (negOuterModeIdx hL p)))),
          norm_nonneg v] }
  involutive := fun v => by ext p; simp [negOuterModeIdx_involutive hL]

private lemma orthogonalProjectionOnto_add_orthogonal {ℌ : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℂ ℌ] (M : Submodule ℂ ℌ) [M.HasOrthogonalProjection] (x : ℌ) :
    (M.orthogonalProjectionOnto x : ℌ) + (Mᗮ.orthogonalProjectionOnto x : ℌ) = x := by
  simp only [Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
    Submodule.starProjection_apply, add_sub_cancel]

/-- Orthogonal splitting `WithLp 2 (M × Mᗮ) ≃ₗᵢ[ℂ] ℌ` for any complete submodule `M ≤ ℌ`. -/
def submoduleOrthSplitEquiv {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (M : Submodule ℂ ℌ) [M.HasOrthogonalProjection] :
    WithLp 2 (M × Mᗮ) ≃ₗᵢ[ℂ] ℌ where
  toFun p := (p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)
  invFun x := WithLp.toLp 2 (M.orthogonalProjectionOnto x, Mᗮ.orthogonalProjectionOnto x)
  left_inv p := by
    apply WithLp.ofLp_injective
    ext1
    · change M.orthogonalProjectionOnto ((p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)) = p.ofLp.1
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p.ofLp.1,
        (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := M)).2 p.ofLp.2.2, add_zero]
    · change Mᗮ.orthogonalProjectionOnto ((p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)) = p.ofLp.2
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p.ofLp.2]
      have h1 : (p.ofLp.1 : ℌ) ∈ Mᗮᗮ := Submodule.le_orthogonal_orthogonal M p.ofLp.1.2
      rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Mᗮ)).2 h1, zero_add]
  right_inv x := orthogonalProjectionOnto_add_orthogonal M x
  map_add' p q := by
    change ((p.ofLp.1 + q.ofLp.1 : M) : ℌ) + ((p.ofLp.2 + q.ofLp.2 : Mᗮ) : ℌ) =
      ((p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)) + ((q.ofLp.1 : ℌ) + (q.ofLp.2 : ℌ))
    simp only [Submodule.coe_add]; abel
  map_smul' c p := by
    change ((c • p.ofLp.1 : M) : ℌ) + ((c • p.ofLp.2 : Mᗮ) : ℌ) =
      c • ((p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ))
    simp only [Submodule.coe_smul, smul_add]
  norm_map' p := by
    have hsq : ‖(p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)‖ ^ 2 = ‖p‖ ^ 2 := by
      have horth : ⟪(p.ofLp.1 : ℌ), (p.ofLp.2 : ℌ)⟫_ℂ = 0 := p.ofLp.2.2 _ p.ofLp.1.2
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    change ‖(p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)‖ = ‖p‖
    nlinarith [norm_nonneg ((p.ofLp.1 : ℌ) + (p.ofLp.2 : ℌ)), norm_nonneg p]

/-- Orthogonal splitting `WithLp 2 (innerSubspace hL × (innerSubspace hL)ᗮ) ≃ₗᵢ[ℂ] BallPhotonSpace`. -/
def ballSplitEquiv {L : ℕ} (hL : 1 ≤ L) :
    WithLp 2 (innerSubspace hL × (innerSubspace hL)ᗮ) ≃ₗᵢ[ℂ] BallPhotonSpace :=
  submoduleOrthSplitEquiv (innerSubspace hL)

private lemma mem_outerModes_of_not_inner {L : ℕ} (hL : 1 ≤ L) {q : TorusModeIdx L}
    (hq : q.1.1 ∉ innerModes L) : q.1.1 ∈ outerModes L := by
  by_contra hno; exact hq ((torusModeIdx_mem_inner_or_outer hL q).2 hno)

private def torusSplitFun {L : ℕ} (hL : 1 ≤ L)
    (p : WithLp 2 (TorusInnerSpace L × TorusOuterSpace L)) : TorusPhotonSpace L :=
  (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun q =>
    if hq : q.1.1 ∈ innerModes L then p.ofLp.1 ⟨q, hq⟩
    else p.ofLp.2 ⟨q, mem_outerModes_of_not_inner hL hq⟩

private lemma torusSplitFun_apply {L : ℕ} (hL : 1 ≤ L)
    (p : WithLp 2 (TorusInnerSpace L × TorusOuterSpace L)) (q : TorusModeIdx L) :
    torusSplitFun hL p q =
      if hq : q.1.1 ∈ innerModes L then p.ofLp.1 ⟨q, hq⟩
      else p.ofLp.2 ⟨q, mem_outerModes_of_not_inner hL hq⟩ := rfl

private lemma torusSplitFun_norm_sq {L : ℕ} (hL : 1 ≤ L)
    (p : WithLp 2 (TorusInnerSpace L × TorusOuterSpace L)) :
    ‖torusSplitFun hL p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : TorusModeIdx L => q.1.1 ∈ innerModes L)]
  congr 1
  · refine Finset.sum_bij (fun q hq => (⟨q, (Finset.mem_filter.1 hq).2⟩ : InnerModeIdx L))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun q _ => ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2⟩, rfl⟩) ?_
    intro q hq
    have hqin : q.1.1 ∈ innerModes L := (Finset.mem_filter.1 hq).2
    rw [torusSplitFun_apply, dite_eq_left hqin]; rfl
  · refine Finset.sum_bij (fun q hq => (⟨q, mem_outerModes_of_not_inner hL (Finset.mem_filter.1 hq).2⟩ : OuterModeIdx L))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun q _ => ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hi => (torusModeIdx_mem_inner_or_outer hL q.1).1 hi q.2⟩, rfl⟩) ?_
    intro q hq
    have hqni : q.1.1 ∉ innerModes L := (Finset.mem_filter.1 hq).2
    rw [torusSplitFun_apply, dite_eq_right hqni]; rfl

/-- Orthogonal splitting `WithLp 2 (TorusInnerSpace L × TorusOuterSpace L) ≃ₗᵢ[ℂ] TorusPhotonSpace L`. -/
def torusSplitEquiv {L : ℕ} (hL : 1 ≤ L) :
    WithLp 2 (TorusInnerSpace L × TorusOuterSpace L) ≃ₗᵢ[ℂ] TorusPhotonSpace L where
  toFun := torusSplitFun hL
  invFun v := WithLp.toLp 2
    ((WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm fun p => v p.1,
     (WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm fun p => v p.1)
  left_inv p := by
    apply WithLp.ofLp_injective
    ext1
    · ext q
      change torusSplitFun hL p q.1 = p.ofLp.1 q
      rw [torusSplitFun_apply, dite_eq_left q.2]
    · ext q
      have hni : q.1.1.1 ∉ innerModes L := fun hi => (torusModeIdx_mem_inner_or_outer hL q.1).1 hi q.2
      change torusSplitFun hL p q.1 = p.ofLp.2 q
      rw [torusSplitFun_apply, dite_eq_right hni]
  right_inv v := by
    ext q
    rw [torusSplitFun_apply]
    split_ifs <;> rfl
  map_add' p q := by
    ext r
    simp only [PiLp.add_apply, torusSplitFun_apply]
    split_ifs <;> rfl
  map_smul' c p := by
    ext r
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, torusSplitFun_apply]
    split_ifs <;> rfl
  norm_map' p := by
    change ‖torusSplitFun hL p‖ = ‖p‖
    have hsq := torusSplitFun_norm_sq hL p
    nlinarith [norm_nonneg (torusSplitFun hL p), norm_nonneg p]

/-- Orthonormal basis of `innerSubspace hL` indexed by `InnerModeIdx L`. -/
def innerBallBasis {L : ℕ} (hL : 119 ≤ L) :
    OrthonormalBasis (InnerModeIdx L) ℂ (innerSubspace (by omega : 1 ≤ L)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot
    (v := fun p : InnerModeIdx L => ⟨innerCellVec (by omega : 1 ≤ L) p, Submodule.subset_span ⟨p, rfl⟩⟩)
    (by
      rw [orthonormal_iff_ite]
      intro p q
      exact (orthonormal_iff_ite.1 (orthonormal_innerCellVec hL)) p q)
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hmem : (x : BallPhotonSpace) ∈ (innerSubspace (by omega : 1 ≤ L))ᗮ := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨p, rfl⟩
          exact hx ⟨innerCellVec (by omega : 1 ≤ L) p, Submodule.subset_span ⟨p, rfl⟩⟩
            (Submodule.subset_span ⟨p, rfl⟩)
        · exact inner_zero_left _
        · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
        · intro c u _ hu; rw [inner_smul_left, hu, mul_zero]
      exact Subtype.ext (inner_self_eq_zero.1 (hmem x.1 x.2)))

/-- `J`-intertwining unitary `innerUnitary hL : TorusInnerSpace L ≃ₗᵢ[ℂ] innerSubspace hL`
mapping `e_p ↦ v_p` (Section 5.3, `b ↔ a^L`). -/
def innerUnitary {L : ℕ} (hL : 119 ≤ L) :
    TorusInnerSpace L ≃ₗᵢ[ℂ] innerSubspace (by omega : 1 ≤ L) :=
  (innerBallBasis hL).repr.symm

lemma innerUnitary_apply_basis {L : ℕ} (hL : 119 ≤ L) (p : InnerModeIdx L) :
    (innerUnitary hL (EuclideanSpace.single p (1 : ℂ)) : BallPhotonSpace) =
      innerCellVec (by omega : 1 ≤ L) p := by
  have h2 : (innerBallBasis hL) p =
      ⟨innerCellVec (by omega : 1 ≤ L) p, Submodule.subset_span ⟨p, rfl⟩⟩ :=
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) p
  unfold innerUnitary
  rw [OrthonormalBasis.repr_symm_single, h2]

lemma innerUnitary_apply_val {L : ℕ} (hL : 119 ≤ L) (v : TorusInnerSpace L) :
    (innerUnitary hL v : BallPhotonSpace) =
      ∑ p : InnerModeIdx L, (v p) • innerCellVec (by omega : 1 ≤ L) p := by
  have hv : v = ∑ p : InnerModeIdx L, (v p) • EuclideanSpace.single p (1 : ℂ) := by
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single q]
    · simp
    · intro p _ hne; simp [hne.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hmap := congrArg (fun u : TorusInnerSpace L => (innerUnitary hL u : BallPhotonSpace)) hv
  rw [hmap, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, Submodule.coe_smul, innerUnitary_apply_basis hL p]

/-- `innerUnitary hL` intertwines `torusInnerConj` and `innerBallConj`. -/
lemma innerUnitary_conj {L : ℕ} (hL : 119 ≤ L) (v : TorusInnerSpace L) :
    (innerBallConj (by omega : 1 ≤ L)).toEquiv (innerUnitary hL v) =
      innerUnitary hL ((torusInnerConj (by omega : 1 ≤ L)).toEquiv v) := by
  apply Subtype.ext
  change ballConj.toEquiv (innerUnitary hL v : BallPhotonSpace) =
    (innerUnitary hL ((torusInnerConj (by omega : 1 ≤ L)).toEquiv v) : BallPhotonSpace)
  rw [innerUnitary_apply_val hL v, innerUnitary_apply_val hL, map_sum]
  refine Finset.sum_bij (fun p _ => negInnerModeIdx (by omega : 1 ≤ L) p)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      have h' := congrArg (negInnerModeIdx (by omega : 1 ≤ L)) h
      rwa [negInnerModeIdx_involutive, negInnerModeIdx_involutive] at h')
    (fun p _ => ⟨negInnerModeIdx (by omega : 1 ≤ L) p, Finset.mem_univ _,
      negInnerModeIdx_involutive (by omega : 1 ≤ L) p⟩) ?_
  intro p _
  rw [map_smulₛₗ, ballConj_innerCellVec (by omega : 1 ≤ L) p]
  congr 1
  change conj (v p) = conj (v (negInnerModeIdx (by omega : 1 ≤ L) (negInnerModeIdx (by omega : 1 ≤ L) p)))
  rw [negInnerModeIdx_involutive]

/-- Inner and outer torus field vectors `torusInnerFieldVec`, `torusOuterFieldVec`. -/
def torusInnerDerivVec (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) : TorusInnerSpace L :=
  (WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm fun p => derivTorusCoeff L γ x p.1.1.1 i p.1.2

def torusOuterDerivVec (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) : TorusOuterSpace L :=
  (WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm fun p => derivTorusCoeff L γ x p.1.1.1 i p.1.2

def torusInnerFieldVec (L : ℕ) (x : Vec3) (i : Fin 3) : TorusInnerSpace L :=
  torusInnerDerivVec L 0 x i

def torusOuterFieldVec (L : ℕ) (x : Vec3) (i : Fin 3) : TorusOuterSpace L :=
  torusOuterDerivVec L 0 x i

lemma torusSplitEquiv_fieldVec {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    torusSplitEquiv hL (WithLp.toLp 2 (torusInnerFieldVec L x i, torusOuterFieldVec L x i)) =
      torusFieldVec L x i := by
  ext p
  change (if hp : p.1.1 ∈ innerModes L then derivTorusCoeff L 0 x p.1.1 i p.2
    else derivTorusCoeff L 0 x p.1.1 i p.2) = derivTorusCoeff L 0 x p.1.1 i p.2
  split_ifs <;> rfl

lemma torusInnerFieldVec_isReal {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    (torusInnerConj hL).IsReal (torusInnerFieldVec L x i) := by
  ext p
  have hreal := torusFieldVec_isReal L x i
  have h1 := congrArg (fun v : TorusPhotonSpace L => v p.1) hreal
  simpa [torusConj_apply, torusFieldVec_apply, torusInnerConj, torusInnerFieldVec,
    torusInnerDerivVec, negInnerModeIdx] using h1

lemma torusOuterFieldVec_isReal {L : ℕ} (hL : 1 ≤ L) (x : Vec3) (i : Fin 3) :
    (torusOuterConj hL).IsReal (torusOuterFieldVec L x i) := by
  ext p
  have hreal := torusFieldVec_isReal L x i
  have h1 := congrArg (fun v : TorusPhotonSpace L => v p.1) hreal
  simpa [torusConj_apply, torusFieldVec_apply, torusOuterConj, torusOuterFieldVec,
    torusOuterDerivVec, negOuterModeIdx] using h1

/-- `innerUnitary hL` maps `torusInnerDerivVec L γ x i` exactly to `cellDerivVec L γ x i`. -/
lemma innerUnitary_torusInnerDerivVec {L : ℕ} (hL : 119 ≤ L) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) :
    (innerUnitary hL (torusInnerDerivVec L γ x i) : BallPhotonSpace) = cellDerivVec L γ x i := by
  rw [innerUnitary_apply_val hL, cellDerivVec_eq_sum_innerCellVec hL γ x i]
  rfl

/-- Restricted diagonal frequency operator `ω_ℳ` on `TorusInnerSpace L`. -/
def torusInnerFreqCLM {L : ℕ} (hL : 1 ≤ L) : TorusInnerSpace L →L[ℂ] TorusInnerSpace L :=
  LinearMap.mkContinuous
    { toFun := fun v => (WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm fun p =>
        (‖torusWavevec L p.1.1.1‖ : ℂ) * v p
      map_add' := fun u v => by ext p; simp only [WithLp.equiv_symm_apply, PiLp.add_apply]; ring
      map_smul' := fun c v => by ext p; simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    π
    fun v => by
      have hpi := pi_pos
      have hsq : ‖(WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm (fun p =>
          (‖torusWavevec L p.1.1.1‖ : ℂ) * v p)‖ ^ 2 ≤ (π * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        change ‖(‖torusWavevec L p.1.1.1‖ : ℂ) * v p‖ ^ 2 ≤ π ^ 2 * ‖v p‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
        have hlt : ‖torusWavevec L p.1.1.1‖ < π := by
          rw [torusWavevec_eq_torusLatticeWaveVec]; exact norm_torusLatticeWaveVec_lt_pi_of_ball hL p.1.1.2
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (sq_nonneg _)
      change ‖(WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm (fun p =>
          (‖torusWavevec L p.1.1.1‖ : ℂ) * v p)‖ ≤ π * ‖v‖
      nlinarith [norm_nonneg ((WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm (fun p =>
          (‖torusWavevec L p.1.1.1‖ : ℂ) * v p)), mul_nonneg hpi.le (norm_nonneg v)]

lemma torusInnerFreqCLM_isSelfAdjoint {L : ℕ} (hL : 1 ≤ L) :
    IsSelfAdjoint (torusInnerFreqCLM hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ⟪(‖torusWavevec L p.1.1.1‖ : ℂ) * u p, v p⟫_ℂ = ⟪u p, (‖torusWavevec L p.1.1.1‖ : ℂ) * v p⟫_ℂ
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

lemma torusInnerFreqCLM_inner_re {L : ℕ} (hL : 1 ≤ L) (v : TorusInnerSpace L) :
    (⟪v, torusInnerFreqCLM hL v⟫_ℂ).re =
      ∑ p : InnerModeIdx L, ‖torusWavevec L p.1.1.1‖ * ‖v p‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (⟪v p, (‖torusWavevec L p.1.1.1‖ : ℂ) * v p⟫_ℂ).re = _
  simp only [RCLike.inner_apply]
  have hmul : (‖torusWavevec L p.1.1.1‖ : ℂ) * v p * starRingEnd ℂ (v p) =
      ((‖torusWavevec L p.1.1.1‖ * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]

lemma torusInnerFreqCLM_inner_nonneg {L : ℕ} (hL : 1 ≤ L) (v : TorusInnerSpace L) :
    0 ≤ (⟪v, torusInnerFreqCLM hL v⟫_ℂ).re := by
  rw [torusInnerFreqCLM_inner_re hL v]
  exact Finset.sum_nonneg fun p _ => by positivity

def torusInnerFreqOp {L : ℕ} (hL : 1 ≤ L) : SelfAdjointOperator (TorusInnerSpace L) :=
  SelfAdjointOperator.ofCLM (torusInnerFreqCLM hL) (torusInnerFreqCLM_isSelfAdjoint hL)

lemma torusInnerFreqOp_isSemiboundedBelow_zero {L : ℕ} (hL : 1 ≤ L) :
    (torusInnerFreqOp hL).toPMap.IsSemiboundedBelow 0 :=
  ⟨(torusInnerFreqOp hL).isSymmetric, fun x => by
    rw [zero_mul]; exact torusInnerFreqCLM_inner_nonneg hL x.1⟩

/-- Block-left frequency operator `ω_ℳ ⊕ 0` on `TorusPhotonSpace L` (≤ `torusFreqCLM L`). -/
def torusBlockLeftFreqCLM {L : ℕ} (hL : 1 ≤ L) : TorusPhotonSpace L →L[ℂ] TorusPhotonSpace L :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        (WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0
      map_add' := fun u v => by ext p; simp only [WithLp.equiv_symm_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by ext p; simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    π
    fun v => by
      have hpi := pi_pos
      have hsq : ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
          if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0)‖ ^ 2 ≤
          (π * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        change ‖if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0‖ ^ 2 ≤ π ^ 2 * ‖v p‖ ^ 2
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
          have hlt : ‖torusWavevec L p.1.1‖ < π := by
            rw [torusWavevec_eq_torusLatticeWaveVec]; exact norm_torusLatticeWaveVec_lt_pi_of_ball hL p.1.2
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (sq_nonneg _)
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
      change ‖(WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
          if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0)‖ ≤ π * ‖v‖
      nlinarith [norm_nonneg ((WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm (fun p =>
          if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0)),
        mul_nonneg hpi.le (norm_nonneg v)]

lemma torusBlockLeftFreqCLM_isSelfAdjoint {L : ℕ} (hL : 1 ≤ L) :
    IsSelfAdjoint (torusBlockLeftFreqCLM hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ⟪if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * u p else 0, v p⟫_ℂ =
    ⟪u p, if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0⟫_ℂ
  split_ifs
  · simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  · simp

lemma torusBlockLeftFreqCLM_inner_nonneg {L : ℕ} (hL : 1 ≤ L) (v : TorusPhotonSpace L) :
    0 ≤ (⟪v, torusBlockLeftFreqCLM hL v⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  change 0 ≤ (⟪v p, if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0⟫_ℂ).re
  split_ifs
  · simp only [RCLike.inner_apply]
    have hmul : (‖torusWavevec L p.1.1‖ : ℂ) * v p * starRingEnd ℂ (v p) =
        ((‖torusWavevec L p.1.1‖ * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]; positivity
  · simp

lemma torusBlockLeftFreqCLM_le_torusFreqCLM {L : ℕ} (hL : 1 ≤ L) (v : TorusPhotonSpace L) :
    (⟪v, torusBlockLeftFreqCLM hL v⟫_ℂ).re ≤ (⟪v, torusFreqCLM L v⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  change (⟪v p, if p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * v p else 0⟫_ℂ).re ≤
    (⟪v p, (‖torusWavevec L p.1.1‖ : ℂ) * v p⟫_ℂ).re
  split_ifs
  · exact le_rfl
  · rw [inner_zero_right, Complex.zero_re]
    simp only [RCLike.inner_apply]
    have hmul : (‖torusWavevec L p.1.1‖ : ℂ) * v p * starRingEnd ℂ (v p) =
        ((‖torusWavevec L p.1.1‖ * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]; positivity

lemma torusBlockLeftFreqCLM_split {L : ℕ} (hL : 1 ≤ L)
    (x₁ : TorusInnerSpace L) (x₂ : TorusOuterSpace L) :
    torusBlockLeftFreqCLM hL (torusSplitEquiv hL (WithLp.toLp 2 (x₁, x₂))) =
      torusSplitEquiv hL (WithLp.toLp 2 (torusInnerFreqCLM hL x₁, 0)) := by
  ext p
  change (if p.1.1 ∈ innerModes L then
      (‖torusWavevec L p.1.1‖ : ℂ) * (if hp : p.1.1 ∈ innerModes L then x₁ ⟨p, hp⟩ else x₂ ⟨p, mem_outerModes_of_not_inner hL hp⟩)
    else 0) =
    if hp : p.1.1 ∈ innerModes L then (‖torusWavevec L p.1.1‖ : ℂ) * x₁ ⟨p, hp⟩ else 0
  by_cases hp : p.1.1 ∈ innerModes L
  · simp only [hp, ↓reduceIte, ↓reduceDIte]
  · simp only [hp, ↓reduceIte, ↓reduceDIte]

/-- Compression of `torusFreqCLM L` to `TorusInnerSpace L` equals `torusInnerFreqCLM hL`. -/
lemma torusFreqCLM_comp_inner {L : ℕ} (hL : 1 ≤ L) (x₁ y₁ : TorusInnerSpace L) :
    ⟪x₁, torusInnerFreqCLM hL y₁⟫_ℂ =
      ⟪torusSplitEquiv hL (WithLp.toLp 2 (x₁, 0)),
        torusFreqCLM L (torusSplitEquiv hL (WithLp.toLp 2 (y₁, 0)))⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : TorusModeIdx L => q.1.1 ∈ innerModes L)]
  have hzero : ∑ q ∈ Finset.univ.filter (fun q : TorusModeIdx L => ¬ q.1.1 ∈ innerModes L),
      ⟪(torusSplitEquiv hL (WithLp.toLp 2 (x₁, 0))) q,
        (torusFreqCLM L (torusSplitEquiv hL (WithLp.toLp 2 (y₁, 0)))) q⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqni : q.1.1 ∉ innerModes L := (Finset.mem_filter.1 hq).2
    change ⟪if h : q.1.1 ∈ innerModes L then x₁ ⟨q, h⟩ else (0 : TorusOuterSpace L) ⟨q, mem_outerModes_of_not_inner hL h⟩, _⟫_ℂ = 0
    simp only [hqni, ↓reduceDIte, PiLp.zero_apply, inner_zero_left]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun q hq => (⟨q, (Finset.mem_filter.1 hq).2⟩ : InnerModeIdx L))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun p _ => ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩, rfl⟩) ?_
  intro q hq
  have hqin : q.1.1 ∈ innerModes L := (Finset.mem_filter.1 hq).2
  change ⟪if h : q.1.1 ∈ innerModes L then x₁ ⟨q, h⟩ else _,
      (‖torusWavevec L q.1.1‖ : ℂ) * (if h : q.1.1 ∈ innerModes L then y₁ ⟨q, h⟩ else _)⟫_ℂ =
    ⟪x₁ ⟨q, hqin⟩, (‖torusWavevec L q.1.1‖ : ℂ) * y₁ ⟨q, hqin⟩⟫_ℂ
  simp only [hqin, ↓reduceDIte]

/-- Lower piecewise-constant frequency `ω_-(k) = ∑_{m ∈ ℳ} (1 - d_L / r_L) ‖κ(m)‖ 1_{B_κ(m)}(k)`
on `BallRegion` (Section 5.4 Step 1). -/
def ballOmegaMinFun (L : ℕ) (k : Vec3) : ℝ :=
  ∑ m ∈ innerModes L, if k ∈ freqCell L m then (1 - dL L / rL L) * ‖torusWavevec L m‖ else 0

lemma one_sub_dL_div_rL_pos {L : ℕ} (hL : 119 ≤ L) : 0 < 1 - dL L / rL L := by
  have h2d := two_mul_dL_le_rL hL
  have hr := rL_pos (by omega : 1 ≤ L)
  have hd := dL_pos (by omega : 1 ≤ L)
  rw [sub_pos, div_lt_one hr]
  linarith

lemma ballOmegaMinFun_nonneg {L : ℕ} (hL : 119 ≤ L) (k : Vec3) : 0 ≤ ballOmegaMinFun L k := by
  unfold ballOmegaMinFun
  refine Finset.sum_nonneg fun m _ => ?_
  split_ifs
  · exact mul_nonneg (one_sub_dL_div_rL_pos hL).le (norm_nonneg _)
  · exact le_rfl

lemma ballOmegaMinFun_le_norm {L : ℕ} (hL : 119 ≤ L) (k : Vec3) :
    ballOmegaMinFun L k ≤ ‖k‖ := by
  unfold ballOmegaMinFun
  by_cases hex : ∃ m ∈ innerModes L, k ∈ freqCell L m
  · rcases hex with ⟨m₀, hm₀, hk₀⟩
    rw [Finset.sum_eq_single m₀]
    · simp only [hk₀, ↓reduceIte]
      have hκ_ge : rL L ≤ ‖torusWavevec L m₀‖ := (Finset.mem_filter.1 hm₀).2.1
      have hdiff := norm_sub_le_dL_of_mem_freqCell (by omega) hk₀
      have htri : ‖torusWavevec L m₀‖ - dL L ≤ ‖k‖ := by
        have := norm_add_le k (torusWavevec L m₀ - k)
        rw [add_sub_cancel, norm_sub_rev] at this
        linarith
      have hr := rL_pos (by omega : 1 ≤ L)
      have hd := dL_pos (by omega : 1 ≤ L)
      have h1 : dL L ≤ dL L / rL L * ‖torusWavevec L m₀‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]; exact mul_le_mul_of_nonneg_left hκ_ge hd.le
      linarith
    · intro m _ hne
      have hnot : k ∉ freqCell L m := fun hm =>
        Set.disjoint_left.1 (pairwiseDisjoint_freqCell (by omega) hne) hm hk₀
      simp only [hnot, ↓reduceIte]
    · intro habs; exact absurd hm₀ habs
  · push Not at hex
    have h0 : ∑ m ∈ innerModes L, (if k ∈ freqCell L m then (1 - dL L / rL L) * ‖torusWavevec L m‖ else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by simp only [hex m hm, ↓reduceIte]
    rw [h0]; exact norm_nonneg k

private lemma measurable_ballOmegaMinFun (L : ℕ) : Measurable (ballOmegaMinFun L) := by
  unfold ballOmegaMinFun
  exact Finset.measurable_sum (innerModes L) fun m _ =>
    Measurable.ite (measurableSet_freqCell L m) measurable_const measurable_const

/-- Lower frequency multiplication operator `ω_-` on `BallPhotonSpace`. -/
def ballOmegaMinCLM {L : ℕ} (hL : 119 ≤ L) : BallPhotonSpace →L[ℂ] BallPhotonSpace :=
  ballMulCLM (ballOmegaMinFun L)
    (measurable_ballOmegaMinFun L).aestronglyMeasurable
    π pi_pos.le (by
      filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
      rw [Metric.mem_ball, dist_zero_right] at hk
      rw [abs_of_nonneg (ballOmegaMinFun_nonneg hL k)]
      exact (ballOmegaMinFun_le_norm hL k).trans hk.le)

lemma ballOmegaMinCLM_coeFn {L : ℕ} (hL : 119 ≤ L) (f : BallPhotonSpace) :
    (ballOmegaMinCLM hL f : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (ballOmegaMinFun L k : ℂ) • (f : Vec3 → Vec3C) k :=
  ballMulCLM_coeFn _ _ _ f

lemma ballOmegaMinCLM_inner_re {L : ℕ} (hL : 119 ≤ L) (f : BallPhotonSpace) :
    (⟪f, ballOmegaMinCLM hL f⟫_ℂ).re =
      ∫ k, ballOmegaMinFun L k * ‖(f : Vec3 → Vec3C) k‖ ^ 2 ∂ballMeasure :=
  ballMulCLM_inner_re _ _ _ f

lemma ballOmegaMinCLM_isSelfAdjoint {L : ℕ} (hL : 119 ≤ L) :
    IsSelfAdjoint (ballOmegaMinCLM hL) :=
  ballMulCLM_isSelfAdjoint _ _ _

lemma ballOmegaMinCLM_inner_nonneg {L : ℕ} (hL : 119 ≤ L) (f : BallPhotonSpace) :
    0 ≤ (⟪f, ballOmegaMinCLM hL f⟫_ℂ).re :=
  ballMulCLM_inner_nonneg _ _ _ (ae_of_all _ (ballOmegaMinFun_nonneg hL)) f

/-- Operator monotonicity `ω_- ≤ ω` on `BallPhotonSpace` (Section 5.4 Step 1). -/
lemma ballOmegaMinCLM_le_ballOmegaCLM {L : ℕ} (hL : 119 ≤ L) (f : BallPhotonSpace) :
    (⟪f, ballOmegaMinCLM hL f⟫_ℂ).re ≤ (⟪f, ballOmegaCLM f⟫_ℂ).re := by
  rw [ballOmegaMinCLM_inner_re, ballOmegaCLM_inner_re]
  have hi1 : Integrable (fun k => ballOmegaMinFun L k * ‖(f : Vec3 → Vec3C) k‖ ^ 2) ballMeasure := by
    have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    refine (hf.const_mul π).mono'
      ((measurable_ballOmegaMinFun L).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ballOmegaMinFun_nonneg hL k) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((ballOmegaMinFun_le_norm hL k).trans hk.le) (sq_nonneg _)
  have hi2 : Integrable (fun k => ‖k‖ * ‖(f : Vec3 → Vec3C) k‖ ^ 2) ballMeasure := by
    have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    refine (hf.const_mul π).mono'
      (continuous_norm.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)
  exact integral_mono hi1 hi2 fun k => mul_le_mul_of_nonneg_right (ballOmegaMinFun_le_norm hL k) (sq_nonneg _)

/-- Inner-product preservation for `innerUnitary hL` (via complex polarization from `norm_map`). -/
lemma innerUnitary_inner_map_map {L : ℕ} (hL : 119 ≤ L)
    (u v : TorusInnerSpace L) :
    ⟪innerUnitary hL u, innerUnitary hL v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  have h1 : ‖innerUnitary hL u + innerUnitary hL v‖ = ‖u + v‖ := by
    rw [← map_add, (innerUnitary hL).norm_map]
  have h2 : ‖innerUnitary hL u - innerUnitary hL v‖ = ‖u - v‖ := by
    rw [← map_sub, (innerUnitary hL).norm_map]
  have h3 : ‖innerUnitary hL u + Complex.I • innerUnitary hL v‖ = ‖u + Complex.I • v‖ := by
    rw [← map_smul, ← map_add, (innerUnitary hL).norm_map]
  have h4 : ‖innerUnitary hL u - Complex.I • innerUnitary hL v‖ = ‖u - Complex.I • v‖ := by
    rw [← map_smul, ← map_sub, (innerUnitary hL).norm_map]
  rw [RCLike.I_to_complex, h1, h2, h3, h4]

lemma innerUnitary_symm_inner_map_map {L : ℕ} (hL : 119 ≤ L)
    (u v : innerSubspace (by omega : 1 ≤ L)) :
    ⟪(innerUnitary hL).symm u, (innerUnitary hL).symm v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← innerUnitary_inner_map_map hL, (innerUnitary hL).apply_symm_apply,
    (innerUnitary hL).apply_symm_apply]

/-- Conjugated inner frequency operator `U_ℳ ω_ℳ U_ℳ⁻¹` on `innerSubspace hL`. -/
def innerBallFreqCLM {L : ℕ} (hL : 119 ≤ L) :
    innerSubspace (by omega : 1 ≤ L) →L[ℂ] innerSubspace (by omega : 1 ≤ L) :=
  ((innerUnitary hL).toLinearIsometry.toContinuousLinearMap.comp (torusInnerFreqCLM (by omega : 1 ≤ L))).comp
    (innerUnitary hL).symm.toLinearIsometry.toContinuousLinearMap

lemma innerBallFreqCLM_isSelfAdjoint {L : ℕ} (hL : 119 ≤ L) :
    IsSelfAdjoint (innerBallFreqCLM hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪innerUnitary hL (torusInnerFreqCLM (by omega : 1 ≤ L) ((innerUnitary hL).symm u)), v⟫_ℂ =
    ⟪u, innerUnitary hL (torusInnerFreqCLM (by omega : 1 ≤ L) ((innerUnitary hL).symm v))⟫_ℂ
  rw [← innerUnitary_symm_inner_map_map hL, (innerUnitary hL).symm_apply_apply]
  conv_rhs => rw [← innerUnitary_symm_inner_map_map hL, (innerUnitary hL).symm_apply_apply]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (torusInnerFreqCLM_isSelfAdjoint (by omega : 1 ≤ L))) _ _

lemma innerBallFreqCLM_inner_nonneg {L : ℕ} (hL : 119 ≤ L) (u : innerSubspace (by omega : 1 ≤ L)) :
    0 ≤ (⟪u, innerBallFreqCLM hL u⟫_ℂ).re := by
  change 0 ≤ (⟪u, innerUnitary hL (torusInnerFreqCLM (by omega : 1 ≤ L) ((innerUnitary hL).symm u))⟫_ℂ).re
  rw [← innerUnitary_symm_inner_map_map hL, (innerUnitary hL).symm_apply_apply]
  exact torusInnerFreqCLM_inner_nonneg (by omega : 1 ≤ L) ((innerUnitary hL).symm u)

/-- Scaled inner frequency `(1 - d_L / r_L) • innerBallFreqCLM hL` on `innerSubspace hL`. -/
def innerBallFreqMinCLM {L : ℕ} (hL : 119 ≤ L) :
    innerSubspace (by omega : 1 ≤ L) →L[ℂ] innerSubspace (by omega : 1 ≤ L) :=
  ((1 - dL L / rL L : ℝ) : ℂ) • innerBallFreqCLM hL

lemma innerBallFreqMinCLM_isSelfAdjoint {L : ℕ} (hL : 119 ≤ L) :
    IsSelfAdjoint (innerBallFreqMinCLM hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪(((1 - dL L / rL L : ℝ) : ℂ) • innerBallFreqCLM hL u : BallPhotonSpace), (v : BallPhotonSpace)⟫_ℂ =
    ⟪(u : BallPhotonSpace), (((1 - dL L / rL L : ℝ) : ℂ) • innerBallFreqCLM hL v : BallPhotonSpace)⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (innerBallFreqCLM_isSelfAdjoint hL)) u v

lemma innerBallFreqMinCLM_inner_nonneg {L : ℕ} (hL : 119 ≤ L) (u : innerSubspace (by omega : 1 ≤ L)) :
    0 ≤ (⟪u, innerBallFreqMinCLM hL u⟫_ℂ).re := by
  change 0 ≤ (⟪(u : BallPhotonSpace), (((1 - dL L / rL L : ℝ) : ℂ) • innerBallFreqCLM hL u : BallPhotonSpace)⟫_ℂ).re
  rw [inner_smul_right, Complex.re_ofReal_mul]
  exact mul_nonneg (one_sub_dL_div_rL_pos hL).le (innerBallFreqCLM_inner_nonneg hL u)

/-- Operator identity relating `ofCLM (innerBallFreqMinCLM hL)` to
`smulRealSelfAdjoint (1 - d_L / r_L) _ ((torusInnerFreqOp _).conjUnitary (innerUnitary hL))`. -/
lemma innerBallFreqMinOp_eq_smul_conj {L : ℕ} (hL : 119 ≤ L) :
    SelfAdjointOperator.ofCLM (innerBallFreqMinCLM hL) (innerBallFreqMinCLM_isSelfAdjoint hL) =
      smulRealSelfAdjoint (1 - dL L / rL L) (one_sub_dL_div_rL_pos hL)
        ((torusInnerFreqOp (by omega : 1 ≤ L)).conjUnitary (innerUnitary hL)) := by
  ext1
  refine LinearPMap.ext ?_ ?_
  · change ⊤ = Submodule.map (innerUnitary hL).toLinearMap (⊤ : Submodule ℂ _)
    symm
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact (innerUnitary hL).surjective
  · intro x hx hy
    change ((1 - dL L / rL L : ℝ) : ℂ) • innerUnitary hL (torusInnerFreqCLM (by omega : 1 ≤ L) ((innerUnitary hL).symm x)) =
      ((1 - dL L / rL L : ℝ) : ℂ) •
        ((torusInnerFreqOp (by omega : 1 ≤ L)).conjUnitary (innerUnitary hL)).toPMap ⟨x, hy⟩
    congr 1

/-- Action of `ballOmegaMinCLM hL` on each cell basis vector `innerCellVec`: exact eigenvalue
`(1 - d_L / r_L) ‖κ(m)‖`. -/
lemma ballOmegaMinCLM_innerCellVec {L : ℕ} (hL : 119 ≤ L) (p : InnerModeIdx L) :
    ballOmegaMinCLM hL (innerCellVec (by omega : 1 ≤ L) p) =
      (((1 - dL L / rL L) * ‖torusWavevec L p.1.1.1‖ : ℝ) : ℂ) • innerCellVec (by omega : 1 ≤ L) p := by
  apply Lp.ext
  filter_upwards [ballOmegaMinCLM_coeFn hL (innerCellVec (by omega : 1 ≤ L) p),
    Lp.coeFn_smul (((1 - dL L / rL L) * ‖torusWavevec L p.1.1.1‖ : ℝ) : ℂ) (innerCellVec (by omega : 1 ≤ L) p),
    innerCellVec_coeFn (by omega : 1 ≤ L) p] with k h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hk : k ∈ freqCell L p.1.1.1
  · simp only [hk, ↓reduceIte]
    have hval : ballOmegaMinFun L k = (1 - dL L / rL L) * ‖torusWavevec L p.1.1.1‖ := by
      unfold ballOmegaMinFun
      rw [Finset.sum_eq_single p.1.1.1]
      · simp only [hk, ↓reduceIte]
      · intro m _ hne
        have hnot : k ∉ freqCell L m := fun hm =>
          Set.disjoint_left.1 (pairwiseDisjoint_freqCell (by omega) hne) hm hk
        simp only [hnot, ↓reduceIte]
      · intro habs; exact absurd p.2 habs
    rw [hval]
  · simp only [hk, ↓reduceIte, smul_zero]

lemma ballOmegaMinCLM_on_innerSubspace {L : ℕ} (hL : 119 ≤ L)
    (x₁ : innerSubspace (by omega : 1 ≤ L)) :
    ballOmegaMinCLM hL (x₁ : BallPhotonSpace) = (innerBallFreqMinCLM hL x₁ : BallPhotonSpace) := by
  let v := (innerUnitary hL).symm x₁
  have hx₁ : x₁ = innerUnitary hL v := ((innerUnitary hL).apply_symm_apply x₁).symm
  rw [hx₁]
  have hR : (innerBallFreqMinCLM hL (innerUnitary hL v) : BallPhotonSpace) =
      ((1 - dL L / rL L : ℝ) : ℂ) • (innerUnitary hL (torusInnerFreqCLM (by omega : 1 ≤ L) v) : BallPhotonSpace) := by
    unfold innerBallFreqMinCLM innerBallFreqCLM
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply, Submodule.coe_smul]
  rw [hR, innerUnitary_apply_val hL v, innerUnitary_apply_val hL (torusInnerFreqCLM (by omega : 1 ≤ L) v),
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ballOmegaMinCLM_innerCellVec hL p, smul_smul, smul_smul]
  congr 1
  change v p * (((1 - dL L / rL L) * ‖torusWavevec L p.1.1.1‖ : ℝ) : ℂ) =
    ((1 - dL L / rL L : ℝ) : ℂ) * ((‖torusWavevec L p.1.1.1‖ : ℂ) * v p)
  push_cast; ring

/-- Block-left projected frequency operator `P ω_- P = innerBallFreqMinCLM hL ⊕ 0` on `BallPhotonSpace`
(satisfies `0 ≤ P ω_- P ≤ ω_- ≤ ω`, Section 5.4 Step 1). -/
def ballOmegaBlockMinCLM {L : ℕ} (hL : 119 ≤ L) : BallPhotonSpace →L[ℂ] BallPhotonSpace :=
  ((innerSubspace (by omega : 1 ≤ L)).subtypeL.comp (innerBallFreqMinCLM hL)).comp
    (innerSubspace (by omega : 1 ≤ L)).orthogonalProjectionOnto

lemma ballOmegaBlockMinCLM_split {L : ℕ} (hL : 119 ≤ L)
    (x₁ : innerSubspace (by omega : 1 ≤ L)) (x₂ : (innerSubspace (by omega : 1 ≤ L))ᗮ) :
    ballOmegaBlockMinCLM hL (ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (x₁, x₂))) =
      ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (innerBallFreqMinCLM hL x₁, 0)) := by
  unfold ballOmegaBlockMinCLM
  change (innerBallFreqMinCLM hL ((innerSubspace (by omega : 1 ≤ L)).orthogonalProjectionOnto
      ((x₁ : BallPhotonSpace) + (x₂ : BallPhotonSpace))) : BallPhotonSpace) =
    (innerBallFreqMinCLM hL x₁ : BallPhotonSpace) + 0
  rw [add_zero, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x₁,
    (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := innerSubspace (by omega : 1 ≤ L))).2 x₂.2,
    add_zero]

lemma ballOmegaBlockMinCLM_isSelfAdjoint {L : ℕ} (hL : 119 ≤ L) :
    IsSelfAdjoint (ballOmegaBlockMinCLM hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  set M := innerSubspace (by omega : 1 ≤ L)
  have hf : f = (M.orthogonalProjectionOnto f : BallPhotonSpace) + (Mᗮ.orthogonalProjectionOnto f : BallPhotonSpace) :=
    (orthogonalProjectionOnto_add_orthogonal M f).symm
  have hg : g = (M.orthogonalProjectionOnto g : BallPhotonSpace) + (Mᗮ.orthogonalProjectionOnto g : BallPhotonSpace) :=
    (orthogonalProjectionOnto_add_orthogonal M g).symm
  change ⟪(innerBallFreqMinCLM hL (M.orthogonalProjectionOnto f) : BallPhotonSpace), g⟫_ℂ =
    ⟪f, (innerBallFreqMinCLM hL (M.orthogonalProjectionOnto g) : BallPhotonSpace)⟫_ℂ
  conv_lhs => rw [hg]
  conv_rhs => rw [hf]
  rw [inner_add_right, inner_add_left,
    (Mᗮ.orthogonalProjectionOnto g).2 _ (innerBallFreqMinCLM hL (M.orthogonalProjectionOnto f)).2,
    show ⟪(Mᗮ.orthogonalProjectionOnto f : BallPhotonSpace),
      (innerBallFreqMinCLM hL (M.orthogonalProjectionOnto g) : BallPhotonSpace)⟫_ℂ = 0 from by
      rw [← inner_conj_symm,
        (Mᗮ.orthogonalProjectionOnto f).2 _ (innerBallFreqMinCLM hL (M.orthogonalProjectionOnto g)).2, map_zero],
    add_zero, add_zero]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (innerBallFreqMinCLM_isSelfAdjoint hL))
    (M.orthogonalProjectionOnto f) (M.orthogonalProjectionOnto g)

lemma ballOmegaBlockMinCLM_inner_nonneg {L : ℕ} (hL : 119 ≤ L) (f : BallPhotonSpace) :
    0 ≤ (⟪f, ballOmegaBlockMinCLM hL f⟫_ℂ).re := by
  set M := innerSubspace (by omega : 1 ≤ L)
  set x₁ : M := M.orthogonalProjectionOnto f
  set x₂ : Mᗮ := Mᗮ.orthogonalProjectionOnto f
  have hf : f = (x₁ : BallPhotonSpace) + (x₂ : BallPhotonSpace) :=
    (orthogonalProjectionOnto_add_orthogonal M f).symm
  have hinner : ⟪f, ballOmegaBlockMinCLM hL f⟫_ℂ =
      ⟪x₁, innerBallFreqMinCLM hL x₁⟫_ℂ := by
    change ⟪f, (innerBallFreqMinCLM hL x₁ : BallPhotonSpace)⟫_ℂ = _
    conv_lhs => rw [hf]
    rw [inner_add_left,
      show ⟪(x₂ : BallPhotonSpace),
        (innerBallFreqMinCLM hL x₁ : BallPhotonSpace)⟫_ℂ = 0 from by
        rw [← inner_conj_symm,
          x₂.2 _ (innerBallFreqMinCLM hL x₁).2, map_zero],
      add_zero]
    rfl
  rw [hinner]
  exact innerBallFreqMinCLM_inner_nonneg hL x₁

/-- Key operator inequality `0 ≤ ballOmegaBlockMinCLM hL ≤ ballOmegaCLM` on `BallPhotonSpace`
(Section 5.4 Step 1). -/
lemma ballOmegaBlockMinCLM_le_ballOmegaCLM {L : ℕ} (hL : 119 ≤ L) (f : BallPhotonSpace) :
    (⟪f, ballOmegaBlockMinCLM hL f⟫_ℂ).re ≤ (⟪f, ballOmegaCLM f⟫_ℂ).re := by
  set M := innerSubspace (by omega : 1 ≤ L)
  set x₁ : M := M.orthogonalProjectionOnto f
  set x₂ : Mᗮ := Mᗮ.orthogonalProjectionOnto f
  have hf : f = (x₁ : BallPhotonSpace) + (x₂ : BallPhotonSpace) :=
    (orthogonalProjectionOnto_add_orthogonal M f).symm
  have hblock : ⟪f, ballOmegaBlockMinCLM hL f⟫_ℂ = ⟪(x₁ : BallPhotonSpace), ballOmegaMinCLM hL (x₁ : BallPhotonSpace)⟫_ℂ := by
    change ⟪f, (innerBallFreqMinCLM hL x₁ : BallPhotonSpace)⟫_ℂ = _
    rw [ballOmegaMinCLM_on_innerSubspace hL x₁]
    conv_lhs => rw [hf]
    rw [inner_add_left,
      show ⟪(x₂ : BallPhotonSpace), (innerBallFreqMinCLM hL x₁ : BallPhotonSpace)⟫_ℂ = 0 from by
        rw [← inner_conj_symm, x₂.2 _ (innerBallFreqMinCLM hL x₁).2, map_zero],
      add_zero]
  have hmin_split : (⟪f, ballOmegaMinCLM hL f⟫_ℂ).re =
      (⟪(x₁ : BallPhotonSpace), ballOmegaMinCLM hL (x₁ : BallPhotonSpace)⟫_ℂ).re +
        (⟪(x₂ : BallPhotonSpace), ballOmegaMinCLM hL (x₂ : BallPhotonSpace)⟫_ℂ).re := by
    conv_lhs => rw [hf]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    have hcross1 : ⟪(x₂ : BallPhotonSpace), ballOmegaMinCLM hL (x₁ : BallPhotonSpace)⟫_ℂ = 0 := by
      rw [ballOmegaMinCLM_on_innerSubspace hL x₁, ← inner_conj_symm,
        x₂.2 _ (innerBallFreqMinCLM hL x₁).2, map_zero]
    have hcross2 : ⟪(x₁ : BallPhotonSpace), ballOmegaMinCLM hL (x₂ : BallPhotonSpace)⟫_ℂ = 0 := by
      have hsym : ⟪ballOmegaMinCLM hL (x₁ : BallPhotonSpace), (x₂ : BallPhotonSpace)⟫_ℂ =
          ⟪(x₁ : BallPhotonSpace), ballOmegaMinCLM hL (x₂ : BallPhotonSpace)⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (ballOmegaMinCLM_isSelfAdjoint hL)) x₁.1 x₂.1
      rw [← hsym, ← inner_conj_symm, hcross1, map_zero]
    rw [hcross1, hcross2, add_zero, zero_add, Complex.add_re]
  have h1 : (⟪f, ballOmegaBlockMinCLM hL f⟫_ℂ).re ≤ (⟪f, ballOmegaMinCLM hL f⟫_ℂ).re := by
    rw [hblock, hmin_split]
    linarith [ballOmegaMinCLM_inner_nonneg hL x₂.1]
  exact h1.trans (ballOmegaMinCLM_le_ballOmegaCLM hL f)

/-- Compression `P ω P` of `ballOmegaCLM` onto `innerSubspace hL` (for Theorem 5.1(b)). -/
def innerBallOmegaCompCLM {L : ℕ} (hL : 119 ≤ L) :
    innerSubspace (by omega : 1 ≤ L) →L[ℂ] innerSubspace (by omega : 1 ≤ L) :=
  ((innerSubspace (by omega : 1 ≤ L)).orthogonalProjectionOnto.comp ballOmegaCLM).comp
    (innerSubspace (by omega : 1 ≤ L)).subtypeL

lemma innerBallOmegaCompCLM_inner {L : ℕ} (hL : 119 ≤ L)
    (x₁ y₁ : innerSubspace (by omega : 1 ≤ L)) :
    ⟪x₁, innerBallOmegaCompCLM hL y₁⟫_ℂ =
      ⟪ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (x₁, 0)),
        ballOmegaCLM (ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (y₁, 0)))⟫_ℂ := by
  change ⟪(x₁ : BallPhotonSpace), ((innerSubspace (by omega : 1 ≤ L)).orthogonalProjectionOnto
      (ballOmegaCLM y₁.1) : BallPhotonSpace)⟫_ℂ =
    ⟪(x₁ : BallPhotonSpace) + 0, ballOmegaCLM ((y₁ : BallPhotonSpace) + 0)⟫_ℂ
  rw [add_zero, add_zero]
  have h0 : ⟪ballOmegaCLM y₁.1 -
      (innerSubspace (by omega : 1 ≤ L)).starProjection (ballOmegaCLM y₁.1),
      (x₁ : BallPhotonSpace)⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ x₁.2
  rw [inner_sub_left, sub_eq_zero] at h0
  have h0' := congrArg (starRingEnd ℂ) h0
  rw [inner_conj_symm, inner_conj_symm, Submodule.starProjection_apply] at h0'
  exact h0'.symm

lemma innerBallOmegaCompCLM_isSelfAdjoint {L : ℕ} (hL : 119 ≤ L) :
    IsSelfAdjoint (innerBallOmegaCompCLM hL) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪innerBallOmegaCompCLM hL u, v⟫_ℂ = ⟪u, innerBallOmegaCompCLM hL v⟫_ℂ
  rw [← inner_conj_symm, innerBallOmegaCompCLM_inner hL v u]
  have hsym : ⟪ballOmegaCLM (ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (v, 0))),
        ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (u, 0))⟫_ℂ =
      ⟪ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (v, 0)),
        ballOmegaCLM (ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (u, 0)))⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 ballOmegaCLM_isSelfAdjoint) _ _
  rw [← hsym, inner_conj_symm, ← innerBallOmegaCompCLM_inner hL u v]

lemma innerBallOmegaCompCLM_inner_nonneg {L : ℕ} (hL : 119 ≤ L)
    (x₁ : innerSubspace (by omega : 1 ≤ L)) :
    0 ≤ (⟪x₁, innerBallOmegaCompCLM hL x₁⟫_ℂ).re := by
  rw [innerBallOmegaCompCLM_inner hL x₁ x₁]
  exact ballOmegaCLM_inner_nonneg _

/-- Upper bound `P ω P ≤ (1 + d_L / r_L) • (U_ℳ ω_ℳ U_ℳ⁻¹)` on `innerSubspace hL`
(Section 5.4, proof of Theorem 5.1(b)). -/
lemma innerBallOmegaCompCLM_le_smul {L : ℕ} (hL : 119 ≤ L)
    (x₁ : innerSubspace (by omega : 1 ≤ L)) :
    (⟪x₁, innerBallOmegaCompCLM hL x₁⟫_ℂ).re ≤
      (1 + dL L / rL L) * (⟪x₁, innerBallFreqCLM hL x₁⟫_ℂ).re := by
  have hpi := pi_pos
  have hLr : (0 : ℝ) < (L : ℝ) := by positivity
  let v := (innerUnitary hL).symm x₁
  have hx₁ : x₁ = innerUnitary hL v := ((innerUnitary hL).apply_symm_apply x₁).symm
  rw [innerBallOmegaCompCLM_inner hL x₁ x₁]
  have hL_eq : ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (x₁, 0)) = (x₁ : BallPhotonSpace) := by
    change (x₁ : BallPhotonSpace) + 0 = (x₁ : BallPhotonSpace); rw [add_zero]
  rw [hL_eq, ballOmegaCLM_inner_re]
  -- Expand `(x₁ : BallPhotonSpace)` in `innerCellVec` to compare `‖k‖` with `(1 + d_L / r_L) ‖κ(m)‖`.
  have hR_eq : (⟪x₁, innerBallFreqCLM hL x₁⟫_ℂ).re =
      ∑ p : InnerModeIdx L, ‖torusWavevec L p.1.1.1‖ * ‖v p‖ ^ 2 := by
    rw [hx₁]
    change (⟪innerUnitary hL v, innerUnitary hL (torusInnerFreqCLM (by omega : 1 ≤ L) ((innerUnitary hL).symm (innerUnitary hL v)))⟫_ℂ).re = _
    rw [(innerUnitary hL).symm_apply_apply, innerUnitary_inner_map_map hL,
      torusInnerFreqCLM_inner_re (by omega : 1 ≤ L) v]
  rw [hR_eq]
  -- Pointwise norm-squared identity on `BallRegion`: `‖x₁(k)‖² = ∑_p |v p|² (2π/L)⁻³ 1_{freqCell p}(k)`.
  have hsum_ae : ∀ S : Finset (InnerModeIdx L),
      ((∑ p ∈ S, (v p) • innerCellVec (by omega : 1 ≤ L) p : BallPhotonSpace) : Vec3 → Vec3C) =ᵐ[ballMeasure]
        fun k => ∑ p ∈ S, (v p) •
          (if k ∈ freqCell L p.1.1.1 then
            ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
          else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero Vec3C 2 ballMeasure).trans (ae_of_all _ fun _ => rfl)
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((v a) • innerCellVec (by omega : 1 ≤ L) a)
          (∑ p ∈ S, (v p) • innerCellVec (by omega : 1 ≤ L) p),
        Lp.coeFn_smul (v a) (innerCellVec (by omega : 1 ≤ L) a),
        innerCellVec_coeFn (by omega : 1 ≤ L) a, ih] with k h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert ha]
  have hx₁_val : (x₁ : BallPhotonSpace) = ∑ p : InnerModeIdx L, (v p) • innerCellVec (by omega : 1 ≤ L) p := by
    rw [hx₁, innerUnitary_apply_val hL v]
  have hpt_bound : (fun k => ‖k‖ * ‖((x₁ : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) ≤ᵐ[ballMeasure]
      fun k => ∑ p : InnerModeIdx L,
        if k ∈ freqCell L p.1.1.1 then
          (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)
        else 0 := by
    have hcoe := hx₁_val ▸ hsum_ae Finset.univ
    filter_upwards [hcoe] with k hk
    rw [hk]
    have hnorm_sum : ‖∑ p : InnerModeIdx L, (v p) •
          (if k ∈ freqCell L p.1.1.1 then
            ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
          else 0)‖ ^ 2 =
        ∑ p : InnerModeIdx L, if k ∈ freqCell L p.1.1.1 then
          ((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2 else 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin 3,
          ‖(∑ p : InnerModeIdx L, (v p) •
            (if k ∈ freqCell L p.1.1.1 then
              ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
            else 0)) j‖ ^ 2 =
          ∑ p ∈ Finset.univ.filter (fun p : InnerModeIdx L => p.1.2 = j),
            if k ∈ freqCell L p.1.1.1 then ((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2 else 0 := fun j => by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        by_cases hex : ∃ p₀ : InnerModeIdx L, p₀.1.2 = j ∧ k ∈ freqCell L p₀.1.1.1
        · rcases hex with ⟨p₀, hp₀j, hk₀⟩
          have hL1 : ∑ p : InnerModeIdx L, ((v p) •
                (if k ∈ freqCell L p.1.1.1 then
                  ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
                else 0)).ofLp j = v p₀ * ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) := by
            rw [Finset.sum_eq_single p₀]
            · simp only [hk₀, ↓reduceIte, hp₀j, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
                mul_one]
            · intro p _ hne
              by_cases hkj : k ∈ freqCell L p.1.1.1
              · have hm_eq : p.1.1.1 = p₀.1.1.1 := by
                  by_contra hm_ne
                  exact Set.disjoint_left.1 (pairwiseDisjoint_freqCell (by omega) hm_ne) hkj hk₀
                have hj_ne : p.1.2 ≠ j := fun hj => hne (Subtype.ext (Prod.ext (Subtype.ext hm_eq) (hj.trans hp₀j.symm)))
                simp only [hkj, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
                  Ne.symm hj_ne, mul_zero]
              · simp [hkj]
            · intro habs; exact absurd (Finset.mem_univ p₀) habs
          have hR1 : ∑ p ∈ Finset.univ.filter (fun p : InnerModeIdx L => p.1.2 = j),
                (if k ∈ freqCell L p.1.1.1 then ((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2 else 0) =
              ((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p₀‖ ^ 2 := by
            rw [Finset.sum_eq_single p₀]
            · simp only [hk₀, ↓reduceIte]
            · intro p hp hne
              have hpj : p.1.2 = j := (Finset.mem_filter.1 hp).2
              have hm_ne : p.1.1.1 ≠ p₀.1.1.1 := fun hm =>
                hne (Subtype.ext (Prod.ext (Subtype.ext hm) (hpj.trans hp₀j.symm)))
              have hnot : k ∉ freqCell L p.1.1.1 := fun hk' =>
                Set.disjoint_left.1 (pairwiseDisjoint_freqCell (by omega) hm_ne) hk' hk₀
              simp only [hnot, ↓reduceIte]
            · intro habs; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ p₀, hp₀j⟩) habs
          rw [hL1, hR1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
            Real.sq_sqrt (by positivity), mul_comm]
        · push Not at hex
          have hL0 : ∑ p : InnerModeIdx L, ((v p) •
                (if k ∈ freqCell L p.1.1.1 then
                  ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single p.1.2 (1 : ℂ)
                else 0)).ofLp j = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            by_cases hpj : p.1.2 = j
            · simp [hex p hpj]
            · split_ifs <;> simp [Ne.symm hpj]
          have hR0 : ∑ p ∈ Finset.univ.filter (fun p : InnerModeIdx L => p.1.2 = j),
                (if k ∈ freqCell L p.1.1.1 then ((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            simp only [hex p (Finset.mem_filter.1 hp).2, ↓reduceIte]
          rw [hL0, hR0, norm_zero, zero_pow two_ne_zero]
      simp_rw [hcoord]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
    rw [hnorm_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hkp : k ∈ freqCell L p.1.1.1
    · simp only [hkp, ↓reduceIte]
      have hκ_ge : rL L ≤ ‖torusWavevec L p.1.1.1‖ := (Finset.mem_filter.1 p.2).2.1
      have hdiff := norm_sub_le_dL_of_mem_freqCell (by omega) hkp
      have htri : ‖k‖ ≤ ‖torusWavevec L p.1.1.1‖ + dL L := by
        have := norm_add_le (k - torusWavevec L p.1.1.1) (torusWavevec L p.1.1.1)
        rw [sub_add_cancel] at this; linarith
      have hr := rL_pos (by omega : 1 ≤ L)
      have hd := dL_pos (by omega : 1 ≤ L)
      have h1 : dL L ≤ dL L / rL L * ‖torusWavevec L p.1.1.1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]; exact mul_le_mul_of_nonneg_left hκ_ge hd.le
      have hle : ‖k‖ ≤ (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ := by linarith
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    · simp only [hkp, ↓reduceIte, mul_zero, le_rfl]
  have hi_lhs : Integrable (fun k => ‖k‖ * ‖((x₁ : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) ballMeasure := by
    have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x₁.1)).1 (Lp.memLp x₁.1)
    refine (hf.const_mul π).mono'
      (continuous_norm.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable x₁.1).norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)
  have hi_term : ∀ p : InnerModeIdx L,
      Integrable (fun k => if k ∈ freqCell L p.1.1.1 then
        (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)
      else 0) ballMeasure := fun p => by
    have heq : (fun k => if k ∈ freqCell L p.1.1.1 then
        (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)
      else 0) = (freqCell L p.1.1.1).indicator (fun _ =>
        (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)) := by
      ext k; simp [Set.indicator]
    rw [heq]
    exact (integrable_const _).indicator (measurableSet_freqCell L p.1.1.1)
  calc ∫ k, ‖k‖ * ‖((x₁ : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2 ∂ballMeasure
      ≤ ∫ k, ∑ p : InnerModeIdx L,
          (if k ∈ freqCell L p.1.1.1 then
            (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)
          else 0) ∂ballMeasure :=
        integral_mono_ae hi_lhs (integrable_finsetSum _ fun p _ => hi_term p) hpt_bound
    _ = ∑ p : InnerModeIdx L, ∫ k,
          (if k ∈ freqCell L p.1.1.1 then
            (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)
          else 0) ∂ballMeasure :=
        integral_finsetSum _ fun p _ => hi_term p
    _ = (1 + dL L / rL L) * ∑ p : InnerModeIdx L, ‖torusWavevec L p.1.1.1‖ * ‖v p‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have heq : (fun k => if k ∈ freqCell L p.1.1.1 then
            (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)
          else 0) = (freqCell L p.1.1.1).indicator (fun _ =>
            (1 + dL L / rL L) * ‖torusWavevec L p.1.1.1‖ * (((2 * π / (L : ℝ)) ^ 3)⁻¹ * ‖v p‖ ^ 2)) := by
          ext k; simp [Set.indicator]
        rw [heq, integral_indicator (measurableSet_freqCell L p.1.1.1), setIntegral_const, smul_eq_mul]
        have hvol : ballMeasure.real (freqCell L p.1.1.1) = (2 * π / (L : ℝ)) ^ 3 := by
          unfold Measure.real ballMeasure
          rw [Measure.restrict_apply (measurableSet_freqCell L p.1.1.1),
            Set.inter_eq_left.2 (freqCell_subset_ballRegion hL p.2), volume_freqCell (by omega),
            ENNReal.toReal_ofReal (by positivity)]
        rw [hvol]
        have hne : (2 * π / (L : ℝ)) ^ 3 ≠ 0 := by positivity
        field_simp [hne]

end FormFactorsAndSplittings

/-! ### Section 3: Abstract `SmoothFieldFamily` & Universal Continuous Q-Space Realization -/

section SmoothFieldFramework

/-- Continuous real vector fields `C(𝒞_e, ℝ³)` on the closed centered cube `closedCenteredCube n_e`. -/
abbrev FieldContSpace (n_e : ℝ) : Type := C(closedCenteredCube n_e, Vec3)

/-- Componentwise real-part bounded `ℝ`-linear map `Vec3C →L[ℝ] Vec3` of norm `≤ 1`. -/
def reVec3C : Vec3C →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 => (v i).re
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c v => by ext i; simp }
    1
    fun v => by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 fun i : Fin 3 => (v i).re : Vec3)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        change |(v i).re| ^ 2 ≤ ‖v i‖ ^ 2
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (v i)) 2
      change ‖(WithLp.toLp 2 fun i : Fin 3 => (v i).re : Vec3)‖ ≤ ‖v‖
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin 3 => (v i).re : Vec3), norm_nonneg v]

@[simp]
lemma reVec3C_apply (v : Vec3C) (i : Fin 3) : reVec3C v i = (v i).re := rfl

lemma norm_reVec3C_le (v : Vec3C) : ‖reVec3C v‖ ≤ ‖v‖ := by
  simpa using (reVec3C.le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound reVec3C zero_le_one fun w => by
      rw [one_mul]
      have hsq : ‖reVec3C w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        change |(w i).re| ^ 2 ≤ ‖w i‖ ^ 2
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (w i)) 2
      nlinarith [norm_nonneg (reVec3C w), norm_nonneg w])
    (norm_nonneg v))

/-- Componentwise real-part bounded `ℝ`-linear map `C(𝒞_e, ℂ³) →L[ℝ] C(𝒞_e, ℝ³)` of norm `≤ 1`. -/
def reContMap (n_e : ℝ) : C(closedCenteredCube n_e, Vec3C) →L[ℝ] FieldContSpace n_e :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => reVec3C (f x), reVec3C.continuous.comp f.continuous⟩
      map_add' := fun f g => by ext x i; simp
      map_smul' := fun c f => by ext x i; simp }
    1
    fun f => by
      rw [one_mul]
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact (norm_reVec3C_le (f x)).trans (ContinuousMap.norm_coe_le_norm f x)

@[simp]
lemma reContMap_apply (n_e : ℝ) (f : C(closedCenteredCube n_e, Vec3C))
    (x : closedCenteredCube n_e) (i : Fin 3) :
    (reContMap n_e f x) i = (f x i).re := rfl

lemma norm_reContMap_le (n_e : ℝ) (f : C(closedCenteredCube n_e, Vec3C)) :
    ‖reContMap n_e f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  exact (norm_reVec3C_le (f x)).trans (ContinuousMap.norm_coe_le_norm f x)

/-- Real-valued bounded Sobolev embedding `SobolevL2 →L[ℝ] FieldContSpace n_e`. -/
def sobolevRealEmbed (n_e : ℝ) (hn : 0 < n_e) : SobolevL2 →L[ℝ] FieldContSpace n_e :=
  (reContMap n_e).comp ((sobolevEmbed n_e hn).restrictScalars ℝ)

@[simp]
lemma sobolevRealEmbed_apply (n_e : ℝ) (hn : 0 < n_e) (a : SobolevL2)
    (x : closedCenteredCube n_e) (i : Fin 3) :
    (sobolevRealEmbed n_e hn a x) i = (sobolevEmbed n_e hn a x i).re := rfl

lemma sobolevRealEmbed_ofReal_smul (n_e : ℝ) (hn : 0 < n_e) (r : ℝ) (a : SobolevL2) :
    sobolevRealEmbed n_e hn ((r : ℂ) • a) = r • sobolevRealEmbed n_e hn a := by
  ext x i
  change (sobolevEmbed n_e hn ((r : ℂ) • a) x i).re = r * (sobolevEmbed n_e hn a x i).re
  rw [map_smul]
  change ((r : ℂ) * (sobolevEmbed n_e hn a x i)).re = _
  simp

lemma norm_sobolevRealEmbed_sq_le {n_e : ℝ} (hn : 0 < n_e) (a : SobolevL2) :
    ‖sobolevRealEmbed n_e hn a‖ ^ 2 ≤ sobolevWeightSum (n_e + 2) * ‖a‖ ^ 2 := by
  have h1 : ‖sobolevRealEmbed n_e hn a‖ ≤ ‖sobolevEmbed n_e hn a‖ :=
    norm_reContMap_le n_e (sobolevEmbed n_e hn a)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (norm_sobolevEmbed_sq_le hn a)

/-- Coordinate evaluation functional `a ↦ a p` on `SobolevL2` (`‖a p‖ ≤ ‖a‖`). -/
def sobolevEvalCoord (p : SobolevIdx) : SobolevL2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => a p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun a => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) a p

@[simp]
lemma sobolevEvalCoord_apply (p : SobolevIdx) (a : SobolevL2) :
    sobolevEvalCoord p a = a p := rfl

/-- Point-and-component evaluation functional `f ↦ (f x) i` on `C(𝒞_e, ℂ³)`. -/
def contEvalCoord (n_e : ℝ) (x : closedCenteredCube n_e) (i : Fin 3) :
    C(closedCenteredCube n_e, Vec3C) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (f x) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun f => by
      rw [one_mul]
      exact (PiLp.norm_apply_le (f x) i).trans (ContinuousMap.norm_coe_le_norm f x)

@[simp]
lemma contEvalCoord_apply (n_e : ℝ) (x : closedCenteredCube n_e) (i : Fin 3)
    (f : C(closedCenteredCube n_e, Vec3C)) :
    contEvalCoord n_e x i f = (f x) i := rfl

/-- Square-summable Hilbert family `c : SobolevIdx → ℌ` induces an `ℓ²` sequence `p ↦ ⟪u, c p⟫_ℂ`. -/
lemma memℓp_inner_coeff {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    {c : SobolevIdx → ℌ} (hc : Summable fun p : SobolevIdx => ‖c p‖ ^ 2) (u : ℌ) :
    Memℓp (fun p : SobolevIdx => ⟪u, c p⟫_ℂ) 2 := by
  refine memℓp_gen ?_
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp_rw [hr, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (hc.mul_left (‖u‖ ^ 2))
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u (c p)
  exact (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq (mul_pow _ _ 2)

/-- Real and imaginary parts of a vector `h : ℌ` with respect to a conjugation `J`. -/
def conjRealPart {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (h : ℌ) : ℌ :=
  ((1 / 2 : ℝ) : ℂ) • (h + J.toEquiv h)

def conjImagPart {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (h : ℌ) : ℌ :=
  (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (h - J.toEquiv h)

lemma conjRealPart_isReal {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (h : ℌ) : J.IsReal (conjRealPart J h) := by
  change J.toEquiv (((1 / 2 : ℝ) : ℂ) • (h + J.toEquiv h)) = _
  rw [map_smulₛₗ, Complex.conj_ofReal, map_add, J.involutive, add_comm]
  rfl

lemma conjImagPart_isReal {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (h : ℌ) : J.IsReal (conjImagPart J h) := by
  change J.toEquiv ((-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (h - J.toEquiv h)) = _
  rw [map_smulₛₗ, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
    map_sub, J.involutive, ← neg_sub h (J.toEquiv h), smul_neg, ← neg_smul]
  congr 1; ring

lemma conjRealPart_add_I_smul_conjImagPart {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (J : Conjugation ℌ) (h : ℌ) :
    conjRealPart J h + Complex.I • conjImagPart J h = h := by
  unfold conjRealPart conjImagPart
  rw [smul_smul, show Complex.I * (-Complex.I * ((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by
    have hI : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
    push_cast; linear_combination -(1 / 2 : ℂ) * hI]
  rw [← smul_add, show (h + J.toEquiv h) + (h - J.toEquiv h) = (2 : ℂ) • h by rw [two_smul]; abel,
    smul_smul]
  norm_num

/-- Finite exhausting box `[-N, N]³ × Fin 3` in `SobolevIdx`. -/
def sobolevBox (N : ℕ) : Finset SobolevIdx :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ

lemma exists_mem_sobolevBox (p : SobolevIdx) : ∃ N : ℕ, p ∈ sobolevBox N := by
  refine ⟨max (p.1 0).natAbs (max (p.1 1).natAbs (p.1 2).natAbs), ?_⟩
  simp only [sobolevBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
  intro r
  fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> omega

lemma sobolevBox_mono : Monotone sobolevBox := by
  intro N M hNM p hp
  simp only [sobolevBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true] at hp ⊢
  intro r
  have h1 := hp r
  constructor <;> omega

private def projSobolevBoxFun (N : ℕ) (a : SobolevL2) : SobolevL2 :=
  ⟨fun p => if p ∈ sobolevBox N then a p else 0, by
    refine memℓp_gen ?_
    have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
    simp_rw [hr, Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
      (sobolevL2_summable_norm_sq a)
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _⟩

/-- Finite-box coordinate projection `projSobolevBox N : SobolevL2 →L[ℂ] SobolevL2`. -/
def projSobolevBox (N : ℕ) : SobolevL2 →L[ℂ] SobolevL2 :=
  LinearMap.mkContinuous
    { toFun := projSobolevBoxFun N
      map_add' := fun a b => by
        ext p
        change (if p ∈ sobolevBox N then a p + b p else 0) =
          (if p ∈ sobolevBox N then a p else 0) + (if p ∈ sobolevBox N then b p else 0)
        split_ifs <;> simp
      map_smul' := fun c a => by
        ext p
        change (if p ∈ sobolevBox N then c * a p else 0) =
          c * (if p ∈ sobolevBox N then a p else 0)
        split_ifs <;> simp }
    1
    fun a => by
      change ‖projSobolevBoxFun N a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      have hsq : ‖projSobolevBoxFun N a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [sobolevL2_norm_sq_eq, sobolevL2_norm_sq_eq]
        refine Summable.tsum_le_tsum (fun p => ?_) ?_ (sobolevL2_summable_norm_sq a)
        · change ‖if p ∈ sobolevBox N then a p else 0‖ ^ 2 ≤ ‖a p‖ ^ 2
          split_ifs
          · exact le_rfl
          · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => by
            change ‖if p ∈ sobolevBox N then a p else 0‖ ^ 2 ≤ ‖a p‖ ^ 2
            split_ifs
            · exact le_rfl
            · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _) (sobolevL2_summable_norm_sq a)
      nlinarith [norm_nonneg (projSobolevBoxFun N a), norm_nonneg a]

lemma projSobolevBox_eq_sum (N : ℕ) (a : SobolevL2) :
    projSobolevBox N a = ∑ p ∈ sobolevBox N, (a p) • lp.single 2 p (1 : ℂ) := by
  ext q
  change (if q ∈ sobolevBox N then a q else 0) = (∑ p ∈ sobolevBox N, (a p) • lp.single 2 p (1 : ℂ)) q
  have hsum : ∀ (S : Finset SobolevIdx),
      (∑ p ∈ S, (a p) • lp.single (E := fun _ : SobolevIdx => ℂ) 2 p (1 : ℂ)) q =
        if q ∈ S then a q else 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      rw [Finset.sum_insert hp, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ih]
      by_cases hqp : q = p
      · subst hqp; simp [hp, lp.single_apply]
      · simp [hqp, lp.single_apply]
  rw [hsum (sobolevBox N)]

/-- **Abstract smooth Gaussian field family** on `(ℌ, J)` over `closedCenteredCube n_e`:
a family of `J`-real field vectors `vec x i ∈ ℌ` together with square-summable Sobolev–Fourier
coefficients `coeff : SobolevIdx → ℌ` reproducing `⟪u, vec x i⟫` via `sobolevEmbed`. -/
structure SmoothFieldFamily (ℌ : Type*) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    [CompleteSpace ℌ] (J : Conjugation ℌ) (n_e : ℝ) (hn : 0 < n_e) where
  vec : Vec3 → Fin 3 → ℌ
  vec_isReal : ∀ x i, J.IsReal (vec x i)
  coeff : SobolevIdx → ℌ
  summable_norm_sq : Summable fun p : SobolevIdx => ‖coeff p‖ ^ 2
  eval_inner : ∀ (u : ℌ) (x : closedCenteredCube n_e) (i : Fin 3),
    (sobolevEmbed n_e hn ⟨fun p => ⟪u, coeff p⟫_ℂ,
      memℓp_inner_coeff summable_norm_sq u⟩ x) i = ⟪u, vec x.1 i⟫_ℂ

namespace SmoothFieldFamily

variable {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
variable {J : Conjugation ℌ} {n_e : ℝ} {hn : 0 < n_e}

/-- Mode Sobolev coefficient `a ↦ (p ↦ ⟪b a, F.coeff p⟫_ℂ) ∈ SobolevL2` in a Hilbert basis `b`. -/
def modeCoeff (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) (a : ι) :
    SobolevL2 :=
  ⟨fun p => ⟪b a, F.coeff p⟫_ℂ, memℓp_inner_coeff F.summable_norm_sq (b a)⟩

private lemma hilbertBasis_hasSum_inner_norm_sq {ι ℌ : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (b : HilbertBasis ι ℂ ℌ) (v : ℌ) :
    HasSum (fun a : ι => ‖⟪b a, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at h
  exact h.congr_fun fun a => by rw [b.repr_apply_apply]

private lemma lp_norm_sq_eq_lintegral_normed {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖(f : α → E) x‖ ^ 2) ∂μ := by
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hnet : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 hnet (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num,
    ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.rpow_two]
  exact (ENNReal.ofReal_pow (norm_nonneg ((f : α → E) x)) 2).symm

private lemma hasSum_sum_of_inr_zero {ι₁ ι₂ E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ι₁ ⊕ ι₂ → E} {a : E} (h1 : HasSum (fun i => f (Sum.inl i)) a)
    (h2 : ∀ j : ι₂, f (Sum.inr j) = 0) : HasSum f a := by
  rw [HasSum] at h1 ⊢
  have hpre : Filter.Tendsto (fun s : Finset (ι₁ ⊕ ι₂) => s.preimage Sum.inl Sum.inl_injective.injOn)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun t =>
      ⟨t.map ⟨Sum.inl, Sum.inl_injective⟩, fun s hs i hi => by
        rw [Finset.mem_preimage]
        exact hs (Finset.mem_map.2 ⟨i, hi, rfl⟩)⟩
  refine (h1.comp hpre).congr fun s => ?_
  dsimp only [Function.comp_def]
  have hmap := Finset.sum_map (s.preimage Sum.inl Sum.inl_injective.injOn) ⟨Sum.inl, Sum.inl_injective⟩ f
  change ∑ x ∈ (s.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩, f x =
    ∑ b ∈ s.preimage Sum.inl Sum.inl_injective.injOn, f (Sum.inl b) at hmap
  rw [← hmap]
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    rcases Finset.mem_map.1 hx with ⟨i, hi, rfl⟩
    exact Finset.mem_preimage.1 hi
  · intro x hx hnx
    cases x with
    | inl i => exact absurd (Finset.mem_map.2 ⟨i, Finset.mem_preimage.2 hx, rfl⟩) hnx
    | inr j => exact h2 j

private lemma hasSum_sum_of_inl_zero {ι₁ ι₂ E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ι₁ ⊕ ι₂ → E} {a : E} (h1 : ∀ i : ι₁, f (Sum.inl i) = 0)
    (h2 : HasSum (fun j => f (Sum.inr j)) a) : HasSum f a := by
  rw [HasSum] at h2 ⊢
  have hpre : Filter.Tendsto (fun s : Finset (ι₁ ⊕ ι₂) => s.preimage Sum.inr Sum.inr_injective.injOn)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun t =>
      ⟨t.map ⟨Sum.inr, Sum.inr_injective⟩, fun s hs j hj => by
        rw [Finset.mem_preimage]
        exact hs (Finset.mem_map.2 ⟨j, hj, rfl⟩)⟩
  refine (h2.comp hpre).congr fun s => ?_
  dsimp only [Function.comp_def]
  have hmap := Finset.sum_map (s.preimage Sum.inr Sum.inr_injective.injOn) ⟨Sum.inr, Sum.inr_injective⟩ f
  change ∑ x ∈ (s.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩, f x =
    ∑ b ∈ s.preimage Sum.inr Sum.inr_injective.injOn, f (Sum.inr b) at hmap
  rw [← hmap]
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    rcases Finset.mem_map.1 hx with ⟨j, hj, rfl⟩
    exact Finset.mem_preimage.1 hj
  · intro x hx hnx
    cases x with
    | inl i => exact h1 i
    | inr j => exact absurd (Finset.mem_map.2 ⟨j, Finset.mem_preimage.2 hx, rfl⟩) hnx

private lemma coordSmulLp_zero {ι : Type*} (a : ι) :
    coordSmulLp (ι := ι) a (0 : SobolevL2) = 0 := by
  apply Lp.ext
  filter_upwards [coordSmulLp_coeFn a (0 : SobolevL2), Lp.coeFn_zero SobolevL2 2 (qMeasure ι)] with q h1 h2
  rw [h1, h2, smul_zero]; rfl

/-- Exact Parseval identity `∑' a, ‖F.modeCoeff b a‖² = ∑' p, ‖F.coeff p‖²`. -/
lemma hasSum_modeCoeff_norm_sq (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) :
    HasSum (fun a : ι => ‖F.modeCoeff b a‖ ^ 2) (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) := by
  have henn : ∑' a : ι, ENNReal.ofReal (‖F.modeCoeff b a‖ ^ 2) =
      ENNReal.ofReal (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) := by
    have h1 : ∀ a : ι, ENNReal.ofReal (‖F.modeCoeff b a‖ ^ 2) =
        ∑' p : SobolevIdx, ENNReal.ofReal (‖⟪b a, F.coeff p⟫_ℂ‖ ^ 2) := fun a => by
      rw [sobolevL2_norm_sq_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sobolevL2_summable_norm_sq _)]
      rfl
    have h2 : ∀ p : SobolevIdx,
        ∑' a : ι, ENNReal.ofReal (‖⟪b a, F.coeff p⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖F.coeff p‖ ^ 2) := fun p => by
      have hpars := hilbertBasis_hasSum_inner_norm_sq b (F.coeff p)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpars.summable, hpars.tsum_eq]
    simp_rw [h1]
    rw [ENNReal.tsum_comm]
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) F.summable_norm_sq]
  have hne : ∑' a : ι, ENNReal.ofReal (‖F.modeCoeff b a‖ ^ 2) ≠ ⊤ := by
    rw [henn]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable fun a : ι => ‖F.modeCoeff b a‖ ^ 2 :=
    (ENNReal.summable_toReal hne).congr fun a => ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum : ∑' a : ι, ‖F.modeCoeff b a‖ ^ 2 = ∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2 := by
    have h := congrArg ENNReal.toReal henn
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)] at h
    exact h
  rw [← htsum]
  exact hsumm.hasSum

lemma summable_modeCoeff_norm_sq (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) : Summable fun a : ι => ‖F.modeCoeff b a‖ ^ 2 :=
  (F.hasSum_modeCoeff_norm_sq b).summable

lemma tsum_modeCoeff_norm_sq (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) :
    ∑' a : ι, ‖F.modeCoeff b a‖ ^ 2 = ∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2 :=
  (F.hasSum_modeCoeff_norm_sq b).tsum_eq

/-- `SobolevL2`-valued Gaussian field series `∑' a, q_a • modeCoeff b a ∈ Lp SobolevL2 2 (qMeasure ι)`. -/
def sobolevSeries (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) :
    Lp SobolevL2 2 (qMeasure ι) :=
  hilbertGaussianSeries (F.modeCoeff b) (F.summable_modeCoeff_norm_sq b)

/-- Every `SobolevIdx` coordinate of `F.sobolevSeries b` agrees a.e. with `qField b (F.coeff p)`. -/
lemma sobolevSeries_coord_ae (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) :
    ∀ᵐ q ∂qMeasure ι, ∀ p : SobolevIdx,
      ((F.sobolevSeries b : QSpace ι → SobolevL2) q) p =
        (qField b (F.coeff p) : QSpace ι → ℂ) q := by
  refine ae_all_iff.2 fun p => ?_
  have h := functional_apply_hilbertGaussianSeries_ae (F.summable_modeCoeff_norm_sq b) (sobolevEvalCoord p)
  have hlp : (⟨fun a : ι => sobolevEvalCoord p (F.modeCoeff b a),
      memℓp_functional_comp (F.summable_modeCoeff_norm_sq b) (sobolevEvalCoord p)⟩ :
      lp (fun _ : ι => ℂ) 2) = b.repr (F.coeff p) := by
    ext a; exact (b.repr_apply_apply (F.coeff p) a).symm
  filter_upwards [h] with q hq
  rw [sobolevSeries]
  change sobolevEvalCoord p ((hilbertGaussianSeries (F.modeCoeff b) (F.summable_modeCoeff_norm_sq b) :
      QSpace ι → SobolevL2) q) = _
  rw [hq, hlp]
  rfl

/-- Canonical `C(𝒞_e, ℝ³)`-valued `L²(qMeasure ι)` field version `F.fieldLp b`. -/
def fieldLp (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) :
    Lp (FieldContSpace n_e) 2 (qMeasure ι) :=
  (sobolevRealEmbed n_e hn).compLp (F.sobolevSeries b)

lemma fieldLp_coeFn (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*} (b : HilbertBasis ι ℂ ℌ) :
    (F.fieldLp b : QSpace ι → FieldContSpace n_e) =ᵐ[qMeasure ι]
      fun q => sobolevRealEmbed n_e hn ((F.sobolevSeries b : QSpace ι → SobolevL2) q) :=
  (sobolevRealEmbed n_e hn).coeFn_compLp (F.sobolevSeries b)

/-- Vacuum `L²` norm bound for `F.fieldLp b`:
`∫⁻ q, ‖(F.fieldLp b) q‖² dq ≤ sobolevWeightSum (n_e + 2) * ∑' p, ‖F.coeff p‖²`. -/
theorem lintegral_fieldLp_norm_sq_le (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) :
    ∫⁻ q, ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (sobolevWeightSum (n_e + 2) * ∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) := by
  have hS : ∫⁻ q, ENNReal.ofReal (‖(F.sobolevSeries b : QSpace ι → SobolevL2) q‖ ^ 2) ∂qMeasure ι =
      ENNReal.ofReal (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) := by
    have h1 := lp_ofReal_norm_sq_eq_lintegral (F.sobolevSeries b)
    rw [← h1, sobolevSeries, norm_sq_hilbertGaussianSeries, F.tsum_modeCoeff_norm_sq b]
  calc ∫⁻ q, ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2) ∂qMeasure ι
      ≤ ∫⁻ q, ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ENNReal.ofReal (‖(F.sobolevSeries b : QSpace ι → SobolevL2) q‖ ^ 2) ∂qMeasure ι := by
        refine lintegral_mono_ae ?_
        filter_upwards [F.fieldLp_coeFn b] with q hq
        rw [hq, ← ENNReal.ofReal_mul (sobolevWeightSum_pos (by linarith : 0 < n_e + 2)).le]
        exact ENNReal.ofReal_le_ofReal (norm_sobolevRealEmbed_sq_le hn _)
    _ = ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ∫⁻ q, ENNReal.ofReal (‖(F.sobolevSeries b : QSpace ι → SobolevL2) q‖ ^ 2) ∂qMeasure ι :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (sobolevWeightSum (n_e + 2) * ∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) := by
        rw [hS, ← ENNReal.ofReal_mul (sobolevWeightSum_pos (by linarith : 0 < n_e + 2)).le]

/-- Pointwise evaluation agreement: for every `x ∈ 𝒞_e` and `i : Fin 3`,
`((F.fieldLp b) q x) i = (qField b (F.vec x i) q).re` a.e. -/
theorem fieldLp_eval_ae (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) (x : closedCenteredCube n_e) (i : Fin 3) :
    (fun q : QSpace ι => ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q x) i) =ᵐ[qMeasure ι]
      fun q => ((qField b (F.vec x.1 i) : QSpace ι → ℂ) q).re := by
  have hban := banachFieldVersion_functional_ae (sobolevEmbed n_e hn) (F.summable_modeCoeff_norm_sq b)
    (contEvalCoord n_e x i)
  have hlp : (⟨fun a : ι => contEvalCoord n_e x i (sobolevEmbed n_e hn (F.modeCoeff b a)),
      memℓp_functional_comp (F.summable_modeCoeff_norm_sq b) ((contEvalCoord n_e x i).comp (sobolevEmbed n_e hn))⟩ :
      lp (fun _ : ι => ℂ) 2) = b.repr (F.vec x.1 i) := by
    ext a
    change (sobolevEmbed n_e hn (F.modeCoeff b a) x) i = (b.repr (F.vec x.1 i)) a
    unfold modeCoeff
    rw [F.eval_inner (b a) x i, b.repr_apply_apply]
  filter_upwards [F.fieldLp_coeFn b, (sobolevEmbed n_e hn).coeFn_compLp (F.sobolevSeries b), hban]
    with q h1 h2 h3
  rw [h1, sobolevRealEmbed_apply]
  have h2' : ((banachFieldVersion (sobolevEmbed n_e hn) (F.modeCoeff b) (F.summable_modeCoeff_norm_sq b) :
      QSpace ι → C(closedCenteredCube n_e, Vec3C)) q) =
      sobolevEmbed n_e hn ((F.sobolevSeries b : QSpace ι → SobolevL2) q) := h2
  rw [← h2']
  have h3' := congrArg Complex.re h3
  rw [hlp] at h3'
  simpa only [contEvalCoord_apply, qField] using h3'

/-- Simultaneous additivity in `C(𝒞_e, ℝ³)`: if `F.coeff = F₁.coeff + F₂.coeff`,
then `(F.fieldLp b) q = (F₁.fieldLp b) q + (F₂.fieldLp b) q` for a.e. `q`. -/
theorem fieldLp_add_ae (F F₁ F₂ : SmoothFieldFamily ℌ J n_e hn)
    (hadd : ∀ p : SobolevIdx, F.coeff p = F₁.coeff p + F₂.coeff p)
    {ι : Type*} (b : HilbertBasis ι ℂ ℌ) :
    (F.fieldLp b : QSpace ι → FieldContSpace n_e) =ᵐ[qMeasure ι]
      fun q => (F₁.fieldLp b : QSpace ι → FieldContSpace n_e) q +
        (F₂.fieldLp b : QSpace ι → FieldContSpace n_e) q := by
  have hmc : F.modeCoeff b = fun a => F₁.modeCoeff b a + F₂.modeCoeff b a := by
    funext a; ext p
    change ⟪b a, F.coeff p⟫_ℂ = ⟪b a, F₁.coeff p⟫_ℂ + ⟪b a, F₂.coeff p⟫_ℂ
    rw [hadd p, inner_add_right]
  have hsumm12 : Summable fun a : ι => ‖F₁.modeCoeff b a + F₂.modeCoeff b a‖ ^ 2 :=
    (F.summable_modeCoeff_norm_sq b).congr fun a => by rw [congrFun hmc a]
  have hser : F.sobolevSeries b = F₁.sobolevSeries b + F₂.sobolevSeries b := by
    unfold sobolevSeries
    have h1 : hilbertGaussianSeries (F.modeCoeff b) (F.summable_modeCoeff_norm_sq b) =
        hilbertGaussianSeries (fun a => F₁.modeCoeff b a + F₂.modeCoeff b a) hsumm12 := by
      unfold hilbertGaussianSeries; simp_rw [hmc]
    rw [h1]
    exact hilbertGaussianSeries_add (F₁.summable_modeCoeff_norm_sq b)
      (F₂.summable_modeCoeff_norm_sq b) hsumm12
  have hlp : F.fieldLp b = F₁.fieldLp b + F₂.fieldLp b := by
    unfold fieldLp
    rw [hser]
    exact ((sobolevRealEmbed n_e hn).compLpₗ 2 (qMeasure ι)).map_add _ _
  rw [hlp]
  exact Lp.coeFn_add _ _

/-- **Supremum-norm `dΓ(T)` relative bound** (T2 + T3 combined for any `SmoothFieldFamily`):
given per-Fourier-mode relative bounds `‖⟪F.coeff p, x⟫‖² ≤ C_p² ⟪x, T x⟫.re` (and for `J (F.coeff p)`),
`∫⁻ ‖(F.fieldLp b) q‖² ‖Ψ q‖² dq ≤ 8 C_S (∑ C_p²) dΓ(T)[Ψ] + 4 C_S (∑ ‖F.coeff p‖²) ‖Ψ‖²`. -/
theorem lintegral_sup_sq_mul_norm_sq_le (F : SmoothFieldFamily ℌ J n_e hn)
    {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ a, J.toEquiv (b a) = b a)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (C : SobolevIdx → ℝ) (hC_sum : Summable fun p : SobolevIdx => C p ^ 2)
    (hC1 : ∀ p (x : T.toPMap.domain), ‖⟪F.coeff p, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C p ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (hC2 : ∀ p (x : T.toPMap.domain), ‖⟪J.toEquiv (F.coeff p), (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C p ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (Ψ : Lp K 2 (qMeasure ι)) :
    ∫⁻ q, ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2)
        ∂qMeasure ι ≤
      ENNReal.ofReal (8 * sobolevWeightSum (n_e + 2) * ∑' p : SobolevIdx, C p ^ 2) *
          dGammaTensorForm J b hb T hT0 Ψ +
        ENNReal.ofReal (4 * sobolevWeightSum (n_e + 2) * (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) * ‖Ψ‖ ^ 2) := by
  have hCS_pos : 0 < sobolevWeightSum (n_e + 2) := sobolevWeightSum_pos (by linarith)
  have hpt : (fun q => ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2 *
        ‖(Ψ : QSpace ι → K) q‖ ^ 2)) ≤ᵐ[qMeasure ι]
      fun q => ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
        ∑' p : SobolevIdx, ENNReal.ofReal (‖(qField b (F.coeff p) : QSpace ι → ℂ) q‖ ^ 2 *
          ‖(Ψ : QSpace ι → K) q‖ ^ 2) := by
    filter_upwards [F.fieldLp_coeFn b, F.sobolevSeries_coord_ae b] with q hq hcoord
    rw [hq]
    have h1 : ‖sobolevRealEmbed n_e hn ((F.sobolevSeries b : QSpace ι → SobolevL2) q)‖ ^ 2 *
        ‖(Ψ : QSpace ι → K) q‖ ^ 2 ≤
        sobolevWeightSum (n_e + 2) * (‖(F.sobolevSeries b : QSpace ι → SobolevL2) q‖ ^ 2 *
          ‖(Ψ : QSpace ι → K) q‖ ^ 2) := by
      have hle := norm_sobolevRealEmbed_sq_le hn ((F.sobolevSeries b : QSpace ι → SobolevL2) q)
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖(Ψ : QSpace ι → K) q‖)
      linarith
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hCS_pos.le, sobolevL2_norm_sq_eq, ← tsum_mul_right,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((sobolevL2_summable_norm_sq _).mul_right _)]
    exact le_of_eq (congrArg _ (tsum_congr fun p => by rw [hcoord p]))
  have hmeas_p : ∀ p : SobolevIdx,
      AEMeasurable (fun q => ENNReal.ofReal (‖(qField b (F.coeff p) : QSpace ι → ℂ) q‖ ^ 2 *
        ‖(Ψ : QSpace ι → K) q‖ ^ 2)) (qMeasure ι) := fun p =>
    (((Lp.aestronglyMeasurable (qField b (F.coeff p))).norm.pow 2).mul
      ((Lp.aestronglyMeasurable Ψ).norm.pow 2)).aemeasurable.ennreal_ofReal
  calc ∫⁻ q, ENNReal.ofReal (‖(F.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2 *
          ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι
      ≤ ∫⁻ q, ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ∑' p : SobolevIdx, ENNReal.ofReal (‖(qField b (F.coeff p) : QSpace ι → ℂ) q‖ ^ 2 *
            ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ∫⁻ q, ∑' p : SobolevIdx, ENNReal.ofReal (‖(qField b (F.coeff p) : QSpace ι → ℂ) q‖ ^ 2 *
            ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ∑' p : SobolevIdx, ∫⁻ q, ENNReal.ofReal (‖(qField b (F.coeff p) : QSpace ι → ℂ) q‖ ^ 2 *
            ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι := by
        rw [lintegral_tsum hmeas_p]
    _ ≤ ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ∑' p : SobolevIdx, (ENNReal.ofReal (8 * C p ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
            ENNReal.ofReal (4 * ‖F.coeff p‖ ^ 2 * ‖Ψ‖ ^ 2)) := by
        gcongr with p
        exact lintegral_qField_sq_mul_norm_sq_le J b hb T hT0 (F.coeff p) (hC1 p) (hC2 p) Ψ
    _ = ENNReal.ofReal (sobolevWeightSum (n_e + 2)) *
          ((∑' p : SobolevIdx, ENNReal.ofReal (8 * C p ^ 2)) * dGammaTensorForm J b hb T hT0 Ψ +
            ∑' p : SobolevIdx, ENNReal.ofReal (4 * ‖F.coeff p‖ ^ 2 * ‖Ψ‖ ^ 2)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ = ENNReal.ofReal (8 * sobolevWeightSum (n_e + 2) * ∑' p : SobolevIdx, C p ^ 2) *
          dGammaTensorForm J b hb T hT0 Ψ +
        ENNReal.ofReal (4 * sobolevWeightSum (n_e + 2) * (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) * ‖Ψ‖ ^ 2) := by
        have hsum1 : ∑' p : SobolevIdx, ENNReal.ofReal (8 * C p ^ 2) =
            ENNReal.ofReal (8 * ∑' p : SobolevIdx, C p ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hC_sum.mul_left 8), tsum_mul_left]
        have hsum2 : ∑' p : SobolevIdx, ENNReal.ofReal (4 * ‖F.coeff p‖ ^ 2 * ‖Ψ‖ ^ 2) =
            ENNReal.ofReal (4 * (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) * ‖Ψ‖ ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((F.summable_norm_sq.mul_left 4).mul_right (‖Ψ‖ ^ 2)), tsum_mul_right, tsum_mul_left]
        rw [hsum1, hsum2, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hCS_pos.le,
          ← ENNReal.ofReal_mul hCS_pos.le]
        congr 1
        · congr 2; ring
        · congr 1; ring

/-- **Basis-independent finite-rank `TendstoInMeasure` approximation** for `F.fieldLp b`
(ready to plug directly into `wisChangeBasis_integral_bddCont_inner_eq` and
`wisChangeBasis_lintegral_form_eq`). -/
abbrev approxLen (N : ℕ) : ℕ := (sobolevBox N).card + (sobolevBox N).card

def approxVec (F : SmoothFieldFamily ℌ J n_e hn) (N : ℕ) (j : Fin (approxLen N)) : ℌ :=
  match finSumFinEquiv.symm j with
  | Sum.inl k => conjRealPart J (F.coeff (((sobolevBox N).equivFin.symm k).1))
  | Sum.inr k => conjImagPart J (F.coeff (((sobolevBox N).equivFin.symm k).1))

lemma approxVec_isReal (F : SmoothFieldFamily ℌ J n_e hn) (N : ℕ) (j : Fin (approxLen N)) :
    J.IsReal (F.approxVec N j) := by
  unfold approxVec
  cases finSumFinEquiv.symm j with
  | inl k => exact conjRealPart_isReal J _
  | inr k => exact conjImagPart_isReal J _

def approxWeight (n_e : ℝ) (hn : 0 < n_e) (N : ℕ) (j : Fin (approxLen N)) : FieldContSpace n_e :=
  match finSumFinEquiv.symm j with
  | Sum.inl k => sobolevRealEmbed n_e hn (lp.single 2 (((sobolevBox N).equivFin.symm k).1) (1 : ℂ))
  | Sum.inr k => sobolevRealEmbed n_e hn (lp.single 2 (((sobolevBox N).equivFin.symm k).1) Complex.I)

theorem tendstoInMeasure_approx (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*}
    (b : HilbertBasis ι ℂ ℌ) (hb : ∀ a, J.toEquiv (b a) = b a) :
    TendstoInMeasure (qMeasure ι)
      (fun N q => ∑ j : Fin (approxLen N),
        ((qField b (F.approxVec N j) : QSpace ι → ℂ) q).re • approxWeight n_e hn N j)
      atTop (F.fieldLp b : QSpace ι → FieldContSpace n_e) := by
  -- Step 1: `(sobolevRealEmbed ∘ projSobolevBox N).compLp (F.sobolevSeries b) → F.fieldLp b` in `L²`.
  let appLp : ℕ → Lp (FieldContSpace n_e) 2 (qMeasure ι) := fun N =>
    (sobolevRealEmbed n_e hn).compLp ((projSobolevBox N).compLp (F.sobolevSeries b))
  have hL2_tend : Tendsto appLp atTop (𝓝 (F.fieldLp b)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hCS_pos : 0 < sobolevWeightSum (n_e + 2) := sobolevWeightSum_pos (by linarith)
    have htail : Tendsto (fun N : ℕ => (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) -
        ∑ p ∈ sobolevBox N, ‖F.coeff p‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ∑ p ∈ sobolevBox N, ‖F.coeff p‖ ^ 2) atTop
          (𝓝 (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2)) := by
        have hcomp : Tendsto sobolevBox atTop atTop :=
          Filter.tendsto_atTop_atTop.2 fun S => by
            choose f hf using fun p : S => exists_mem_sobolevBox p.1
            refine ⟨S.attach.sup f, fun N hN p hp => ?_⟩
            exact sobolevBox_mono (le_trans (Finset.le_sup (Finset.mem_attach S ⟨p, hp⟩)) hN) (hf ⟨p, hp⟩)
        exact F.summable_norm_sq.hasSum.comp hcomp
      have h2 := h1.const_sub (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2)
      rwa [sub_self] at h2
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N₀, hN₀⟩ := htail (ε ^ 2 / (2 * sobolevWeightSum (n_e + 2))) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    let QN : SobolevL2 →L[ℂ] SobolevL2 := ContinuousLinearMap.id ℂ SobolevL2 - projSobolevBox N
    have hdiff_eq : appLp N - F.fieldLp b = -((sobolevRealEmbed n_e hn).compLp (QN.compLp (F.sobolevSeries b))) := by
      dsimp only [appLp]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((sobolevRealEmbed n_e hn).compLp ((projSobolevBox N).compLp (F.sobolevSeries b)))
          (F.fieldLp b),
        (sobolevRealEmbed n_e hn).coeFn_compLp ((projSobolevBox N).compLp (F.sobolevSeries b)),
        (projSobolevBox N).coeFn_compLp (F.sobolevSeries b),
        F.fieldLp_coeFn b,
        Lp.coeFn_neg ((sobolevRealEmbed n_e hn).compLp (QN.compLp (F.sobolevSeries b))),
        (sobolevRealEmbed n_e hn).coeFn_compLp (QN.compLp (F.sobolevSeries b)),
        QN.coeFn_compLp (F.sobolevSeries b)] with q h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.neg_apply, h6, h7]
      change sobolevRealEmbed n_e hn (projSobolevBox N ((F.sobolevSeries b : QSpace ι → SobolevL2) q)) -
          sobolevRealEmbed n_e hn ((F.sobolevSeries b : QSpace ι → SobolevL2) q) =
        -sobolevRealEmbed n_e hn ((F.sobolevSeries b : QSpace ι → SobolevL2) q -
          projSobolevBox N ((F.sobolevSeries b : QSpace ι → SobolevL2) q))
      rw [map_sub, neg_sub]
    have hQN_norm : ‖QN.compLp (F.sobolevSeries b)‖ ^ 2 =
        (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) - ∑ p ∈ sobolevBox N, ‖F.coeff p‖ ^ 2 := by
      have hsumm_Q : Summable fun a : ι => ‖QN (F.modeCoeff b a)‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun a => by
          have h1 : ‖QN (F.modeCoeff b a)‖ ≤ ‖QN‖ * ‖F.modeCoeff b a‖ := QN.le_opNorm _
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2))
          ((F.summable_modeCoeff_norm_sq b).mul_left (‖QN‖ ^ 2))
      have hser_Q : QN.compLp (F.sobolevSeries b) = hilbertGaussianSeries (fun a => QN (F.modeCoeff b a)) hsumm_Q := by
        have h1 : HasSum (fun a : ι => coordSmulLp a (QN (F.modeCoeff b a))) (QN.compLp (F.sobolevSeries b)) := by
          have hmap := (hasSum_hilbertGaussianSeries (F.summable_modeCoeff_norm_sq b)).map
            (QN.compLpL 2 (qMeasure ι)) (QN.compLpL 2 (qMeasure ι)).continuous
          refine hmap.congr_fun fun a => ?_
          change coordSmulLp a (QN (F.modeCoeff b a)) = QN.compLp (coordSmulLp a (F.modeCoeff b a))
          rw [compLp_coordSmulLp]; rfl
        exact h1.unique (hasSum_hilbertGaussianSeries hsumm_Q)
      rw [hser_Q, norm_sq_hilbertGaussianSeries]
      have hptQ : ∀ (a : ι) (p : SobolevIdx),
          ‖(QN (F.modeCoeff b a)) p‖ ^ 2 = if p ∈ sobolevBox N then 0 else ‖⟪b a, F.coeff p⟫_ℂ‖ ^ 2 := fun a p => by
        change ‖⟪b a, F.coeff p⟫_ℂ - (if p ∈ sobolevBox N then ⟪b a, F.coeff p⟫_ℂ else 0)‖ ^ 2 = _
        split_ifs <;> simp
      have henn : ∑' a : ι, ENNReal.ofReal (‖QN (F.modeCoeff b a)‖ ^ 2) =
          ∑' p : SobolevIdx, if p ∈ sobolevBox N then 0 else ENNReal.ofReal (‖F.coeff p‖ ^ 2) := by
        have h1 : ∀ a : ι, ENNReal.ofReal (‖QN (F.modeCoeff b a)‖ ^ 2) =
            ∑' p : SobolevIdx, if p ∈ sobolevBox N then 0 else ENNReal.ofReal (‖⟪b a, F.coeff p⟫_ℂ‖ ^ 2) := fun a => by
          rw [sobolevL2_norm_sq_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sobolevL2_summable_norm_sq _)]
          refine tsum_congr fun p => by rw [hptQ a p]; split_ifs <;> simp
        simp_rw [h1]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun p => ?_
        split_ifs
        · simp
        · have hpars := hilbertBasis_hasSum_inner_norm_sq b (F.coeff p)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpars.summable, hpars.tsum_eq]
      have hsum_split : (∑' p : SobolevIdx, if p ∈ sobolevBox N then 0 else ENNReal.ofReal (‖F.coeff p‖ ^ 2)) +
          (∑ p ∈ sobolevBox N, ENNReal.ofReal (‖F.coeff p‖ ^ 2)) =
          ENNReal.ofReal (∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) := by
        have hbox : ∑ p ∈ sobolevBox N, ENNReal.ofReal (‖F.coeff p‖ ^ 2) =
            ∑' p : SobolevIdx, if p ∈ sobolevBox N then ENNReal.ofReal (‖F.coeff p‖ ^ 2) else 0 := by
          rw [tsum_eq_sum (s := sobolevBox N) fun p hp => by simp [hp]]
          exact Finset.sum_congr rfl fun p hp => by simp [hp]
        rw [hbox, ← ENNReal.tsum_add,
          ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) F.summable_norm_sq]
        refine tsum_congr fun p => by split_ifs <;> simp
      have hfin_eq : ∑ p ∈ sobolevBox N, ENNReal.ofReal (‖F.coeff p‖ ^ 2) =
          ENNReal.ofReal (∑ p ∈ sobolevBox N, ‖F.coeff p‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm_Q] at henn
      rw [← henn, hfin_eq, ← ENNReal.ofReal_add (tsum_nonneg fun _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsum_split
      have hreal := (ENNReal.ofReal_eq_ofReal_iff (add_nonneg (tsum_nonneg fun _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (tsum_nonneg fun _ => sq_nonneg _)).1 hsum_split
      linarith
    have hsq_le : ‖appLp N - F.fieldLp b‖ ^ 2 ≤
        sobolevWeightSum (n_e + 2) * ((∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) - ∑ p ∈ sobolevBox N, ‖F.coeff p‖ ^ 2) := by
      rw [hdiff_eq, norm_neg, ← hQN_norm]
      have henn : ENNReal.ofReal (‖(sobolevRealEmbed n_e hn).compLp (QN.compLp (F.sobolevSeries b))‖ ^ 2) ≤
          ENNReal.ofReal (sobolevWeightSum (n_e + 2) * ‖QN.compLp (F.sobolevSeries b)‖ ^ 2) := by
        rw [lp_norm_sq_eq_lintegral_normed, ENNReal.ofReal_mul hCS_pos.le,
          lp_norm_sq_eq_lintegral_normed, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [(sobolevRealEmbed n_e hn).coeFn_compLp (QN.compLp (F.sobolevSeries b))] with q hq
        rw [hq, ← ENNReal.ofReal_mul hCS_pos.le]
        exact ENNReal.ofReal_le_ofReal (norm_sobolevRealEmbed_sq_le hn _)
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCS_pos.le (sq_nonneg _))).1 henn
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2
      (F.summable_norm_sq.sum_le_tsum (sobolevBox N) fun _ _ => sq_nonneg _))] at hlt
    have hsq_lt : ‖appLp N - F.fieldLp b‖ ^ 2 < ε ^ 2 := by
      have h1 : sobolevWeightSum (n_e + 2) * ((∑' p : SobolevIdx, ‖F.coeff p‖ ^ 2) -
          ∑ p ∈ sobolevBox N, ‖F.coeff p‖ ^ 2) <
          sobolevWeightSum (n_e + 2) * (ε ^ 2 / (2 * sobolevWeightSum (n_e + 2))) :=
        mul_lt_mul_of_pos_left hlt hCS_pos
      have h2 : sobolevWeightSum (n_e + 2) * (ε ^ 2 / (2 * sobolevWeightSum (n_e + 2))) = ε ^ 2 / 2 := by
        field_simp [hCS_pos.ne']
      linarith [sq_pos_of_pos hε]
    nlinarith [norm_nonneg (appLp N - F.fieldLp b)]
  -- Step 2: Identify `appLp N` a.e. with the finite sum `∑ j, (qField b (approxVec N j) q).re • approxWeight N j`.
  have htm := tendstoInMeasure_of_tendsto_Lp hL2_tend
  refine htm.congr (fun N => ?_) EventuallyEq.rfl
  have hreal_im : ∀ p ∈ sobolevBox N,
      (∀ᵐ q ∂qMeasure ι, ((qField b (conjRealPart J (F.coeff p)) : QSpace ι → ℂ) q).im = 0 ∧
        ((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).im = 0 ∧
        (qField b (F.coeff p) : QSpace ι → ℂ) q =
          (qField b (conjRealPart J (F.coeff p)) : QSpace ι → ℂ) q +
            Complex.I * (qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q) := fun p _ => by
    have hdec : qField b (F.coeff p) =
        qField b (conjRealPart J (F.coeff p)) + Complex.I • qField b (conjImagPart J (F.coeff p)) := by
      unfold qField
      rw [← map_smul, ← map_add, ← map_smul, ← map_add, conjRealPart_add_I_smul_conjImagPart]
    filter_upwards [qField_real_im_zero hb (conjRealPart_isReal J (F.coeff p)),
      qField_real_im_zero hb (conjImagPart_isReal J (F.coeff p)),
      Lp.coeFn_add (qField b (conjRealPart J (F.coeff p))) (Complex.I • qField b (conjImagPart J (F.coeff p))),
      Lp.coeFn_smul Complex.I (qField b (conjImagPart J (F.coeff p)))] with q h1 h2 h3 h4
    refine ⟨h1, h2, ?_⟩
    rw [hdec, h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
  have hall_p : ∀ᵐ q ∂qMeasure ι, ∀ p ∈ sobolevBox N,
      ((qField b (conjRealPart J (F.coeff p)) : QSpace ι → ℂ) q).im = 0 ∧
      ((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).im = 0 ∧
      (qField b (F.coeff p) : QSpace ι → ℂ) q =
        (qField b (conjRealPart J (F.coeff p)) : QSpace ι → ℂ) q +
          Complex.I * (qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q := by
    have h1 : ∀ᵐ q ∂qMeasure ι, ∀ p : sobolevBox N, _ := ae_all_iff.2 fun p => hreal_im p.1 p.2
    filter_upwards [h1] with q hq p hp; exact hq ⟨p, hp⟩
  filter_upwards [(sobolevRealEmbed n_e hn).coeFn_compLp ((projSobolevBox N).compLp (F.sobolevSeries b)),
    (projSobolevBox N).coeFn_compLp (F.sobolevSeries b),
    F.sobolevSeries_coord_ae b, hall_p] with q h1 h2 hcoord hsplit
  dsimp only [appLp]
  rw [h1, h2, projSobolevBox_eq_sum, map_sum]
  symm
  have hlhs_sum : ∑ j : Fin (approxLen N),
        ((qField b (F.approxVec N j) : QSpace ι → ℂ) q).re • approxWeight n_e hn N j =
      ∑ k : Fin (sobolevBox N).card,
        (((qField b (conjRealPart J (F.coeff ((sobolevBox N).equivFin.symm k).1)) : QSpace ι → ℂ) q).re •
          sobolevRealEmbed n_e hn (lp.single 2 ((sobolevBox N).equivFin.symm k).1 (1 : ℂ)) +
        ((qField b (conjImagPart J (F.coeff ((sobolevBox N).equivFin.symm k).1)) : QSpace ι → ℂ) q).re •
          sobolevRealEmbed n_e hn (lp.single 2 ((sobolevBox N).equivFin.symm k).1 Complex.I)) := by
    dsimp only [approxLen]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [approxVec, approxWeight, Equiv.symm_apply_apply]
  rw [hlhs_sum]
  refine Finset.sum_bij (fun k _ => ((sobolevBox N).equivFin.symm k).1)
    (fun k _ => ((sobolevBox N).equivFin.symm k).2)
    (fun k₁ _ k₂ _ h => (sobolevBox N).equivFin.symm.injective (Subtype.ext h))
    (fun p hp => ⟨(sobolevBox N).equivFin ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) ?_
  intro k _
  set p := ((sobolevBox N).equivFin.symm k).1
  have hp : p ∈ sobolevBox N := ((sobolevBox N).equivFin.symm k).2
  obtain ⟨him1, him2, hval⟩ := hsplit p hp
  have h1c : (qField b (conjRealPart J (F.coeff p)) : QSpace ι → ℂ) q =
      (((qField b (conjRealPart J (F.coeff p)) : QSpace ι → ℂ) q).re : ℂ) :=
    Complex.ext rfl (by simp [him1])
  have h2c : (qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q =
      (((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).re : ℂ) :=
    Complex.ext rfl (by simp [him2])
  have hcoordp : ((F.sobolevSeries b : QSpace ι → SobolevL2) q) p =
      (qField b (F.coeff p) : QSpace ι → ℂ) q := hcoord p
  rw [hcoordp, hval, h1c, h2c, add_smul, map_add]
  congr 1
  · rw [Complex.ofReal_re, sobolevRealEmbed_ofReal_smul]
  · have hsm : (Complex.I * (((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).re : ℂ)) •
        lp.single (E := fun _ : SobolevIdx => ℂ) 2 p (1 : ℂ) =
        ((((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).re : ℝ) : ℂ) •
          lp.single (E := fun _ : SobolevIdx => ℂ) 2 p Complex.I := by
      ext r
      change (Complex.I * (((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).re : ℂ)) *
          lp.single (E := fun _ : SobolevIdx => ℂ) 2 p (1 : ℂ) r =
        (((qField b (conjImagPart J (F.coeff p)) : QSpace ι → ℂ) q).re : ℂ) *
          lp.single (E := fun _ : SobolevIdx => ℂ) 2 p Complex.I r
      by_cases hrp : r = p
      · subst hrp; simp [lp.single_apply]; ring
      · simp [lp.single_apply, hrp]
    rw [Complex.ofReal_re, hsm, sobolevRealEmbed_ofReal_smul]

/-- Unitary pushforward of a `SmoothFieldFamily` along a `J`-intertwining unitary `U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂`. -/
def mapUnitary {ℌ₁ ℌ₂ : Type*} [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    {J₁ : Conjugation ℌ₁} {J₂ : Conjugation ℌ₂}
    (F : SmoothFieldFamily ℌ₁ J₁ n_e hn) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂)
    (hUJ : ∀ x : ℌ₁, J₂.toEquiv (U x) = U (J₁.toEquiv x)) :
    SmoothFieldFamily ℌ₂ J₂ n_e hn where
  vec x i := U (F.vec x i)
  vec_isReal x i := by
    change J₂.toEquiv (U (F.vec x i)) = U (F.vec x i)
    rw [hUJ, F.vec_isReal x i]
  coeff p := U (F.coeff p)
  summable_norm_sq := by simpa only [U.norm_map] using F.summable_norm_sq
  eval_inner u x i := by
    have hinner : ∀ w : ℌ₁, ⟪u, U w⟫_ℂ = ⟪U.symm u, w⟫_ℂ := fun w => by
      rw [← U.inner_map_map (U.symm u) w, U.apply_symm_apply]
    have hlp : (⟨fun p => ⟪u, U (F.coeff p)⟫_ℂ,
        memℓp_inner_coeff (by simpa only [U.norm_map] using F.summable_norm_sq) u⟩ : SobolevL2) =
        ⟨fun p => ⟪U.symm u, F.coeff p⟫_ℂ, memℓp_inner_coeff F.summable_norm_sq (U.symm u)⟩ := by
      ext p; exact hinner (F.coeff p)
    rw [hlp, F.eval_inner (U.symm u) x i, hinner]

lemma mapUnitary_fieldLp {ℌ₁ ℌ₂ : Type*} [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    {J₁ : Conjugation ℌ₁} {J₂ : Conjugation ℌ₂}
    (F : SmoothFieldFamily ℌ₁ J₁ n_e hn) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂)
    (hUJ : ∀ x : ℌ₁, J₂.toEquiv (U x) = U (J₁.toEquiv x))
    {ι : Type*} (b₁ : HilbertBasis ι ℂ ℌ₁) (b₂ : HilbertBasis ι ℂ ℌ₂)
    (hb : ∀ a : ι, b₂ a = U (b₁ a)) :
    (F.mapUnitary U hUJ).fieldLp b₂ = F.fieldLp b₁ := by
  have hmc : (F.mapUnitary U hUJ).modeCoeff b₂ = F.modeCoeff b₁ := by
    funext a; ext p
    change ⟪b₂ a, U (F.coeff p)⟫_ℂ = ⟪b₁ a, F.coeff p⟫_ℂ
    rw [hb a, U.inner_map_map]
  unfold fieldLp sobolevSeries hilbertGaussianSeries
  simp_rw [hmc]

/-- Block-left embedding of a `SmoothFieldFamily` on `H₁` into `ℌ` via `E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ`. -/
def mapBlockLeft {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {J₁ : Conjugation H₁} {J : Conjugation ℌ}
    (F₁ : SmoothFieldFamily H₁ J₁ n_e hn) (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hEJ : ∀ x : H₁, J.toEquiv (E (WithLp.toLp 2 (x, 0))) = E (WithLp.toLp 2 (J₁.toEquiv x, 0))) :
    SmoothFieldFamily ℌ J n_e hn where
  vec x i := E (WithLp.toLp 2 (F₁.vec x i, 0))
  vec_isReal x i := by
    change J.toEquiv (E (WithLp.toLp 2 (F₁.vec x i, 0))) = E (WithLp.toLp 2 (F₁.vec x i, 0))
    rw [hEJ, F₁.vec_isReal x i]
  coeff p := E (WithLp.toLp 2 (F₁.coeff p, 0))
  summable_norm_sq := by
    refine F₁.summable_norm_sq.congr fun p => ?_
    rw [E.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖F₁.coeff p‖ ^ 2 = ‖F₁.coeff p‖ ^ 2 + ‖(0 : H₂)‖ ^ 2
    simp
  eval_inner u x i := by
    have hinner : ∀ w : H₁, ⟪u, E (WithLp.toLp 2 (w, 0))⟫_ℂ = ⟪(E.symm u).ofLp.1, w⟫_ℂ := fun w => by
      rw [← E.symm.inner_map_map, E.symm_apply_apply]
      change ⟪(E.symm u).ofLp.1, w⟫_ℂ + ⟪(E.symm u).ofLp.2, (0 : H₂)⟫_ℂ = _
      rw [inner_zero_right, add_zero]
    have hlp : (⟨fun p => ⟪u, E (WithLp.toLp 2 (F₁.coeff p, 0))⟫_ℂ,
        memℓp_inner_coeff (by
          refine F₁.summable_norm_sq.congr fun p => ?_
          rw [E.norm_map, WithLp.prod_norm_sq_eq_of_L2]
          change ‖F₁.coeff p‖ ^ 2 = ‖F₁.coeff p‖ ^ 2 + ‖(0 : H₂)‖ ^ 2; simp) u⟩ :
        SobolevL2) =
        ⟨fun p => ⟪(E.symm u).ofLp.1, F₁.coeff p⟫_ℂ, memℓp_inner_coeff F₁.summable_norm_sq (E.symm u).ofLp.1⟩ := by
      ext p; exact hinner (F₁.coeff p)
    rw [hlp, F₁.eval_inner (E.symm u).ofLp.1 x i, hinner]

/-- Block-right embedding of a `SmoothFieldFamily` on `H₂` into `ℌ` via `E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ`. -/
def mapBlockRight {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {J₂ : Conjugation H₂} {J : Conjugation ℌ}
    (F₂ : SmoothFieldFamily H₂ J₂ n_e hn) (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hEJ : ∀ x : H₂, J.toEquiv (E (WithLp.toLp 2 (0, x))) = E (WithLp.toLp 2 (0, J₂.toEquiv x))) :
    SmoothFieldFamily ℌ J n_e hn where
  vec x i := E (WithLp.toLp 2 (0, F₂.vec x i))
  vec_isReal x i := by
    change J.toEquiv (E (WithLp.toLp 2 (0, F₂.vec x i))) = E (WithLp.toLp 2 (0, F₂.vec x i))
    rw [hEJ, F₂.vec_isReal x i]
  coeff p := E (WithLp.toLp 2 (0, F₂.coeff p))
  summable_norm_sq := by
    refine F₂.summable_norm_sq.congr fun p => ?_
    rw [E.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖F₂.coeff p‖ ^ 2 = ‖(0 : H₁)‖ ^ 2 + ‖F₂.coeff p‖ ^ 2
    simp
  eval_inner u x i := by
    have hinner : ∀ w : H₂, ⟪u, E (WithLp.toLp 2 (0, w))⟫_ℂ = ⟪(E.symm u).ofLp.2, w⟫_ℂ := fun w => by
      rw [← E.symm.inner_map_map, E.symm_apply_apply]
      change ⟪(E.symm u).ofLp.1, (0 : H₁)⟫_ℂ + ⟪(E.symm u).ofLp.2, w⟫_ℂ = _
      rw [inner_zero_right, zero_add]
    have hlp : (⟨fun p => ⟪u, E (WithLp.toLp 2 (0, F₂.coeff p))⟫_ℂ,
        memℓp_inner_coeff (by
          refine F₂.summable_norm_sq.congr fun p => ?_
          rw [E.norm_map, WithLp.prod_norm_sq_eq_of_L2]
          change ‖F₂.coeff p‖ ^ 2 = ‖(0 : H₁)‖ ^ 2 + ‖F₂.coeff p‖ ^ 2; simp) u⟩ :
        SobolevL2) =
        ⟨fun p => ⟪(E.symm u).ofLp.2, F₂.coeff p⟫_ℂ, memℓp_inner_coeff F₂.summable_norm_sq (E.symm u).ofLp.2⟩ := by
      ext p; exact hinner (F₂.coeff p)
    rw [hlp, F₂.eval_inner (E.symm u).ofLp.2 x i, hinner]

/-- Q-space pullback identity for `mapBlockLeft`: `((F₁.mapBlockLeft E).fieldLp b) q = (F₁.fieldLp b₁) (q ∘ Sum.inl)` a.e. -/
theorem mapBlockLeft_fieldLp_ae {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {J₁ : Conjugation H₁} {J : Conjugation ℌ}
    (F₁ : SmoothFieldFamily H₁ J₁ n_e hn) (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hEJ : ∀ x : H₁, J.toEquiv (E (WithLp.toLp 2 (x, 0))) = E (WithLp.toLp 2 (J₁.toEquiv x, 0)))
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j))) :
    ((F₁.mapBlockLeft E hEJ).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => (F₁.fieldLp b₁ : QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)) := by
  have hmp : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
      (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
    (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
      (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
  have hmc_inl : ∀ i : ι₁, (F₁.mapBlockLeft E hEJ).modeCoeff b (Sum.inl i) = F₁.modeCoeff b₁ i := fun i => by
    ext p
    change ⟪b (Sum.inl i), E (WithLp.toLp 2 (F₁.coeff p, 0))⟫_ℂ = ⟪b₁ i, F₁.coeff p⟫_ℂ
    rw [hE_inl i, E.inner_map_map]
    change ⟪b₁ i, F₁.coeff p⟫_ℂ + ⟪(0 : H₂), (0 : H₂)⟫_ℂ = _
    rw [inner_zero_right, add_zero]
  have hmc_inr : ∀ j : ι₂, (F₁.mapBlockLeft E hEJ).modeCoeff b (Sum.inr j) = 0 := fun j => by
    ext p
    change ⟪b (Sum.inr j), E (WithLp.toLp 2 (F₁.coeff p, 0))⟫_ℂ = 0
    rw [hE_inr j, E.inner_map_map]
    change ⟪(0 : H₁), F₁.coeff p⟫_ℂ + ⟪b₂ j, (0 : H₂)⟫_ℂ = 0
    rw [inner_zero_left, inner_zero_right, add_zero]
  have hser : (F₁.mapBlockLeft E hEJ).sobolevSeries b = qPullback (ι₂ := ι₂) (F₁.sobolevSeries b₁) := by
    have hsum1 : HasSum (fun i : ι₁ => coordSmulLp (ι := ι₁ ⊕ ι₂) (Sum.inl i) (F₁.modeCoeff b₁ i))
        (qPullback (ι₂ := ι₂) (F₁.sobolevSeries b₁)) := by
      have hmap := (hasSum_hilbertGaussianSeries (F₁.summable_modeCoeff_norm_sq b₁)).map
        (qPullbackIsometry (ι₁ := ι₁) (ι₂ := ι₂) SobolevL2).toLinearMap
        (qPullbackIsometry (ι₁ := ι₁) (ι₂ := ι₂) SobolevL2).continuous
      refine hmap.congr_fun fun i => ?_
      apply Lp.ext
      filter_upwards [qPullback_coeFn (ι₂ := ι₂) (coordSmulLp i (F₁.modeCoeff b₁ i)),
        hmp.quasiMeasurePreserving.ae (coordSmulLp_coeFn i (F₁.modeCoeff b₁ i)),
        coordSmulLp_coeFn (ι := ι₁ ⊕ ι₂) (Sum.inl i) (F₁.modeCoeff b₁ i)] with q h1 h2 h3
      change (coordSmulLp (ι := ι₁ ⊕ ι₂) (Sum.inl i) (F₁.modeCoeff b₁ i) : QSpace (ι₁ ⊕ ι₂) → SobolevL2) q =
        (qPullback (ι₂ := ι₂) (coordSmulLp i (F₁.modeCoeff b₁ i)) : QSpace (ι₁ ⊕ ι₂) → SobolevL2) q
      rw [h1, h2, h3]
    have hsum2 : HasSum (fun x : ι₁ ⊕ ι₂ =>
        coordSmulLp (ι := ι₁ ⊕ ι₂) x ((F₁.mapBlockLeft E hEJ).modeCoeff b x))
        (qPullback (ι₂ := ι₂) (F₁.sobolevSeries b₁)) :=
      hasSum_sum_of_inr_zero (hsum1.congr_fun fun i => by rw [hmc_inl i]) fun j => by
        rw [hmc_inr j, coordSmulLp_zero]
    exact (hasSum_hilbertGaussianSeries ((F₁.mapBlockLeft E hEJ).summable_modeCoeff_norm_sq b)).unique hsum2
  filter_upwards [(F₁.mapBlockLeft E hEJ).fieldLp_coeFn b,
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp SobolevL2 2 (qMeasure (ι₁ ⊕ ι₂)) =>
      (u : QSpace (ι₁ ⊕ ι₂) → SobolevL2)) hser),
    qPullback_coeFn (ι₂ := ι₂) (F₁.sobolevSeries b₁),
    hmp.quasiMeasurePreserving.ae (F₁.fieldLp_coeFn b₁)] with q h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Q-space pullback identity for `mapBlockRight`: `((F₂.mapBlockRight E).fieldLp b) q = (F₂.fieldLp b₂) (q ∘ Sum.inr)` a.e. -/
theorem mapBlockRight_fieldLp_ae {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {J₂ : Conjugation H₂} {J : Conjugation ℌ}
    (F₂ : SmoothFieldFamily H₂ J₂ n_e hn) (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hEJ : ∀ x : H₂, J.toEquiv (E (WithLp.toLp 2 (0, x))) = E (WithLp.toLp 2 (0, J₂.toEquiv x)))
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j))) :
    ((F₂.mapBlockRight E hEJ).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => (F₂.fieldLp b₂ : QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j)) := by
  let π₂ : QSpace (ι₁ ⊕ ι₂) → QSpace ι₂ := fun q j => q (Sum.inr j)
  have hmp : MeasurePreserving π₂ (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₂) :=
    (MeasureTheory.measurePreserving_snd (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
      (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
  let pbRightFun : Lp SobolevL2 2 (qMeasure ι₂) → Lp SobolevL2 2 (qMeasure (ι₁ ⊕ ι₂)) := fun f =>
    ((Lp.memLp f).comp_measurePreserving hmp).toLp ((f : QSpace ι₂ → SobolevL2) ∘ π₂)
  have hpb_coe : ∀ f : Lp SobolevL2 2 (qMeasure ι₂),
      (pbRightFun f : QSpace (ι₁ ⊕ ι₂) → SobolevL2) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
        fun q => (f : QSpace ι₂ → SobolevL2) (π₂ q) := fun f =>
    ((Lp.memLp f).comp_measurePreserving hmp).coeFn_toLp
  let pbRight : Lp SobolevL2 2 (qMeasure ι₂) →ₗᵢ[ℂ] Lp SobolevL2 2 (qMeasure (ι₁ ⊕ ι₂)) :=
    { toFun := pbRightFun
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hpb_coe (f + g), Lp.coeFn_add (pbRightFun f) (pbRightFun g),
          hpb_coe f, hpb_coe g, hmp.quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hpb_coe (c • f), Lp.coeFn_smul c (pbRightFun f),
          hpb_coe f, hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with q h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
      norm_map' := fun f => by
        have hsq : ENNReal.ofReal (‖pbRightFun f‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
          rw [lp_norm_sq_eq_lintegral_normed, lp_norm_sq_eq_lintegral_normed,
            lintegral_congr_ae (by filter_upwards [hpb_coe f] with q hq; rw [hq])]
          have hmeas : AEMeasurable (fun q₂ : QSpace ι₂ => ENNReal.ofReal (‖(f : QSpace ι₂ → SobolevL2) q₂‖ ^ 2)) (qMeasure ι₂) :=
            ((Lp.aestronglyMeasurable f).norm.pow 2).aemeasurable.ennreal_ofReal
          have hmeas' : AEMeasurable (fun q₂ : QSpace ι₂ => ENNReal.ofReal (‖(f : QSpace ι₂ → SobolevL2) q₂‖ ^ 2))
              (Measure.map π₂ (qMeasure (ι₁ ⊕ ι₂))) := by
            rw [hmp.map_eq]; exact hmeas
          have hlm := lintegral_map' hmeas' hmp.measurable.aemeasurable
          rw [hmp.map_eq] at hlm
          exact hlm.symm
        have hreal := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 hsq
        change ‖pbRightFun f‖ = ‖f‖
        nlinarith [norm_nonneg (pbRightFun f), norm_nonneg f] }
  have hmc_inl : ∀ i : ι₁, (F₂.mapBlockRight E hEJ).modeCoeff b (Sum.inl i) = 0 := fun i => by
    ext p
    change ⟪b (Sum.inl i), E (WithLp.toLp 2 (0, F₂.coeff p))⟫_ℂ = 0
    rw [hE_inl i, E.inner_map_map]
    change ⟪b₁ i, (0 : H₁)⟫_ℂ + ⟪(0 : H₂), F₂.coeff p⟫_ℂ = 0
    rw [inner_zero_left, inner_zero_right, add_zero]
  have hmc_inr : ∀ j : ι₂, (F₂.mapBlockRight E hEJ).modeCoeff b (Sum.inr j) = F₂.modeCoeff b₂ j := fun j => by
    ext p
    change ⟪b (Sum.inr j), E (WithLp.toLp 2 (0, F₂.coeff p))⟫_ℂ = ⟪b₂ j, F₂.coeff p⟫_ℂ
    rw [hE_inr j, E.inner_map_map]
    change ⟪(0 : H₁), (0 : H₁)⟫_ℂ + ⟪b₂ j, F₂.coeff p⟫_ℂ = _
    rw [inner_zero_left, zero_add]
  have hser : (F₂.mapBlockRight E hEJ).sobolevSeries b = pbRight (F₂.sobolevSeries b₂) := by
    have hsum1 : HasSum (fun j : ι₂ => coordSmulLp (ι := ι₁ ⊕ ι₂) (Sum.inr j) (F₂.modeCoeff b₂ j))
        (pbRight (F₂.sobolevSeries b₂)) := by
      have hmap := (hasSum_hilbertGaussianSeries (F₂.summable_modeCoeff_norm_sq b₂)).map
        pbRight.toLinearMap pbRight.continuous
      refine hmap.congr_fun fun j => ?_
      apply Lp.ext
      filter_upwards [hpb_coe (coordSmulLp j (F₂.modeCoeff b₂ j)),
        hmp.quasiMeasurePreserving.ae (coordSmulLp_coeFn j (F₂.modeCoeff b₂ j)),
        coordSmulLp_coeFn (ι := ι₁ ⊕ ι₂) (Sum.inr j) (F₂.modeCoeff b₂ j)] with q h1 h2 h3
      change (coordSmulLp (ι := ι₁ ⊕ ι₂) (Sum.inr j) (F₂.modeCoeff b₂ j) : QSpace (ι₁ ⊕ ι₂) → SobolevL2) q =
        (pbRightFun (coordSmulLp j (F₂.modeCoeff b₂ j)) : QSpace (ι₁ ⊕ ι₂) → SobolevL2) q
      rw [h1, h2, h3]
    have hsum2 : HasSum (fun x : ι₁ ⊕ ι₂ =>
        coordSmulLp (ι := ι₁ ⊕ ι₂) x ((F₂.mapBlockRight E hEJ).modeCoeff b x))
        (pbRight (F₂.sobolevSeries b₂)) :=
      hasSum_sum_of_inl_zero (fun i => by rw [hmc_inl i, coordSmulLp_zero])
        (hsum1.congr_fun fun j => by rw [hmc_inr j])
    exact (hasSum_hilbertGaussianSeries ((F₂.mapBlockRight E hEJ).summable_modeCoeff_norm_sq b)).unique hsum2
  filter_upwards [(F₂.mapBlockRight E hEJ).fieldLp_coeFn b,
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp SobolevL2 2 (qMeasure (ι₁ ⊕ ι₂)) =>
      (u : QSpace (ι₁ ⊕ ι₂) → SobolevL2)) hser),
    hpb_coe (F₂.sobolevSeries b₂),
    hmp.quasiMeasurePreserving.ae (F₂.fieldLp_coeFn b₂)] with q h1 h2 h3 h4
  rw [h1, h2]
  change sobolevRealEmbed n_e hn ((pbRightFun (F₂.sobolevSeries b₂) : QSpace (ι₁ ⊕ ι₂) → SobolevL2) q) = _
  rw [h3, h4]

/-- Explicit finite-sum formula for `F.fieldLp b` in any finite Hilbert basis `[Fintype ι]`. -/
theorem fieldLp_finite_ae (F : SmoothFieldFamily ℌ J n_e hn) {ι : Type*} [Fintype ι]
    (b : HilbertBasis ι ℂ ℌ) :
    ∀ᵐ q ∂qMeasure ι, ∀ (x : closedCenteredCube n_e) (i : Fin 3),
      ((F.fieldLp b : QSpace ι → FieldContSpace n_e) q x) i =
        ∑ a : ι, q a * (⟪b a, F.vec x.1 i⟫_ℂ).re := by
  have hsum : F.sobolevSeries b = ∑ a : ι, coordSmulLp a (F.modeCoeff b a) :=
    tsum_fintype _
  have hsum_ae : ∀ S : Finset ι,
      ((∑ a ∈ S, coordSmulLp a (F.modeCoeff b a) : Lp SobolevL2 2 (qMeasure ι)) : QSpace ι → SobolevL2) =ᵐ[qMeasure ι]
        fun q => ∑ a ∈ S, (q a : ℂ) • F.modeCoeff b a := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero SobolevL2 2 (qMeasure ι)).trans (ae_of_all _ fun _ => rfl)
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (coordSmulLp a (F.modeCoeff b a)) (∑ a' ∈ S, coordSmulLp a' (F.modeCoeff b a')),
        coordSmulLp_coeFn a (F.modeCoeff b a), ih] with q h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
  filter_upwards [F.fieldLp_coeFn b, hsum ▸ hsum_ae Finset.univ] with q h1 h2 x i
  rw [h1, h2, map_sum, ContinuousMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sobolevRealEmbed_ofReal_smul]
  change q a * (sobolevEmbed n_e hn (F.modeCoeff b a) x i).re = _
  unfold modeCoeff
  rw [F.eval_inner (b a) x i]

end SmoothFieldFamily

end SmoothFieldFramework

/-! ### Section 4: Concrete Continuum, Cell, Remainder, and Torus Smooth Field Families -/

section ConcreteSmoothFields

open scoped ContDiff

/-! #### Part 4.1: Cube Volume, Cutoff Constants, and `oneSubLapComb` Pointwise Bounds -/

lemma volume_closedCenteredCube {W : ℝ} (hW : 0 ≤ W) :
    volume (closedCenteredCube W) = ENNReal.ofReal (W ^ 3) := by
  rw [closedCenteredCube_eq_preimage_pi]
  change volume (WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 3 => Set.Icc (-W / 2) (W / 2))) = _
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 3 => Set.Icc (-W / 2) (W / 2)) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_three]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1; ring

/-- Universal uniform bound `M₂ ≥ 0` on `|∂_r² χ_W(x)|` independent of `W, r, x`. -/
def sobM2 : ℝ := Classical.choose exists_cutoff3DDeriv2_bound

lemma sobM2_nonneg : 0 ≤ sobM2 := (Classical.choose_spec exists_cutoff3DDeriv2_bound).1

lemma abs_cutoff3DDeriv2_le (W : ℝ) (r : Fin 3) (x : Vec3) : |cutoff3DDeriv2 W r x| ≤ sobM2 :=
  (Classical.choose_spec exists_cutoff3DDeriv2_bound).2 W r x

/-- Universal constant `C_cut > 0` in the pointwise `(1 - Δ)(χ_W ·)` squared-norm bound. -/
def sobCutConst : ℝ := 7 * max ((1 + 3 * sobM2) ^ 2) (128 ^ 2)

lemma sobCutConst_pos : 0 < sobCutConst := by
  unfold sobCutConst
  have h : (0 : ℝ) < 128 ^ 2 := by norm_num
  have hm : (128 : ℝ) ^ 2 ≤ max ((1 + 3 * sobM2) ^ 2) (128 ^ 2) := le_max_right _ _
  linarith

/-- Algebraic `(1 - Δ)(χ_W ·)` combination of value `u0`, first partials `u1`, second partials `u2`. -/
def oneSubLapComb (W : ℝ) (x : Vec3) (u0 : ℂ) (u1 u2 : Fin 3 → ℂ) : ℂ :=
  (cutoff3D W x : ℂ) * u0 -
    ∑ r : Fin 3,
      ((cutoff3DDeriv2 W r x : ℂ) * u0 +
        2 * (cutoff3DDeriv W r x : ℂ) * u1 r +
        (cutoff3D W x : ℂ) * u2 r)

lemma oneSubLapCutoff_eq_oneSubLapComb (W : ℝ) (u : Vec3 → ℂ) (x : Vec3) :
    oneSubLapCutoff W u x =
      oneSubLapComb W x (u x) (fun r => coordDeriv r u x) (fun r => coordDeriv2 r u x) := rfl

lemma oneSubLapComb_sub (W : ℝ) (x : Vec3) (u0 v0 : ℂ) (u1 v1 u2 v2 : Fin 3 → ℂ) :
    oneSubLapComb W x (u0 - v0) (fun r => u1 r - v1 r) (fun r => u2 r - v2 r) =
      oneSubLapComb W x u0 u1 u2 - oneSubLapComb W x v0 v1 v2 := by
  unfold oneSubLapComb
  simp only [Fin.sum_univ_three]
  ring

lemma oneSubLapComb_add (W : ℝ) (x : Vec3) (u0 v0 : ℂ) (u1 v1 u2 v2 : Fin 3 → ℂ) :
    oneSubLapComb W x (u0 + v0) (fun r => u1 r + v1 r) (fun r => u2 r + v2 r) =
      oneSubLapComb W x u0 u1 u2 + oneSubLapComb W x v0 v1 v2 := by
  unfold oneSubLapComb
  simp only [Fin.sum_univ_three]
  ring

lemma oneSubLapComb_smul (W : ℝ) (x : Vec3) (c : ℂ) (u0 : ℂ) (u1 u2 : Fin 3 → ℂ) :
    oneSubLapComb W x (c * u0) (fun r => c * u1 r) (fun r => c * u2 r) =
      c * oneSubLapComb W x u0 u1 u2 := by
  unfold oneSubLapComb
  simp only [Fin.sum_univ_three]
  ring

lemma oneSubLapComb_zero (W : ℝ) (x : Vec3) :
    oneSubLapComb W x 0 (fun _ => 0) (fun _ => 0) = 0 := by
  unfold oneSubLapComb; simp

lemma norm_sq_oneSubLapComb_le (W : ℝ) (x : Vec3) (u0 : ℂ) (u1 u2 : Fin 3 → ℂ) :
    ‖oneSubLapComb W x u0 u1 u2‖ ^ 2 ≤
      sobCutConst * (‖u0‖ ^ 2 + ∑ r : Fin 3, ‖u1 r‖ ^ 2 + ∑ r : Fin 3, ‖u2 r‖ ^ 2) := by
  set M := max ((1 + 3 * sobM2) ^ 2) (128 ^ 2)
  have hM1 : (1 + 3 * sobM2) ^ 2 ≤ M := le_max_left _ _
  have hM2 : (128 : ℝ) ^ 2 ≤ M := le_max_right _ _
  have hM3 : (1 : ℝ) ≤ M := (by norm_num : (1 : ℝ) ≤ 128 ^ 2).trans hM2
  have hM_nn : 0 ≤ M := by linarith
  set c0 : ℝ := cutoff3D W x - ∑ r : Fin 3, cutoff3DDeriv2 W r x
  have heq : oneSubLapComb W x u0 u1 u2 =
      (c0 : ℂ) * u0 +
        ((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0 +
        ((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1 +
        ((-2 * cutoff3DDeriv W 2 x : ℝ) : ℂ) * u1 2 +
        ((-cutoff3D W x : ℝ) : ℂ) * u2 0 +
        ((-cutoff3D W x : ℝ) : ℂ) * u2 1 +
        ((-cutoff3D W x : ℝ) : ℂ) * u2 2 := by
    unfold oneSubLapComb
    simp only [c0, Fin.sum_univ_three]
    push_cast; ring
  have hc0 : |c0| ≤ 1 + 3 * sobM2 := by
    have hsum : |∑ r : Fin 3, cutoff3DDeriv2 W r x| ≤ 3 * sobM2 := by
      calc |∑ r : Fin 3, cutoff3DDeriv2 W r x|
          ≤ ∑ r : Fin 3, |cutoff3DDeriv2 W r x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin 3, sobM2 := Finset.sum_le_sum fun r _ => abs_cutoff3DDeriv2_le W r x
        _ = 3 * sobM2 := by simp
    calc |cutoff3D W x - ∑ r : Fin 3, cutoff3DDeriv2 W r x|
        ≤ |cutoff3D W x| + |∑ r : Fin 3, cutoff3DDeriv2 W r x| := abs_sub _ _
      _ ≤ 1 + 3 * sobM2 := add_le_add (abs_cutoff3D_le_one W x) hsum
  let t : Fin 7 → ℝ := ![
    ‖(c0 : ℂ) * u0‖,
    ‖((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0‖,
    ‖((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1‖,
    ‖((-2 * cutoff3DDeriv W 2 x : ℝ) : ℂ) * u1 2‖,
    ‖((-cutoff3D W x : ℝ) : ℂ) * u2 0‖,
    ‖((-cutoff3D W x : ℝ) : ℂ) * u2 1‖,
    ‖((-cutoff3D W x : ℝ) : ℂ) * u2 2‖]
  have htri : ‖oneSubLapComb W x u0 u1 u2‖ ≤ ∑ k : Fin 7, t k := by
    rw [heq, Fin.sum_univ_seven]
    dsimp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := norm_add_le ((c0 : ℂ) * u0 + ((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0 +
      ((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1 + ((-2 * cutoff3DDeriv W 2 x : ℝ) : ℂ) * u1 2 +
      ((-cutoff3D W x : ℝ) : ℂ) * u2 0 + ((-cutoff3D W x : ℝ) : ℂ) * u2 1)
      (((-cutoff3D W x : ℝ) : ℂ) * u2 2)
    have h2 := norm_add_le ((c0 : ℂ) * u0 + ((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0 +
      ((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1 + ((-2 * cutoff3DDeriv W 2 x : ℝ) : ℂ) * u1 2 +
      ((-cutoff3D W x : ℝ) : ℂ) * u2 0)
      (((-cutoff3D W x : ℝ) : ℂ) * u2 1)
    have h3 := norm_add_le ((c0 : ℂ) * u0 + ((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0 +
      ((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1 + ((-2 * cutoff3DDeriv W 2 x : ℝ) : ℂ) * u1 2)
      (((-cutoff3D W x : ℝ) : ℂ) * u2 0)
    have h4 := norm_add_le ((c0 : ℂ) * u0 + ((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0 +
      ((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1)
      (((-2 * cutoff3DDeriv W 2 x : ℝ) : ℂ) * u1 2)
    have h5 := norm_add_le ((c0 : ℂ) * u0 + ((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0)
      (((-2 * cutoff3DDeriv W 1 x : ℝ) : ℂ) * u1 1)
    have h6 := norm_add_le ((c0 : ℂ) * u0) (((-2 * cutoff3DDeriv W 0 x : ℝ) : ℂ) * u1 0)
    linarith
  have hcs : (∑ k : Fin 7, t k) ^ 2 ≤ 7 * ∑ k : Fin 7, (t k) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 7 => (1 : ℝ)) t
    simpa using h
  have ht0 : (t 0) ^ 2 ≤ M * ‖u0‖ ^ 2 := by
    dsimp only [t, Matrix.cons_val_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) hc0 2).trans hM1) (sq_nonneg _)
  have ht1 : ∀ r : Fin 3, ‖((-2 * cutoff3DDeriv W r x : ℝ) : ℂ) * u1 r‖ ^ 2 ≤ M * ‖u1 r‖ ^ 2 := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have habs : |-2 * cutoff3DDeriv W r x| ≤ 128 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_cutoff3DDeriv_le W r x]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hM2) (sq_nonneg _)
  have ht2 : ∀ r : Fin 3, ‖((-cutoff3D W x : ℝ) : ℂ) * u2 r‖ ^ 2 ≤ M * ‖u2 r‖ ^ 2 := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, mul_pow]
    have h1 : |cutoff3D W x| ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_cutoff3D_le_one W x) 2
      simpa using this
    exact mul_le_mul_of_nonneg_right (h1.trans hM3) (sq_nonneg _)
  have hsum7 : ∑ k : Fin 7, (t k) ^ 2 ≤
      M * (‖u0‖ ^ 2 + ∑ r : Fin 3, ‖u1 r‖ ^ 2 + ∑ r : Fin 3, ‖u2 r‖ ^ 2) := by
    rw [Fin.sum_univ_seven, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := ht0
    have h10 := ht1 0; have h11 := ht1 1; have h12 := ht1 2
    have h20 := ht2 0; have h21 := ht2 1; have h22 := ht2 2
    dsimp only [t, Matrix.cons_val_zero] at h0
    linarith
  calc ‖oneSubLapComb W x u0 u1 u2‖ ^ 2
      ≤ (∑ k : Fin 7, t k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 7 * ∑ k : Fin 7, (t k) ^ 2 := hcs
    _ ≤ 7 * (M * (‖u0‖ ^ 2 + ∑ r : Fin 3, ‖u1 r‖ ^ 2 + ∑ r : Fin 3, ‖u2 r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum7 (by norm_num)
    _ = sobCutConst * (‖u0‖ ^ 2 + ∑ r : Fin 3, ‖u1 r‖ ^ 2 + ∑ r : Fin 3, ‖u2 r‖ ^ 2) := by
        unfold sobCutConst; ring

private lemma continuous_cutoff3D (W : ℝ) : Continuous (cutoff3D W) :=
  continuous_finsetProd _ fun r _ =>
    (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)

private lemma continuous_cutoff3DDeriv (W : ℝ) (r : Fin 3) : Continuous (cutoff3DDeriv W r) := by
  unfold cutoff3DDeriv
  exact (((contDiff_cutoff1D W).continuous_deriv (by simp)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)).mul
    (continuous_finsetProd _ fun j _ =>
      (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))

private lemma continuous_cutoff3DDeriv2 (W : ℝ) (r : Fin 3) : Continuous (cutoff3DDeriv2 W r) := by
  unfold cutoff3DDeriv2
  have hcd1 : ContDiff ℝ (2 : ℕ) (deriv (cutoff1D W)) := by
    have heq : deriv (cutoff1D W) = fun t => fderiv ℝ (cutoff1D W) t 1 := funext fun t =>
      (((contDiff_cutoff1D W).differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    exact ((contDiff_cutoff1D W).fderiv_right (m := (2 : ℕ)) (by simp)).clm_apply contDiff_const
  exact ((hcd1.continuous_deriv (by norm_num)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r)).mul
    (continuous_finsetProd _ fun j _ =>
      (contDiff_cutoff1D W).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j))

lemma multiDeg_single_one (r : Fin 3) : multiDeg (Pi.single r 1) ≤ 2 := by
  unfold multiDeg; fin_cases r <;> simp

lemma multiDeg_single_two (r : Fin 3) : multiDeg (Pi.single r 2) ≤ 2 := by
  unfold multiDeg; fin_cases r <;> simp

private lemma kPow_zero (k : Vec3) : kPow 0 k = 1 := by
  simp [kPow]

lemma kPow_single_one (r : Fin 3) (k : Vec3) :
    kPow (Pi.single r 1) k = -Complex.I * (k r : ℂ) := by
  unfold kPow; fin_cases r <;> simp [Fin.prod_univ_three]

lemma kPow_single_two (r : Fin 3) (k : Vec3) :
    kPow (Pi.single r 2) k = (-Complex.I * (k r : ℂ)) ^ 2 := by
  unfold kPow; fin_cases r <;> simp [Fin.prod_univ_three]

/-! #### Part 4.2: Exponential and Polymorphic Fourier-Integral Calculus on `BallRegion` -/

private lemma hasFDerivAt_const_mul_complex {f : Vec3 → ℂ} {f' : Vec3 →L[ℝ] ℂ} {x : Vec3}
    (hf : HasFDerivAt f f' x) (c : ℂ) :
    HasFDerivAt (fun y : Vec3 => c * f y) (c • f') x := by
  let Lc : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hcomp := Lc.hasFDerivAt.comp x hf
  have hder : Lc.comp f' = c • f' := by
    ext w
    change c * f' w = c * f' w
    rfl
  rw [hder] at hcomp
  exact hcomp

private lemma hasFDerivAt_exp_neg_I_inner_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (k : Vec3) (v : E) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) • v)
      (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((innerSL ℝ k).smulRight ((-Complex.I) • v))) x := by
  have h1 : HasFDerivAt (fun y : Vec3 => (⟪k, y⟫_ℝ : ℂ)) (Complex.ofRealCLM.comp (innerSL ℝ k)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Vec3 => -Complex.I * (⟪k, y⟫_ℝ : ℂ))
      ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k))) x :=
    hasFDerivAt_const_mul_complex h1 (-Complex.I)
  have h3 : HasFDerivAt (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)))
      ((Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) •
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k)))) x := by
    have hexp := ((Complex.hasDerivAt_exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))).hasFDerivAt).restrictScalars ℝ
    have hcomp := hexp.comp x h2
    have hder : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)))).restrictScalars ℝ).comp
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k))) =
        (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) • ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k))) := by
      ext w
      change (-Complex.I * (⟪k, w⟫_ℝ : ℂ)) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (-Complex.I * (⟪k, w⟫_ℝ : ℂ))
      ring
    rw [hder] at hcomp
    exact hcomp
  let Lv : ℂ →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have h4 := Lv.hasFDerivAt.comp x h3
  have hder4 : Lv.comp ((Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) •
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ k)))) =
      Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((innerSL ℝ k).smulRight ((-Complex.I) • v)) := by
    ext w
    change (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (-Complex.I * (⟪k, w⟫_ℝ : ℂ))) • v =
      Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • (⟪k, w⟫_ℝ • ((-Complex.I) • v))
    have hsm : ⟪k, w⟫_ℝ • ((-Complex.I) • v) = ((⟪k, w⟫_ℝ : ℂ) * (-Complex.I)) • v := by
      rw [← algebraMap_smul ℂ ⟪k, w⟫_ℝ, smul_smul]; rfl
    rw [hsm, smul_smul]
    congr 1; ring
  rw [hder4] at h4
  exact h4

private lemma inner_stdBasis_right (k : Vec3) (r : Fin 3) : ⟪k, stdBasis r⟫_ℝ = k r := by
  rw [PiLp.inner_apply, Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hne; simp [stdBasis, hne]
  · intro habs; exact absurd (Finset.mem_univ r) habs

private lemma contDiff_two_exp_neg_I_inner (k : Vec3) :
    ContDiff ℝ 2 (fun x : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
  have hlin : ContDiff ℝ 2 (fun x : Vec3 => -Complex.I * (⟪k, x⟫_ℝ : ℂ)) :=
    contDiff_const.mul ((Complex.ofRealCLM.comp (innerSL ℝ k)).contDiff)
  exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := (2 : ℕ))).restrict_scalars ℝ).comp hlin

private lemma coordDeriv_exp_neg_I_inner (k : Vec3) (r : Fin 3) (x : Vec3) :
    coordDeriv r (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) x =
      (-Complex.I * (k r : ℂ)) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
  rw [coordDeriv_eq_fderiv ((contDiff_two_exp_neg_I_inner k).of_le (by norm_num)) r x]
  have hfd := hasFDerivAt_exp_neg_I_inner_smul (E := ℂ) k (1 : ℂ) x
  simp only [smul_eq_mul, mul_one] at hfd
  rw [hfd.fderiv]
  change Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (⟪k, stdBasis r⟫_ℝ • (-Complex.I)) = _
  rw [inner_stdBasis_right, ← Complex.coe_smul, smul_eq_mul]; ring

private lemma coordDeriv2_exp_neg_I_inner (k : Vec3) (r : Fin 3) (x : Vec3) :
    coordDeriv2 r (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) x =
      (-Complex.I * (k r : ℂ)) ^ 2 * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
  unfold coordDeriv2
  have heq : coordDeriv r (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ))) =
      fun y => (-Complex.I * (k r : ℂ)) * Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) :=
    funext (coordDeriv_exp_neg_I_inner k r)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => (-Complex.I * (k r : ℂ)) *
        Complex.exp (-Complex.I * (⟪k, WithLp.toLp 2 (Function.update x.ofLp r t)⟫_ℝ : ℂ)))
      ((-Complex.I * (k r : ℂ)) *
        ((-Complex.I * (k r : ℂ)) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)))) (x r) := by
    have hx : WithLp.toLp 2 (Function.update x.ofLp r (x r)) = x := by
      ext j; by_cases hj : j = r <;> simp [hj]
    have hfd := hasFDerivAt_exp_neg_I_inner_smul (E := ℂ) k (1 : ℂ) x
    simp only [smul_eq_mul, mul_one] at hfd
    have hline : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 (Function.update x.ofLp r t) : Vec3)) (stdBasis r) (x r) := by
      have hupd : (fun s : ℝ => (WithLp.toLp 2 (Function.update x.ofLp r s) : Vec3)) =
          fun s => WithLp.toLp 2 (Function.update x.ofLp r 0) + s • stdBasis r := by
        funext s; ext j; by_cases hj : j = r
        · subst hj; simp [stdBasis]
        · simp [stdBasis, hj]
      rw [hupd]
      simpa using ((hasDerivAt_id (x r)).smul_const (stdBasis r)).const_add
        (WithLp.toLp 2 (Function.update x.ofLp r 0))
    have hcomp := (hx ▸ hfd).comp_hasDerivAt (x r) hline
    have hmul := hcomp.const_mul (-Complex.I * (k r : ℂ))
    have hd_eq : (-Complex.I * (k r : ℂ)) *
        (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((innerSL ℝ k).smulRight (-Complex.I))) (stdBasis r) =
        (-Complex.I * (k r : ℂ)) * ((-Complex.I * (k r : ℂ)) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
      change (-Complex.I * (k r : ℂ)) *
        (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (⟪k, stdBasis r⟫_ℝ • (-Complex.I))) = _
      rw [inner_stdBasis_right, ← Complex.coe_smul, smul_eq_mul]; ring
    rw [hx, hd_eq] at hmul
    exact hmul
  rw [h1.deriv]; ring

private def fourierBallIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (G : Vec3 → E) (x : Vec3) : E :=
  ∫ k, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • G k ∂ballMeasure

private def fourierBallDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (G : Vec3 → E) (k : Vec3) : Vec3 →L[ℝ] E :=
  (innerSL ℝ k).smulRight ((-Complex.I) • G k)

private lemma norm_exp_neg_I_inner (k x : Vec3) :
    ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = (-(⟪k, x⟫_ℝ) : ℝ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_fourierBallIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {G : Vec3 → E} (hG : Integrable G ballMeasure) :
    Continuous (fourierBallIntegral G) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun k => ‖G k‖) ?_ ?_ hG.norm ?_
  · intro x
    have hc : Continuous (fun k : Vec3 => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
    exact hc.aestronglyMeasurable.smul hG.aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun k => by rw [norm_smul, norm_exp_neg_I_inner, one_mul]
  · exact ae_of_all _ fun k =>
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).smul continuous_const

private lemma norm_fourierBallDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (G : Vec3 → E) (k : Vec3) :
    ‖fourierBallDeriv G k‖ ≤ ‖k‖ * ‖G k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
  change ‖⟪k, w⟫_ℝ • ((-Complex.I) • G k)‖ ≤ ‖k‖ * ‖G k‖ * ‖w‖
  rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm k w
  have h1 := mul_le_mul_of_nonneg_right hcs (norm_nonneg (G k))
  linarith

private lemma integrable_fourierBallDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {G : Vec3 → E} (hG : Integrable G ballMeasure) :
    Integrable (fourierBallDeriv G) ballMeasure := by
  have hmeas : AEStronglyMeasurable (fourierBallDeriv G) ballMeasure := by
    have hbilin : Continuous (fun p : (Vec3 →L[ℝ] ℝ) × E => ContinuousLinearMap.smulRightL ℝ Vec3 E p.1 p.2) :=
      ((ContinuousLinearMap.smulRightL ℝ Vec3 E).continuous.comp continuous_fst).clm_apply continuous_snd
    exact hbilin.comp_aestronglyMeasurable
      ((innerSL ℝ).continuous.aestronglyMeasurable.prodMk (hG.aestronglyMeasurable.const_smul (-Complex.I)))
  refine (hG.norm.const_mul π).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
  rw [Metric.mem_ball, dist_zero_right] at hk
  exact (norm_fourierBallDeriv_le G k).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))

private lemma hasFDerivAt_fourierBallIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {G : Vec3 → E} (hG : Integrable G ballMeasure) (x₀ : Vec3) :
    HasFDerivAt (fourierBallIntegral G) (fourierBallIntegral (fourierBallDeriv G) x₀) x₀ := by
  have hG' := integrable_fourierBallDeriv hG
  have hF_meas : ∀ x : Vec3, AEStronglyMeasurable (fun k => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • G k) ballMeasure :=
    fun x =>
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul hG.aestronglyMeasurable
  have hF_int : Integrable (fun k => Complex.exp (-Complex.I * (⟪k, x₀⟫_ℝ : ℂ)) • G k) ballMeasure :=
    hG.norm.mono' (hF_meas x₀) (ae_of_all _ fun k => by rw [norm_smul, norm_exp_neg_I_inner, one_mul])
  have hF'_meas : AEStronglyMeasurable (fun k => Complex.exp (-Complex.I * (⟪k, x₀⟫_ℝ : ℂ)) • fourierBallDeriv G k) ballMeasure :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul hG'.aestronglyMeasurable
  have h_bound : ∀ᵐ k ∂ballMeasure, ∀ x ∈ (Set.univ : Set Vec3),
      ‖Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • fourierBallDeriv G k‖ ≤ π * ‖G k‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk x _
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [norm_smul, norm_exp_neg_I_inner, one_mul]
    exact (norm_fourierBallDeriv_le G k).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hG.norm.const_mul π)
    (ae_of_all _ fun k x _ => hasFDerivAt_exp_neg_I_inner_smul k (G k) x)

private lemma fderiv_fourierBallIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {G : Vec3 → E} (hG : Integrable G ballMeasure) :
    fderiv ℝ (fourierBallIntegral G) = fourierBallIntegral (fourierBallDeriv G) :=
  funext fun x => (hasFDerivAt_fourierBallIntegral hG x).fderiv

private lemma contDiff_one_fourierBallIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {G : Vec3 → E} (hG : Integrable G ballMeasure) :
    ContDiff ℝ 1 (fourierBallIntegral G) := by
  rw [contDiff_one_iff_fderiv, fderiv_fourierBallIntegral hG]
  exact ⟨fun x => (hasFDerivAt_fourierBallIntegral hG x).differentiableAt,
    continuous_fourierBallIntegral (integrable_fourierBallDeriv hG)⟩

private lemma contDiff_two_fourierBallIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {G : Vec3 → E} (hG : Integrable G ballMeasure) :
    ContDiff ℝ 2 (fourierBallIntegral G) := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  rw [h2, contDiff_succ_iff_fderiv, fderiv_fourierBallIntegral hG]
  exact ⟨fun x => (hasFDerivAt_fourierBallIntegral hG x).differentiableAt,
    by simp, contDiff_one_fourierBallIntegral (integrable_fourierBallDeriv hG)⟩

private lemma coordDeriv_fourierBallIntegral {G : Vec3 → ℂ} (hG : Integrable G ballMeasure)
    (r : Fin 3) (x : Vec3) :
    coordDeriv r (fourierBallIntegral G) x =
      fourierBallIntegral (fun k => (-Complex.I * (k r : ℂ)) * G k) x := by
  rw [coordDeriv_eq_fderiv (contDiff_one_fourierBallIntegral hG) r x,
    fderiv_fourierBallIntegral hG]
  unfold fourierBallIntegral
  have hG' := integrable_fourierBallDeriv hG
  have hint' : Integrable (fun k => Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • fourierBallDeriv G k) ballMeasure :=
    hG'.norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable.smul hG'.aestronglyMeasurable)
      (ae_of_all _ fun k => by rw [norm_smul, norm_exp_neg_I_inner, one_mul])
  rw [ContinuousLinearMap.integral_apply hint' (stdBasis r)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (⟪k, stdBasis r⟫_ℝ • (-Complex.I * G k)) =
    Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * ((-Complex.I * (k r : ℂ)) * G k)
  rw [inner_stdBasis_right, ← Complex.coe_smul, smul_eq_mul]; ring

private lemma coordDeriv2_fourierBallIntegral {G : Vec3 → ℂ} (hG : Integrable G ballMeasure)
    (r : Fin 3) (x : Vec3) :
    coordDeriv2 r (fourierBallIntegral G) x =
      fourierBallIntegral (fun k => (-Complex.I * (k r : ℂ)) ^ 2 * G k) x := by
  have heq : coordDeriv r (fourierBallIntegral G) =
      fourierBallIntegral (fun k => (-Complex.I * (k r : ℂ)) * G k) :=
    funext (coordDeriv_fourierBallIntegral hG r)
  have hG1 : Integrable (fun k => (-Complex.I * (k r : ℂ)) * G k) ballMeasure := by
    have hmeas : AEStronglyMeasurable (fun k : Vec3 => (-Complex.I * (k r : ℂ)) * G k) ballMeasure :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))).aestronglyMeasurable.mul
        hG.aestronglyMeasurable
    refine (hG.norm.const_mul π).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ballRegion] with k hk
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k r).trans hk.le) (norm_nonneg _)
  change coordDeriv r (coordDeriv r (fourierBallIntegral G)) x = _
  rw [heq, coordDeriv_fourierBallIntegral hG1 r x]
  unfold fourierBallIntegral
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [smul_eq_mul]; ring

/-! #### Part 4.3: Generic `BallPhotonSpace` Smooth Field Builder and Concrete Ball Families -/

/-- Pointwise `(1 - Δ)(χ_W ·)` applied to a derivative kernel `kern`. -/
def kernelOneSubLap (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ)
    (W : ℝ) (x k : Vec3) (i j : Fin 3) : ℂ :=
  oneSubLapComb W x (kern 0 x k i j)
    (fun r => kern (Pi.single r 1) x k i j)
    (fun r => kern (Pi.single r 2) x k i j)

/-- Pointwise 3D Fourier coefficient `c_{n,i,j}(k)` of `x ↦ kernelOneSubLap kern W x k i j`. -/
def kernelFourierCoeff (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ)
    (W : ℝ) (n : Fin 3 → ℤ) (i j : Fin 3) (k : Vec3) : ℂ :=
  fourier3DCoeff W (fun x => kernelOneSubLap kern W x k i j) n

private lemma measurable_kernelOneSubLap_prod
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ) (W : ℝ)
    (hmeas_k : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ i j : Fin 3,
      Measurable fun p : Vec3 × Vec3 => kern γ p.1 p.2 i j)
    (i j : Fin 3) :
    Measurable fun p : Vec3 × Vec3 => kernelOneSubLap kern W p.1 p.2 i j := by
  unfold kernelOneSubLap oneSubLapComb
  have hfst : Measurable (Prod.fst : Vec3 × Vec3 → Vec3) := measurable_fst
  have hm0 := hmeas_k 0 (by simp [multiDeg]) i j
  have hm1 : ∀ r : Fin 3, Measurable fun p : Vec3 × Vec3 => kern (Pi.single r 1) p.1 p.2 i j :=
    fun r => hmeas_k _ (multiDeg_single_one r) i j
  have hm2 : ∀ r : Fin 3, Measurable fun p : Vec3 × Vec3 => kern (Pi.single r 2) p.1 p.2 i j :=
    fun r => hmeas_k _ (multiDeg_single_two r) i j
  have hc0 : Measurable fun p : Vec3 × Vec3 => (cutoff3D W p.1 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_cutoff3D W)).measurable.comp hfst
  refine (hc0.mul hm0).sub (Finset.measurable_sum Finset.univ fun r _ => ?_)
  have hc1 : Measurable fun p : Vec3 × Vec3 => (cutoff3DDeriv W r p.1 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv W r)).measurable.comp hfst
  have hc2 : Measurable fun p : Vec3 × Vec3 => (cutoff3DDeriv2 W r p.1 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv2 W r)).measurable.comp hfst
  exact (((hc2.mul hm0).add ((measurable_const.mul hc1).mul (hm1 r))).add (hc0.mul (hm2 r)))

private lemma continuous_kernelOneSubLap_x
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ) (W : ℝ)
    (hcont_x : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ k : Vec3, ∀ i j : Fin 3,
      Continuous fun x : Vec3 => kern γ x k i j)
    (k : Vec3) (i j : Fin 3) :
    Continuous fun x : Vec3 => kernelOneSubLap kern W x k i j := by
  unfold kernelOneSubLap oneSubLapComb
  have hc0 := Complex.continuous_ofReal.comp (continuous_cutoff3D W)
  refine (hc0.mul (hcont_x 0 (by simp [multiDeg]) k i j)).sub (continuous_finsetSum Finset.univ fun r _ => ?_)
  have hc1 := Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv W r)
  have hc2 := Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv2 W r)
  exact ((hc2.mul (hcont_x 0 (by simp [multiDeg]) k i j)).add
    ((continuous_const.mul hc1).mul (hcont_x _ (multiDeg_single_one r) k i j))).add
    (hc0.mul (hcont_x _ (multiDeg_single_two r) k i j))

private lemma sum_norm_sq_kernelOneSubLap_le
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ) (W : ℝ) {B : Vec3 → ℝ}
    (hbound : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ x : Vec3, ∀ k : Vec3, ∀ i : Fin 3,
      ∑ j : Fin 3, ‖kern γ x k i j‖ ^ 2 ≤ B k)
    (x k : Vec3) (i : Fin 3) :
    ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2 ≤ 7 * sobCutConst * B k := by
  calc ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2
      ≤ ∑ j : Fin 3, sobCutConst * (‖kern 0 x k i j‖ ^ 2 +
          ∑ r : Fin 3, ‖kern (Pi.single r 1) x k i j‖ ^ 2 +
          ∑ r : Fin 3, ‖kern (Pi.single r 2) x k i j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => norm_sq_oneSubLapComb_le W x _ _ _
    _ = sobCutConst * ((∑ j : Fin 3, ‖kern 0 x k i j‖ ^ 2) +
          (∑ r : Fin 3, ∑ j : Fin 3, ‖kern (Pi.single r 1) x k i j‖ ^ 2) +
          (∑ r : Fin 3, ∑ j : Fin 3, ‖kern (Pi.single r 2) x k i j‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1; congr 1
        · congr 1; exact Finset.sum_comm
        · exact Finset.sum_comm
    _ ≤ sobCutConst * (B k + (∑ _r : Fin 3, B k) + (∑ _r : Fin 3, B k)) := by
        refine mul_le_mul_of_nonneg_left ?_ sobCutConst_pos.le
        exact add_le_add (add_le_add (hbound 0 (by simp [multiDeg]) x k i)
          (Finset.sum_le_sum fun r _ => hbound _ (multiDeg_single_one r) x k i))
          (Finset.sum_le_sum fun r _ => hbound _ (multiDeg_single_two r) x k i)
    _ = 7 * sobCutConst * B k := by simp; ring

private lemma measurable_kernelFourierCoeff
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ) (W : ℝ)
    (hmeas_k : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ i j : Fin 3,
      Measurable fun p : Vec3 × Vec3 => kern γ p.1 p.2 i j)
    (n : Fin 3 → ℤ) (i j : Fin 3) :
    Measurable fun k : Vec3 => kernelFourierCoeff kern W n i j k := by
  unfold kernelFourierCoeff fourier3DCoeff
  let f : Vec3 → Vec3 → ℂ := fun x k => fourier3DMode W (-n) x * kernelOneSubLap kern W x k i j
  have hfst : Measurable (Prod.fst : Vec3 × Vec3 → Vec3) := measurable_fst
  have hprod : StronglyMeasurable (Function.uncurry f) :=
    (((continuous_fourier3DMode W (-n)).measurable.comp hfst).mul
      (measurable_kernelOneSubLap_prod kern W hmeas_k i j)).stronglyMeasurable
  have hint_m := hprod.integral_prod_left (μ := volume.restrict (closedCenteredCube W))
  exact measurable_const.mul hint_m.measurable

private lemma memLp_kernelFourierCoeff
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ)
    {W : ℝ} (hW : 0 < W) {B : Vec3 → ℝ} (hB_int : Integrable B ballMeasure)
    (hmeas_k : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ i j : Fin 3,
      Measurable fun p : Vec3 × Vec3 => kern γ p.1 p.2 i j)
    (hcont_x : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ k : Vec3, ∀ i j : Fin 3,
      Continuous fun x : Vec3 => kern γ x k i j)
    (hbound : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ x : Vec3, ∀ k : Vec3, ∀ i : Fin 3,
      ∑ j : Fin 3, ‖kern γ x k i j‖ ^ 2 ≤ B k)
    (n : Fin 3 → ℤ) (i : Fin 3) :
    MemLp (fun k : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff kern W n i j k)
      2 ballMeasure := by
  have hmeas_vec : Measurable fun k : Vec3 =>
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff kern W n i j k :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
      (Measurable.of_eval fun j => measurable_kernelFourierCoeff kern W hmeas_k n i j)
  have hcont_comb : ∀ (k : Vec3) (j : Fin 3), Continuous fun x : Vec3 => kernelOneSubLap kern W x k i j :=
    fun k j => continuous_kernelOneSubLap_x kern W hcont_x k i j
  refine (memLp_two_iff_integrable_sq_norm hmeas_vec.aestronglyMeasurable).2 ?_
  refine (hB_int.const_mul (7 * sobCutConst)).mono' (hmeas_vec.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
  have hpt : ∀ j : Fin 3, ‖kernelFourierCoeff kern W n i j k‖ ^ 2 ≤
      W⁻¹ ^ 3 * ∫ x in closedCenteredCube W, ‖kernelOneSubLap kern W x k i j‖ ^ 2 := fun j => by
    have hP := hasSum_sq_fourier3DCoeff hW (hcont_comb k j)
    exact (hP.summable.le_tsum n fun _ _ => sq_nonneg _).trans_eq hP.tsum_eq
  have hsum_j : ∑ j : Fin 3, ‖kernelFourierCoeff kern W n i j k‖ ^ 2 ≤
      W⁻¹ ^ 3 * ∫ x in closedCenteredCube W, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2 := by
    calc ∑ j : Fin 3, ‖kernelFourierCoeff kern W n i j k‖ ^ 2
        ≤ ∑ j : Fin 3, (W⁻¹ ^ 3 * ∫ x in closedCenteredCube W, ‖kernelOneSubLap kern W x k i j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = W⁻¹ ^ 3 * ∑ j : Fin 3, ∫ x in closedCenteredCube W, ‖kernelOneSubLap kern W x k i j‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = W⁻¹ ^ 3 * ∫ x in closedCenteredCube W, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2 := by
          congr 1
          rw [← integral_finsetSum]
          intro j _
          exact ((hcont_comb k j).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedCenteredCube W)
  have hint_le : ∫ x in closedCenteredCube W, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2 ≤
      W ^ 3 * (7 * sobCutConst * B k) := by
    have hi_lhs : IntegrableOn (fun x : Vec3 => ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2)
        (closedCenteredCube W) volume :=
      (continuous_finsetSum Finset.univ fun j _ => (hcont_comb k j).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube W)
    have hi_rhs : IntegrableOn (fun _ : Vec3 => 7 * sobCutConst * B k) (closedCenteredCube W) volume :=
      continuousOn_const.integrableOn_compact (isCompact_closedCenteredCube W)
    calc ∫ x in closedCenteredCube W, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2
        ≤ ∫ _x in closedCenteredCube W, (7 * sobCutConst * B k) :=
          setIntegral_mono_on hi_lhs hi_rhs (measurableSet_closedCenteredCube W) fun x _ =>
            sum_norm_sq_kernelOneSubLap_le kern W hbound x k i
      _ = W ^ 3 * (7 * sobCutConst * B k) := by
          rw [setIntegral_const, smul_eq_mul]
          have hreal : volume.real (closedCenteredCube W) = W ^ 3 := by
            unfold Measure.real
            rw [volume_closedCenteredCube hW.le, ENNReal.toReal_ofReal (by positivity)]
          rw [hreal]
  calc ∑ j : Fin 3, ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff kern W n i j k) j‖ ^ 2
      ≤ W⁻¹ ^ 3 * (W ^ 3 * (7 * sobCutConst * B k)) :=
        hsum_j.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    _ = 7 * sobCutConst * B k := by field_simp [hW.ne']

/-- Exact weighted 3D Parseval identity for `kernelFourierCoeff` against any measurable weight `w : Vec3 → ℝ≥0∞`. -/
private lemma kernelFourierCoeff_weighted_parseval
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ)
    {W : ℝ} (hW : 0 < W) {B : Vec3 → ℝ} (hB_int : Integrable B ballMeasure)
    (hmeas_k : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ i j : Fin 3,
      Measurable fun p : Vec3 × Vec3 => kern γ p.1 p.2 i j)
    (hcont_x : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ k : Vec3, ∀ i j : Fin 3,
      Continuous fun x : Vec3 => kern γ x k i j)
    (hbound : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ x : Vec3, ∀ k : Vec3, ∀ i : Fin 3,
      ∑ j : Fin 3, ‖kern γ x k i j‖ ^ 2 ≤ B k)
    (w : Vec3 → ℝ≥0∞) (hw : Measurable w) :
    ∑' p : SobolevIdx,
      ∫⁻ k in BallRegion, w k * ENNReal.ofReal
        (‖(((memLp_kernelFourierCoeff kern hW hB_int hmeas_k hcont_x hbound p.1 p.2).toLp _ :
          BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) =
    ENNReal.ofReal (W⁻¹ ^ 3) *
      ∫⁻ x in closedCenteredCube W,
        ∫⁻ k in BallRegion, w k * ENNReal.ofReal
          (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2) := by
  have hmeas_comb : ∀ i j : Fin 3, Measurable fun p : Vec3 × Vec3 => kernelOneSubLap kern W p.1 p.2 i j :=
    fun i j => measurable_kernelOneSubLap_prod kern W hmeas_k i j
  have hcont_comb : ∀ (k : Vec3) (i j : Fin 3), Continuous fun x : Vec3 => kernelOneSubLap kern W x k i j :=
    fun k i j => continuous_kernelOneSubLap_x kern W hcont_x k i j
  have hrep : ∀ p : SobolevIdx,
      ∫⁻ k in BallRegion, w k * ENNReal.ofReal
        (‖(((memLp_kernelFourierCoeff kern hW hB_int hmeas_k hcont_x hbound p.1 p.2).toLp _ :
          BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) =
      ∫⁻ k in BallRegion, w k * ENNReal.ofReal (∑ j : Fin 3, ‖kernelFourierCoeff kern W p.1 p.2 j k‖ ^ 2) := fun p => by
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_kernelFourierCoeff kern hW hB_int hmeas_k hcont_x hbound p.1 p.2).coeFn_toLp] with k hk
    rw [hk, EuclideanSpace.norm_sq_eq]; rfl
  simp_rw [hrep]
  have hmeas_term : ∀ p : SobolevIdx, AEMeasurable (fun k : Vec3 =>
      w k * ENNReal.ofReal (∑ j : Fin 3, ‖kernelFourierCoeff kern W p.1 p.2 j k‖ ^ 2)) ballMeasure := fun p =>
    hw.aemeasurable.mul
      ((Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_kernelFourierCoeff kern W hmeas_k p.1 p.2 j).norm.pow_const 2).ennreal_ofReal.aemeasurable)
  rw [← lintegral_tsum hmeas_term]
  have hinner : ∀ k : Vec3,
      (∑' p : SobolevIdx, w k * ENNReal.ofReal (∑ j : Fin 3, ‖kernelFourierCoeff kern W p.1 p.2 j k‖ ^ 2)) =
      ENNReal.ofReal (W⁻¹ ^ 3) * ∫⁻ x in closedCenteredCube W,
        w k * ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2) := fun k => by
    rw [ENNReal.tsum_mul_left]
    have hprod_sum : (∑' p : SobolevIdx, ENNReal.ofReal (∑ j : Fin 3, ‖kernelFourierCoeff kern W p.1 p.2 j k‖ ^ 2)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖kernelFourierCoeff kern W n i j k‖ ^ 2) := by
      rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Fin.sum_univ_three, ENNReal.tsum_add]
    have hP_ij : ∀ i j : Fin 3,
        ∑' n : Fin 3 → ℤ, ENNReal.ofReal (‖kernelFourierCoeff kern W n i j k‖ ^ 2) =
        ENNReal.ofReal (W⁻¹ ^ 3) * ∫⁻ x in closedCenteredCube W, ENNReal.ofReal (‖kernelOneSubLap kern W x k i j‖ ^ 2) := fun i j => by
      have hP := hasSum_sq_fourier3DCoeff hW (hcont_comb k i j)
      have hint_sq : IntegrableOn (fun x : Vec3 => ‖kernelOneSubLap kern W x k i j‖ ^ 2)
          (closedCenteredCube W) volume :=
        ((hcont_comb k i j).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedCenteredCube W)
      unfold kernelFourierCoeff
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hP.summable, hP.tsum_eq,
        ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => sq_nonneg _)]
    rw [hprod_sum]
    simp_rw [hP_ij, ← Finset.mul_sum]
    have hsum_int : ∑ i : Fin 3, ∑ j : Fin 3,
          ∫⁻ x in closedCenteredCube W, ENNReal.ofReal (‖kernelOneSubLap kern W x k i j‖ ^ 2) =
        ∫⁻ x in closedCenteredCube W, ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern W x k i j‖ ^ 2) := by
      have hm_ij : ∀ i j : Fin 3, Measurable fun x : Vec3 => ENNReal.ofReal (‖kernelOneSubLap kern W x k i j‖ ^ 2) :=
        fun i j => ((hcont_comb k i j).norm.pow 2).measurable.ennreal_ofReal
      simp_rw [← lintegral_finsetSum _ fun j _ => hm_ij _ j]
      rw [← lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hm_ij i j]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    rw [hsum_int, ← mul_assoc, mul_comm (w k), mul_assoc, ← lintegral_const_mul]
    exact (Finset.measurable_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun j _ =>
      ((hcont_comb k i j).norm.pow 2).measurable).ennreal_ofReal
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas_joint : Measurable fun p : Vec3 × Vec3 =>
      w p.2 * ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern W p.1 p.2 i j‖ ^ 2) :=
    (hw.comp measurable_snd).mul
      ((Finset.measurable_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun j _ =>
        (hmeas_comb i j).norm.pow_const 2).ennreal_ofReal)
  exact (lintegral_lintegral_swap hmeas_joint.aemeasurable).symm

/-- Generic constructor of a `SmoothFieldFamily` on `BallPhotonSpace` from a derivative kernel `kern`. -/
private def mkBallSmoothField (n_e : ℝ) (hn : 0 < n_e)
    (vec : Vec3 → Fin 3 → BallPhotonSpace)
    (hreal : ∀ x i, ballConj.IsReal (vec x i))
    (kern : (Fin 3 → ℕ) → Vec3 → Vec3 → Fin 3 → Fin 3 → ℂ)
    {B : Vec3 → ℝ} (hB_int : Integrable B ballMeasure)
    (hmeas_k : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ i j : Fin 3,
      Measurable fun p : Vec3 × Vec3 => kern γ p.1 p.2 i j)
    (hcont_x : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ k : Vec3, ∀ i j : Fin 3,
      Continuous fun x : Vec3 => kern γ x k i j)
    (hbound : ∀ γ : Fin 3 → ℕ, multiDeg γ ≤ 2 → ∀ x : Vec3, ∀ k : Vec3, ∀ i : Fin 3,
      ∑ j : Fin 3, ‖kern γ x k i j‖ ^ 2 ≤ B k)
    (hvec_cd : ∀ (u : BallPhotonSpace) (i : Fin 3), ContDiff ℝ 2 (fun x : Vec3 => ⟪u, vec x i⟫_ℂ))
    (hvec_lap : ∀ (u : BallPhotonSpace) (i : Fin 3) (x : Vec3),
      oneSubLapCutoff (n_e + 2) (fun y => ⟪u, vec y i⟫_ℂ) x =
        ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap kern (n_e + 2) x k i j⟫_ℂ ∂ballMeasure) :
    SmoothFieldFamily BallPhotonSpace ballConj n_e hn := by
  have hW : 0 < n_e + 2 := by linarith
  let c : SobolevIdx → BallPhotonSpace := fun p =>
    (memLp_kernelFourierCoeff kern hW hB_int hmeas_k hcont_x hbound p.1 p.2).toLp
      (fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff kern (n_e + 2) p.1 p.2 j k)
  have hsumm : Summable fun p : SobolevIdx => ‖c p‖ ^ 2 := by
    have hP := kernelFourierCoeff_weighted_parseval kern hW hB_int hmeas_k hcont_x hbound (fun _ => 1) measurable_const
    have hlhs : ∑' p : SobolevIdx, ENNReal.ofReal (‖c p‖ ^ 2) =
        ∑' p : SobolevIdx, ∫⁻ k in BallRegion, 1 * ENNReal.ofReal (‖(c p : Vec3 → Vec3C) k‖ ^ 2) := by
      refine tsum_congr fun p => ?_
      rw [lp_ofReal_norm_sq_eq_lintegral]
      exact lintegral_congr fun _ => (one_mul _).symm
    have hne : ∑' p : SobolevIdx, ENNReal.ofReal (‖c p‖ ^ 2) ≠ ⊤ := by
      rw [hlhs, hP]
      have hsc_pos := sobCutConst_pos
      have hle_inner : ∀ x : Vec3,
          ∫⁻ k in BallRegion, 1 * ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern (n_e + 2) x k i j‖ ^ 2) ≤
          ENNReal.ofReal (21 * sobCutConst) * ∫⁻ k in BallRegion, ENNReal.ofReal (B k) := fun x => by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun k => ?_
        rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc ∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern (n_e + 2) x k i j‖ ^ 2
            ≤ ∑ _i : Fin 3, (7 * sobCutConst * B k) :=
              Finset.sum_le_sum fun i _ => sum_norm_sq_kernelOneSubLap_le kern (n_e + 2) hbound x k i
          _ = 21 * sobCutConst * B k := by simp; ring
      have hB_fin : ∫⁻ k in BallRegion, ENNReal.ofReal (B k) < ⊤ := by
        have h1 : ∀ k, ENNReal.ofReal (B k) ≤ ‖B k‖ₑ := fun k => by
          rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        exact (lintegral_mono h1).trans_lt hB_int.2
      have hlt : ENNReal.ofReal ((n_e + 2)⁻¹ ^ 3) *
          ∫⁻ x in closedCenteredCube (n_e + 2),
            ∫⁻ k in BallRegion, 1 * ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap kern (n_e + 2) x k i j‖ ^ 2) < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        calc ∫⁻ x in closedCenteredCube (n_e + 2), _
            ≤ ∫⁻ _x in closedCenteredCube (n_e + 2),
                (ENNReal.ofReal (21 * sobCutConst) * ∫⁻ k in BallRegion, ENNReal.ofReal (B k)) :=
              lintegral_mono hle_inner
          _ = ENNReal.ofReal (21 * sobCutConst) * (∫⁻ k in BallRegion, ENNReal.ofReal (B k)) *
                volume (closedCenteredCube (n_e + 2)) := setLIntegral_const _ _
          _ < ⊤ := by
              rw [volume_closedCenteredCube hW.le]
              exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_fin) ENNReal.ofReal_lt_top
      exact hlt.ne
    exact (ENNReal.summable_toReal hne).congr fun p => ENNReal.toReal_ofReal (sq_nonneg _)
  refine
    { vec := vec
      vec_isReal := hreal
      coeff := c
      summable_norm_sq := hsumm
      eval_inner := fun u x i => ?_ }
  have hinner_eq : ∀ (n : Fin 3 → ℤ) (j_i : Fin 3),
      ⟪u, c (n, j_i)⟫_ℂ =
        fourier3DCoeff (n_e + 2) (oneSubLapCutoff (n_e + 2) (fun y => ⟪u, vec y j_i⟫_ℂ)) n := fun n j_i => by
    have hmeas_comb : ∀ j : Fin 3, Measurable fun p : Vec3 × Vec3 => kernelOneSubLap kern (n_e + 2) p.1 p.2 j_i j :=
      fun j => measurable_kernelOneSubLap_prod kern (n_e + 2) hmeas_k j_i j
    have hcont_comb : ∀ (k : Vec3) (j : Fin 3), Continuous fun y : Vec3 => kernelOneSubLap kern (n_e + 2) y k j_i j :=
      fun k j => continuous_kernelOneSubLap_x kern (n_e + 2) hcont_x k j_i j
    let F : Vec3 → Vec3 → ℂ := fun y k =>
      fourier3DMode (n_e + 2) (-n) y *
        ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap kern (n_e + 2) y k j_i j⟫_ℂ
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (closedCenteredCube (n_e + 2))).prod ballMeasure) := by
      have hmeas_F : AEStronglyMeasurable (Function.uncurry F)
          ((volume.restrict (closedCenteredCube (n_e + 2))).prod ballMeasure) := by
        have h1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => fourier3DMode (n_e + 2) (-n) p.1)
            ((volume.restrict (closedCenteredCube (n_e + 2))).prod ballMeasure) :=
          ((continuous_fourier3DMode (n_e + 2) (-n)).comp continuous_fst).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (u : Vec3 → Vec3C) p.2)
            ((volume.restrict (closedCenteredCube (n_e + 2))).prod ballMeasure) :=
          (Lp.aestronglyMeasurable u).comp_snd
        have h3 : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
              (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap kern (n_e + 2) p.1 p.2 j_i j)
            ((volume.restrict (closedCenteredCube (n_e + 2))).prod ballMeasure) :=
          ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp (Measurable.of_eval hmeas_comb)).aestronglyMeasurable
        exact h1.mul (h2.inner h3)
      have hdom : Integrable (fun p : Vec3 × Vec3 => (1 : ℝ) * ((1 / 2 : ℝ) * (‖(u : Vec3 → Vec3C) p.2‖ ^ 2 + 7 * sobCutConst * B p.2)))
          ((volume.restrict (closedCenteredCube (n_e + 2))).prod ballMeasure) := by
        have hu_sq : Integrable (fun k => ‖(u : Vec3 → Vec3C) k‖ ^ 2) ballMeasure :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
        have h1 : Integrable (fun _ : Vec3 => (1 : ℝ)) (volume.restrict (closedCenteredCube (n_e + 2))) :=
          continuousOn_const.integrableOn_compact (isCompact_closedCenteredCube (n_e + 2))
        exact h1.mul_prod ((hu_sq.add (hB_int.const_mul (7 * sobCutConst))).const_mul (1 / 2))
      refine hdom.mono' hmeas_F (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, F, norm_mul, norm_fourier3DMode, one_mul]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) ((u : Vec3 → Vec3C) p.2)
        ((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap kern (n_e + 2) p.1 p.2 j_i j)
      have hvec_sq : ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap kern (n_e + 2) p.1 p.2 j_i j)‖ ^ 2 ≤ 7 * sobCutConst * B p.2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_norm_sq_kernelOneSubLap_le kern (n_e + 2) hbound p.1 p.2 j_i
      nlinarith [sq_nonneg (‖(u : Vec3 → Vec3C) p.2‖ -
        ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap kern (n_e + 2) p.1 p.2 j_i j)‖)]
    rw [L2.inner_def]
    have hcoe_inner : ∫ k, ⟪(u : Vec3 → Vec3C) k, (c (n, j_i) : Vec3 → Vec3C) k⟫_ℂ ∂ballMeasure =
        (((n_e + 2)⁻¹ ^ 3 : ℝ) : ℂ) * ∫ k, (∫ y in closedCenteredCube (n_e + 2), F y k) ∂ballMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_kernelFourierCoeff kern hW hB_int hmeas_k hcont_x hbound n j_i).coeFn_toLp] with k hk
      rw [hk, PiLp.inner_apply]
      have hterm : ∀ j : Fin 3,
          ⟪(u : Vec3 → Vec3C) k j, kernelFourierCoeff kern (n_e + 2) n j_i j k⟫_ℂ =
            (((n_e + 2)⁻¹ ^ 3 : ℝ) : ℂ) *
              ∫ y in closedCenteredCube (n_e + 2), fourier3DMode (n_e + 2) (-n) y *
                ⟪(u : Vec3 → Vec3C) k j, kernelOneSubLap kern (n_e + 2) y k j_i j⟫_ℂ := fun j => by
        unfold kernelFourierCoeff fourier3DCoeff
        simp only [RCLike.inner_apply]
        rw [mul_comm, ← mul_assoc, mul_comm (conj ((u : Vec3 → Vec3C) k j)), mul_assoc]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => by ring)
      change ∑ j : Fin 3, ⟪(u : Vec3 → Vec3C) k j, kernelFourierCoeff kern (n_e + 2) n j_i j k⟫_ℂ = _
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [F, PiLp.inner_apply, Finset.mul_sum]; rfl
      · intro j _
        exact ((continuous_fourier3DMode (n_e + 2) (-n)).mul
          (continuous_const.inner (hcont_comb k j))).continuousOn.integrableOn_compact
          (isCompact_closedCenteredCube (n_e + 2))
    rw [hcoe_inner, ← integral_integral_swap hF_int]
    unfold fourier3DCoeff
    congr 1
    refine setIntegral_congr_fun (measurableSet_closedCenteredCube (n_e + 2)) fun y _ => ?_
    simp only [F, integral_const_mul, hvec_lap u j_i y]
  have hrec := sobolevEmbed_apply_of_contDiff (n_e := n_e) hn
    (u := fun y => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j_i => ⟪u, vec y j_i⟫_ℂ)
    (fun j_i => hvec_cd u j_i)
    ⟨fun p => ⟪u, c p⟫_ℂ, memℓp_inner_coeff hsumm u⟩
    (fun n j_i => hinner_eq n j_i) x
  exact congrArg (fun v : Vec3C => v i) hrec

/-- Measurability of `(x, k) ↦ derivFormFactor γ x k i j`. -/
private lemma measurable_derivFormFactor_prod (γ : Fin 3 → ℕ) (i j : Fin 3) :
    Measurable fun p : Vec3 × Vec3 => derivFormFactor γ p.1 p.2 i j := by
  unfold derivFormFactor
  have hset : MeasurableSet {p : Vec3 × Vec3 | p.2 = 0 ∨ π ≤ ‖p.2‖} :=
    ((measurableSet_singleton 0).union
      (measurableSet_le measurable_const continuous_norm.measurable)).preimage measurable_snd
  refine Measurable.ite hset measurable_const ?_
  have h1 : Measurable fun p : Vec3 × Vec3 => (((√(2 * π) ^ 3)⁻¹ * (√(2 * ‖p.2‖))⁻¹ : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((continuous_const.mul continuous_norm).measurable.sqrt.inv))).comp measurable_snd
  have h2 : Measurable fun p : Vec3 × Vec3 => Complex.exp (-Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)))).measurable
  exact ((h1.mul ((measurable_kPow γ).comp measurable_snd)).mul h2).mul
    ((Complex.continuous_ofReal.measurable.comp (measurable_Pperp j i)).comp measurable_snd)

private lemma continuous_derivFormFactor_x (γ : Fin 3 → ℕ) (k : Vec3) (i j : Fin 3) :
    Continuous fun x : Vec3 => derivFormFactor γ x k i j := by
  unfold derivFormFactor
  by_cases hc : k = 0 ∨ π ≤ ‖k‖
  · simp only [hc, ↓reduceIte]; exact continuous_const
  · simp only [hc, ↓reduceIte]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).mul
      continuous_const

private lemma measurable_derivCellFactor_prod (L : ℕ) (γ : Fin 3 → ℕ) (i j : Fin 3) :
    Measurable fun p : Vec3 × Vec3 => derivCellFactor L γ p.1 p.2 i j := by
  unfold derivCellFactor
  refine Finset.measurable_sum (innerModes L) fun m _ => ?_
  refine Measurable.ite ((measurableSet_freqCell L m).preimage measurable_snd) ?_ measurable_const
  exact (continuous_derivFormFactor_x γ (torusWavevec L m) i j).measurable.comp measurable_fst

private lemma continuous_derivCellFactor_x (L : ℕ) (γ : Fin 3 → ℕ) (k : Vec3) (i j : Fin 3) :
    Continuous fun x : Vec3 => derivCellFactor L γ x k i j := by
  unfold derivCellFactor
  refine continuous_finsetSum (innerModes L) fun m _ => ?_
  by_cases hm : k ∈ freqCell L m
  · simp only [hm, ↓reduceIte]; exact continuous_derivFormFactor_x γ (torusWavevec L m) i j
  · simp only [hm, ↓reduceIte]; exact continuous_const

private lemma integrable_inv_norm_ballMeasure :
    Integrable (fun k : Vec3 => (‖k‖)⁻¹) ballMeasure := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => inv_nonneg.2 (norm_nonneg _))]
  have hpt : ∀ k ∈ BallRegion, ENNReal.ofReal ((‖k‖)⁻¹) ≤ ENNReal.ofReal π * ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := fun k hk => by
    rw [Metric.mem_ball, dist_zero_right] at hk
    rw [← ENNReal.ofReal_mul pi_pos.le]
    apply ENNReal.ofReal_le_ofReal
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have h1 : (‖k‖)⁻¹ = ‖k‖ * (‖k‖ ^ 2)⁻¹ := by field_simp [hkn.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hk.le (by positivity)
  calc ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹)
      ≤ ENNReal.ofReal π * ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖ ^ 2)⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_ballRegion hpt
    _ ≤ ENNReal.ofReal π * ENNReal.ofReal (32 * π / 3 * π) := by
        gcongr; exact lintegral_inv_norm_sq_ball_le pi_pos
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma clm_sum_apply {α : Type*} (s : Finset α) (F : α → Vec3 →L[ℝ] ℂ) (w : Vec3) :
    (∑ m ∈ s, F m) w = ∑ m ∈ s, F m w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change F a w + (∑ m ∈ s, F m) w = F a w + ∑ m ∈ s, F m w
    rw [ih]

private lemma contFieldVec_inner_eq_fourier (u : BallPhotonSpace) (i : Fin 3) :
    let G : Vec3 → ℂ := fun k => ⟪(u : Vec3 → Vec3C) k,
      (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 0 k i j⟫_ℂ
    Integrable G ballMeasure ∧
      (∀ (γ : Fin 3 → ℕ) (_hγ : multiDeg γ ≤ 2) (x : Vec3),
        ∫ k, ⟪(u : Vec3 → Vec3C) k,
          (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x k i j⟫_ℂ ∂ballMeasure =
        fourierBallIntegral (fun k => kPow γ k * G k) x) := by
  intro G
  have hG_eq : G =ᵐ[ballMeasure] fun k => ⟪(u : Vec3 → Vec3C) k, (contFieldVec 0 i : Vec3 → Vec3C) k⟫_ℂ := by
    filter_upwards [contDerivVec_coeFn (γ := 0) (by simp [multiDeg]) 0 i] with k hk
    change ⟪(u : Vec3 → Vec3C) k, _⟫_ℂ = ⟪(u : Vec3 → Vec3C) k, (contDerivVec (γ := 0) _ 0 i : Vec3 → Vec3C) k⟫_ℂ
    rw [hk]
  have hG_int : Integrable G ballMeasure :=
    (L2.integrable_inner (𝕜 := ℂ) u (contFieldVec 0 i)).congr hG_eq.symm
  refine ⟨hG_int, fun γ _ x => ?_⟩
  unfold fourierBallIntegral
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only [G]
  rw [PiLp.inner_apply, smul_eq_mul]
  have hrhs : ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 0 k i j⟫_ℂ =
      ∑ j : Fin 3, ⟪(u : Vec3 → Vec3C) k j, ((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 0 k i j) j⟫_ℂ :=
    PiLp.inner_apply _ _
  rw [hrhs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, WithLp.equiv_symm_apply]
  unfold derivFormFactor
  by_cases hc : k = 0 ∨ π ≤ ‖k‖
  · simp [hc]
  · simp only [hc, ↓reduceIte, kPow_zero, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    ring

private lemma contFieldVec_contDiff_and_lap (n_e : ℝ) (u : BallPhotonSpace) (i : Fin 3) :
    ContDiff ℝ 2 (fun x : Vec3 => ⟪u, contFieldVec x i⟫_ℂ) ∧
      ∀ x : Vec3, oneSubLapCutoff (n_e + 2) (fun y => ⟪u, contFieldVec y i⟫_ℂ) x =
        ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap derivFormFactor (n_e + 2) x k i j⟫_ℂ ∂ballMeasure := by
  obtain ⟨hG_int, hG_eq⟩ := contFieldVec_inner_eq_fourier u i
  set G : Vec3 → ℂ := fun k => ⟪(u : Vec3 → Vec3C) k,
    (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 0 k i j⟫_ℂ
  have hfn : (fun x : Vec3 => ⟪u, contFieldVec x i⟫_ℂ) = fourierBallIntegral G := by
    funext x
    rw [L2.inner_def]
    have hc : ∫ k, ⟪(u : Vec3 → Vec3C) k, (contFieldVec x i : Vec3 → Vec3C) k⟫_ℂ ∂ballMeasure =
        ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 x k i j⟫_ℂ ∂ballMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [contDerivVec_coeFn (γ := 0) (by simp [multiDeg]) x i] with k hk
      change ⟪(u : Vec3 → Vec3C) k, (contDerivVec (γ := 0) _ x i : Vec3 → Vec3C) k⟫_ℂ = _
      rw [hk]
    rw [hc, hG_eq 0 (by simp [multiDeg]) x]
    unfold fourierBallIntegral
    refine integral_congr_ae (ae_of_all _ fun k => by simp [kPow_zero])
  refine ⟨hfn ▸ contDiff_two_fourierBallIntegral hG_int, fun x => ?_⟩
  rw [oneSubLapCutoff_eq_oneSubLapComb, hfn]
  have h0 : fourierBallIntegral G x =
      ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 x k i j⟫_ℂ ∂ballMeasure := by
    rw [hG_eq 0 (by simp [multiDeg]) x]
    unfold fourierBallIntegral; exact integral_congr_ae (ae_of_all _ fun k => by simp [kPow_zero])
  have h1 : ∀ r : Fin 3, coordDeriv r (fourierBallIntegral G) x =
      ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
        derivFormFactor (Pi.single r 1) x k i j⟫_ℂ ∂ballMeasure := fun r => by
    rw [coordDeriv_fourierBallIntegral hG_int r x, hG_eq _ (multiDeg_single_one r) x]
    unfold fourierBallIntegral
    exact integral_congr_ae (ae_of_all _ fun k => by dsimp only; rw [kPow_single_one])
  have h2 : ∀ r : Fin 3, coordDeriv2 r (fourierBallIntegral G) x =
      ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
        derivFormFactor (Pi.single r 2) x k i j⟫_ℂ ∂ballMeasure := fun r => by
    rw [coordDeriv2_fourierBallIntegral hG_int r x, hG_eq _ (multiDeg_single_two r) x]
    unfold fourierBallIntegral
    exact integral_congr_ae (ae_of_all _ fun k => by dsimp only; rw [kPow_single_two])
  have hi_γ : ∀ (γ : Fin 3 → ℕ) (hγ : multiDeg γ ≤ 2),
      Integrable (fun k => ⟪(u : Vec3 → Vec3C) k,
        (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x k i j⟫_ℂ) ballMeasure := fun γ hγ =>
    (L2.integrable_inner (𝕜 := ℂ) u (contDerivVec hγ x i)).congr
      (by filter_upwards [contDerivVec_coeFn hγ x i] with k hk; rw [hk])
  rw [congrFun hfn x, h0]; simp_rw [h1, h2]
  unfold oneSubLapComb
  rw [← integral_const_mul]
  have hterm_r : ∀ r : Fin 3,
      (cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
          (∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 x k i j⟫_ℂ ∂ballMeasure) +
        2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
          (∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 1) x k i j⟫_ℂ ∂ballMeasure) +
        (cutoff3D (n_e + 2) x : ℂ) *
          (∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 2) x k i j⟫_ℂ ∂ballMeasure) =
      ∫ k,
        ((cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 x k i j⟫_ℂ +
          2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 1) x k i j⟫_ℂ +
          (cutoff3D (n_e + 2) x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 2) x k i j⟫_ℂ) ∂ballMeasure := fun r => by
    symm
    have h12 : Integrable (fun k =>
        (cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 x k i j⟫_ℂ +
          2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 1) x k i j⟫_ℂ) ballMeasure :=
      ((hi_γ 0 (by simp [multiDeg])).const_mul _).add ((hi_γ _ (multiDeg_single_one r)).const_mul _)
    rw [integral_add h12 ((hi_γ _ (multiDeg_single_two r)).const_mul _),
      integral_add ((hi_γ 0 (by simp [multiDeg])).const_mul _) ((hi_γ _ (multiDeg_single_one r)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hi_r : ∀ r : Fin 3, Integrable (fun k =>
      (cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor 0 x k i j⟫_ℂ +
        2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 1) x k i j⟫_ℂ +
        (cutoff3D (n_e + 2) x : ℂ) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor (Pi.single r 2) x k i j⟫_ℂ) ballMeasure :=
    fun r => (((hi_γ 0 (by simp [multiDeg])).const_mul _).add ((hi_γ _ (multiDeg_single_one r)).const_mul _)).add
      ((hi_γ _ (multiDeg_single_two r)).const_mul _)
  simp_rw [hterm_r]
  rw [← integral_finsetSum Finset.univ (fun r _ => hi_r r),
    ← integral_sub ((hi_γ 0 (by simp [multiDeg])).const_mul _) (integrable_finsetSum Finset.univ fun r _ => hi_r r)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, WithLp.equiv_symm_apply, kernelOneSubLap, oneSubLapComb, Fin.sum_univ_three]
  ring

private lemma cellFieldVec_contDiff_and_lap (L : ℕ) (n_e : ℝ) (u : BallPhotonSpace) (i : Fin 3) :
    ContDiff ℝ 2 (fun x : Vec3 => ⟪u, cellFieldVec L x i⟫_ℂ) ∧
      ∀ x : Vec3, oneSubLapCutoff (n_e + 2) (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) x =
        ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap (derivCellFactor L) (n_e + 2) x k i j⟫_ℂ ∂ballMeasure := by
  let a : (Fin 3 → ℤ) → ℂ := fun m =>
    ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
      if k ∈ freqCell L m then derivFormFactor 0 0 (torusWavevec L m) i j else 0⟫_ℂ ∂ballMeasure
  have hcell_eq : ∀ (γ : Fin 3 → ℕ) (x : Vec3),
      ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
        derivCellFactor L γ x k i j⟫_ℂ ∂ballMeasure =
      ∑ m ∈ innerModes L, a m * kPow γ (torusWavevec L m) *
        Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) := fun γ x => by
    have hpt_m : ∀ (m : Fin 3 → ℤ) (k : Vec3),
        ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          if k ∈ freqCell L m then derivFormFactor γ x (torusWavevec L m) i j else 0⟫_ℂ =
        (kPow γ (torusWavevec L m) * Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ))) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
            if k ∈ freqCell L m then derivFormFactor 0 0 (torusWavevec L m) i j else 0⟫_ℂ := fun m k => by
      rw [PiLp.inner_apply]
      have hrhs : ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          if k ∈ freqCell L m then derivFormFactor 0 0 (torusWavevec L m) i j else 0⟫_ℂ =
          ∑ j : Fin 3, ⟪(u : Vec3 → Vec3C) k j, ((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
            if k ∈ freqCell L m then derivFormFactor 0 0 (torusWavevec L m) i j else 0) j⟫_ℂ :=
        PiLp.inner_apply _ _
      rw [hrhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.inner_apply, WithLp.equiv_symm_apply]
      by_cases hkm : k ∈ freqCell L m
      · simp only [hkm, ↓reduceIte]
        unfold derivFormFactor
        by_cases hc : torusWavevec L m = 0 ∨ π ≤ ‖torusWavevec L m‖
        · simp [hc]
        · simp only [hc, ↓reduceIte, kPow_zero, inner_zero_right, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, mul_one]
          ring
      · simp [hkm]
    have hi_m : ∀ m ∈ innerModes L,
        Integrable (fun k : Vec3 => ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          if k ∈ freqCell L m then derivFormFactor γ x (torusWavevec L m) i j else 0⟫_ℂ) ballMeasure := fun m _ => by
      let v : Vec3C := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivFormFactor γ x (torusWavevec L m) i j
      have hlp : MemLp (fun k : Vec3 => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          if k ∈ freqCell L m then derivFormFactor γ x (torusWavevec L m) i j else 0) 2 ballMeasure := by
        refine MemLp.of_bound ?_ ‖v‖ (ae_of_all _ fun k => ?_)
        · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
            (Measurable.of_eval fun j => Measurable.ite (measurableSet_freqCell L m) measurable_const measurable_const)).aestronglyMeasurable
        · by_cases hkm : k ∈ freqCell L m
          · simp [hkm, v]
          · simp only [hkm, ↓reduceIte]; change ‖(0 : Vec3C)‖ ≤ ‖v‖; simp
      exact (L2.integrable_inner (𝕜 := ℂ) u (hlp.toLp _)).congr
        (by filter_upwards [hlp.coeFn_toLp] with k hk; rw [hk])
    have hsum_k : ∀ k : Vec3,
        ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L γ x k i j⟫_ℂ =
        ∑ m ∈ innerModes L, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          if k ∈ freqCell L m then derivFormFactor γ x (torusWavevec L m) i j else 0⟫_ℂ := fun k => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, derivCellFactor, WithLp.equiv_symm_apply, Finset.sum_mul]
      exact Finset.sum_comm
    simp_rw [hsum_k]
    rw [integral_finsetSum _ hi_m]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [hpt_m m]
    rw [integral_const_mul]; ring
  have hfn : (fun x : Vec3 => ⟪u, cellFieldVec L x i⟫_ℂ) =
      fun x => ∑ m ∈ innerModes L, a m * Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) := by
    funext x
    rw [L2.inner_def]
    have hc : ∫ k, ⟪(u : Vec3 → Vec3C) k, (cellFieldVec L x i : Vec3 → Vec3C) k⟫_ℂ ∂ballMeasure =
        ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L 0 x k i j⟫_ℂ ∂ballMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [cellDerivVec_coeFn L 0 x i] with k hk
      change ⟪(u : Vec3 → Vec3C) k, (cellDerivVec L 0 x i : Vec3 → Vec3C) k⟫_ℂ = _
      rw [hk]
    rw [hc, hcell_eq 0 x]
    refine Finset.sum_congr rfl fun m _ => by simp [kPow_zero]
  have hcd : ContDiff ℝ 2 (fun x : Vec3 => ⟪u, cellFieldVec L x i⟫_ℂ) := by
    rw [hfn]
    exact ContDiff.sum fun m _ => contDiff_const.mul (contDiff_two_exp_neg_I_inner (torusWavevec L m))
  refine ⟨hcd, fun x => ?_⟩
  have hfd_exp_mul : ∀ (c : ℂ) (k y : Vec3),
      HasFDerivAt (fun z : Vec3 => c * Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)))
        (c • (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) • ((innerSL ℝ k).smulRight (-Complex.I)))) y := fun c k y => by
    have h0 := hasFDerivAt_exp_neg_I_inner_smul (E := ℂ) k (1 : ℂ) y
    simp only [smul_eq_mul, mul_one] at h0
    exact hasFDerivAt_const_mul_complex h0 c
  have hd1 : ∀ r : Fin 3, coordDeriv r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) x =
      ∑ m ∈ innerModes L, a m * kPow (Pi.single r 1) (torusWavevec L m) *
        Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) := fun r => by
    rw [coordDeriv_eq_fderiv (hcd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r x, hfn]
    have hfd : HasFDerivAt (fun y : Vec3 => ∑ m ∈ innerModes L, a m * Complex.exp (-Complex.I * (⟪torusWavevec L m, y⟫_ℝ : ℂ)))
        (∑ m ∈ innerModes L, a m • (Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) •
          ((innerSL ℝ (torusWavevec L m)).smulRight (-Complex.I)))) x :=
      HasFDerivAt.fun_sum fun m _ => hfd_exp_mul (a m) (torusWavevec L m) x
    rw [hfd.fderiv, clm_sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    change a m * (Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) *
      (⟪torusWavevec L m, stdBasis r⟫_ℝ • (-Complex.I))) = _
    rw [inner_stdBasis_right, kPow_single_one, ← Complex.coe_smul, smul_eq_mul]; ring
  have hd2 : ∀ r : Fin 3, coordDeriv2 r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) x =
      ∑ m ∈ innerModes L, a m * kPow (Pi.single r 2) (torusWavevec L m) *
        Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) := fun r => by
    have hcd1 : ContDiff ℝ 1 (coordDeriv r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ)) :=
      contDiff_coordDeriv hcd r
    change coordDeriv r (coordDeriv r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ)) x = _
    rw [coordDeriv_eq_fderiv hcd1 r x]
    have heq1 : coordDeriv r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) =
        fun y => ∑ m ∈ innerModes L, (a m * kPow (Pi.single r 1) (torusWavevec L m)) *
          Complex.exp (-Complex.I * (⟪torusWavevec L m, y⟫_ℝ : ℂ)) := funext fun y => by
      rw [coordDeriv_eq_fderiv (hcd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r y, hfn]
      have hfd : HasFDerivAt (fun z : Vec3 => ∑ m ∈ innerModes L, a m * Complex.exp (-Complex.I * (⟪torusWavevec L m, z⟫_ℝ : ℂ)))
          (∑ m ∈ innerModes L, a m • (Complex.exp (-Complex.I * (⟪torusWavevec L m, y⟫_ℝ : ℂ)) •
            ((innerSL ℝ (torusWavevec L m)).smulRight (-Complex.I)))) y :=
        HasFDerivAt.fun_sum fun m _ => hfd_exp_mul (a m) (torusWavevec L m) y
      rw [hfd.fderiv, clm_sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      change a m * (Complex.exp (-Complex.I * (⟪torusWavevec L m, y⟫_ℝ : ℂ)) *
        (⟪torusWavevec L m, stdBasis r⟫_ℝ • (-Complex.I))) = _
      rw [inner_stdBasis_right, kPow_single_one, ← Complex.coe_smul, smul_eq_mul]; ring
    rw [heq1]
    have hfd2 : HasFDerivAt (fun y : Vec3 => ∑ m ∈ innerModes L, (a m * kPow (Pi.single r 1) (torusWavevec L m)) *
          Complex.exp (-Complex.I * (⟪torusWavevec L m, y⟫_ℝ : ℂ)))
        (∑ m ∈ innerModes L, (a m * kPow (Pi.single r 1) (torusWavevec L m)) •
          (Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) •
            ((innerSL ℝ (torusWavevec L m)).smulRight (-Complex.I)))) x :=
      HasFDerivAt.fun_sum fun m _ => hfd_exp_mul (a m * kPow (Pi.single r 1) (torusWavevec L m)) (torusWavevec L m) x
    rw [hfd2.fderiv, clm_sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (a m * kPow (Pi.single r 1) (torusWavevec L m)) *
      (Complex.exp (-Complex.I * (⟪torusWavevec L m, x⟫_ℝ : ℂ)) *
        (⟪torusWavevec L m, stdBasis r⟫_ℝ • (-Complex.I))) = _
    rw [inner_stdBasis_right, kPow_single_one, kPow_single_two, ← Complex.coe_smul, smul_eq_mul]; ring
  rw [oneSubLapCutoff_eq_oneSubLapComb]
  have h0_eq : ⟪u, cellFieldVec L x i⟫_ℂ =
      ∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L 0 x k i j⟫_ℂ ∂ballMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cellDerivVec_coeFn L 0 x i] with k hk
    change ⟪(u : Vec3 → Vec3C) k, (cellDerivVec L 0 x i : Vec3 → Vec3C) k⟫_ℂ = _
    rw [hk]
  have hi_γ : ∀ γ : Fin 3 → ℕ,
      Integrable (fun k => ⟪(u : Vec3 → Vec3C) k,
        (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L γ x k i j⟫_ℂ) ballMeasure := fun γ =>
    (L2.integrable_inner (𝕜 := ℂ) u (cellDerivVec L γ x i)).congr
      (by filter_upwards [cellDerivVec_coeFn L γ x i] with k hk; rw [hk])
  rw [h0_eq]; simp_rw [hd1, hd2, ← hcell_eq]
  unfold oneSubLapComb
  rw [← integral_const_mul]
  have hterm_r : ∀ r : Fin 3,
      (cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
          (∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L 0 x k i j⟫_ℂ ∂ballMeasure) +
        2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
          (∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 1) x k i j⟫_ℂ ∂ballMeasure) +
        (cutoff3D (n_e + 2) x : ℂ) *
          (∫ k, ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 2) x k i j⟫_ℂ ∂ballMeasure) =
      ∫ k,
        ((cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L 0 x k i j⟫_ℂ +
          2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 1) x k i j⟫_ℂ +
          (cutoff3D (n_e + 2) x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 2) x k i j⟫_ℂ) ∂ballMeasure := fun r => by
    symm
    have h12 : Integrable (fun k =>
        (cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L 0 x k i j⟫_ℂ +
          2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
            ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 1) x k i j⟫_ℂ) ballMeasure :=
      ((hi_γ 0).const_mul _).add ((hi_γ (Pi.single r 1)).const_mul _)
    rw [integral_add h12 ((hi_γ (Pi.single r 2)).const_mul _),
      integral_add ((hi_γ 0).const_mul _) ((hi_γ (Pi.single r 1)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hi_r : ∀ r : Fin 3, Integrable (fun k =>
      (cutoff3DDeriv2 (n_e + 2) r x : ℂ) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L 0 x k i j⟫_ℂ +
        2 * (cutoff3DDeriv (n_e + 2) r x : ℂ) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 1) x k i j⟫_ℂ +
        (cutoff3D (n_e + 2) x : ℂ) *
          ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => derivCellFactor L (Pi.single r 2) x k i j⟫_ℂ) ballMeasure :=
    fun r => (((hi_γ 0).const_mul _).add ((hi_γ (Pi.single r 1)).const_mul _)).add ((hi_γ (Pi.single r 2)).const_mul _)
  simp_rw [hterm_r]
  rw [← integral_finsetSum Finset.univ (fun r _ => hi_r r),
    ← integral_sub ((hi_γ 0).const_mul _) (integrable_finsetSum Finset.univ fun r _ => hi_r r)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, WithLp.equiv_symm_apply, kernelOneSubLap, oneSubLapComb, Fin.sum_univ_three]
  ring

private lemma cellFactor_sq_bound (L : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (γ : Fin 3 → ℕ), multiDeg γ ≤ 2 → ∀ (x k : Vec3) (i : Fin 3),
      ∑ j : Fin 3, ‖derivCellFactor L γ x k i j‖ ^ 2 ≤ M := by
  let M : ℝ := 3 * (∑ m ∈ innerModes L,
    (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * π ^ 2) ^ 2
  refine ⟨M, by positivity, fun γ hγ x k i => ?_⟩
  have hterm : ∀ j : Fin 3, ‖derivCellFactor L γ x k i j‖ ≤
      ∑ m ∈ innerModes L, (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * π ^ 2 := fun j => by
    unfold derivCellFactor
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    by_cases hkm : k ∈ freqCell L m
    · simp only [hkm, ↓reduceIte]
      unfold derivFormFactor
      by_cases hc : torusWavevec L m = 0 ∨ π ≤ ‖torusWavevec L m‖
      · simp only [hc, ↓reduceIte, norm_zero]; positivity
      · push Not at hc
        have hnc : ¬ (torusWavevec L m = 0 ∨ π ≤ ‖torusWavevec L m‖) := by push Not; exact hc
        simp only [hnc, ↓reduceIte, norm_mul, Complex.norm_real, norm_exp_neg_I_inner, mul_one]
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        have hkpow := norm_kPow_le hγ hc.2.le
        have hpp : ‖Pperp (torusWavevec L m) j i‖ ≤ 1 := by
          simpa [Real.norm_eq_abs] using abs_Pperp_le_one (torusWavevec L m) j i
        calc (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * ‖kPow γ (torusWavevec L m)‖ *
              ‖Pperp (torusWavevec L m) j i‖
            ≤ (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * π ^ 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hkpow (by positivity)) hpp (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
    · simp only [hkm, ↓reduceIte, norm_zero]; positivity
  calc ∑ j : Fin 3, ‖derivCellFactor L γ x k i j‖ ^ 2
      ≤ ∑ _j : Fin 3, (∑ m ∈ innerModes L, (√(2 * π) ^ 3)⁻¹ * (√(2 * ‖torusWavevec L m‖))⁻¹ * π ^ 2) ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hterm j) 2
    _ = M := by simp [M]

private lemma contFactor_sq_bound (γ : Fin 3 → ℕ) (hγ : multiDeg γ ≤ 2) (x k : Vec3) (i : Fin 3) :
    ∑ j : Fin 3, ‖derivFormFactor γ x k i j‖ ^ 2 ≤ 3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹ := by
  simpa only [EuclideanSpace.norm_sq_eq, WithLp.equiv_symm_apply] using norm_sq_derivFormFactor_le hγ x k i

private def remFactorBound (L : ℕ) : Vec3 → ℝ :=
  fun k => 2 * (3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹) + 2 * Classical.choose (cellFactor_sq_bound L)

private lemma integrable_remFactorBound (L : ℕ) : Integrable (remFactorBound L) ballMeasure :=
  ((integrable_inv_norm_ballMeasure.const_mul (3 * π ^ 4 / (2 * (2 * π) ^ 3))).const_mul 2).add
    (integrable_const (2 * Classical.choose (cellFactor_sq_bound L)))

private lemma remFactor_sq_bound (L : ℕ) (γ : Fin 3 → ℕ) (hγ : multiDeg γ ≤ 2) (x k : Vec3) (i : Fin 3) :
    ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2 ≤ remFactorBound L k := by
  have h1 := contFactor_sq_bound γ hγ x k i
  have h2 := (Classical.choose_spec (cellFactor_sq_bound L)).2 γ hγ x k i
  have hsub : ∀ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2 ≤
      2 * ‖derivFormFactor γ x k i j‖ ^ 2 + 2 * ‖derivCellFactor L γ x k i j‖ ^ 2 := fun j => by
    unfold derivRemFactor
    have ht := norm_sub_le (derivFormFactor γ x k i j) (derivCellFactor L γ x k i j)
    nlinarith [norm_nonneg (derivFormFactor γ x k i j), norm_nonneg (derivCellFactor L γ x k i j),
      sq_nonneg (‖derivFormFactor γ x k i j‖ - ‖derivCellFactor L γ x k i j‖),
      pow_le_pow_left₀ (norm_nonneg _) ht 2]
  calc ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2
      ≤ ∑ j : Fin 3, (2 * ‖derivFormFactor γ x k i j‖ ^ 2 + 2 * ‖derivCellFactor L γ x k i j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hsub j
    _ = 2 * (∑ j : Fin 3, ‖derivFormFactor γ x k i j‖ ^ 2) +
          2 * (∑ j : Fin 3, ‖derivCellFactor L γ x k i j‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ remFactorBound L k := by unfold remFactorBound; linarith

/-- Continuum smooth field family `A(x) = Φ(f_x)` on `BallPhotonSpace`. -/
def contSmoothField (n_e : ℝ) (hn : 0 < n_e) :
    SmoothFieldFamily BallPhotonSpace ballConj n_e hn :=
  mkBallSmoothField n_e hn contFieldVec contFieldVec_isReal derivFormFactor
    (integrable_inv_norm_ballMeasure.const_mul (3 * π ^ 4 / (2 * (2 * π) ^ 3)))
    (fun γ _ i j => measurable_derivFormFactor_prod γ i j)
    (fun γ _ k i j => continuous_derivFormFactor_x γ k i j)
    contFactor_sq_bound
    (fun u i => (contFieldVec_contDiff_and_lap n_e u i).1)
    (fun u i x => (contFieldVec_contDiff_and_lap n_e u i).2 x)

/-- Inner-cell smooth field family `Ã_L(x) = Φ(h_x)` on `BallPhotonSpace`. -/
def cellSmoothField (L : ℕ) (hL : 1 ≤ L) (n_e : ℝ) (hn : 0 < n_e) :
    SmoothFieldFamily BallPhotonSpace ballConj n_e hn :=
  mkBallSmoothField n_e hn (cellFieldVec L) (cellFieldVec_isReal hL) (derivCellFactor L)
    (integrable_const (Classical.choose (cellFactor_sq_bound L)))
    (fun γ _ i j => measurable_derivCellFactor_prod L γ i j)
    (fun γ _ k i j => continuous_derivCellFactor_x L γ k i j)
    (fun γ hγ x k i => (Classical.choose_spec (cellFactor_sq_bound L)).2 γ hγ x k i)
    (fun u i => (cellFieldVec_contDiff_and_lap L n_e u i).1)
    (fun u i x => (cellFieldVec_contDiff_and_lap L n_e u i).2 x)

/-- Remainder smooth field family `R_L(x) = Φ(čf_x) = A(x) - Ã_L(x)` on `BallPhotonSpace`. -/
def remSmoothField (L : ℕ) (hL : 1 ≤ L) (n_e : ℝ) (hn : 0 < n_e) :
    SmoothFieldFamily BallPhotonSpace ballConj n_e hn :=
  mkBallSmoothField n_e hn (remFieldVec L) (remFieldVec_isReal hL) (derivRemFactor L)
    (integrable_remFactorBound L)
    (fun γ _ i j => (measurable_derivFormFactor_prod γ i j).sub (measurable_derivCellFactor_prod L γ i j))
    (fun γ _ k i j => (continuous_derivFormFactor_x γ k i j).sub (continuous_derivCellFactor_x L γ k i j))
    (remFactor_sq_bound L)
    (fun u i => by
      have heq : (fun x : Vec3 => ⟪u, remFieldVec L x i⟫_ℂ) =
          fun x => ⟪u, contFieldVec x i⟫_ℂ - ⟪u, cellFieldVec L x i⟫_ℂ :=
        funext fun x => by
          rw [contFieldVec_eq_cell_add_rem L x i, inner_add_right]; ring
      rw [heq]
      exact (contFieldVec_contDiff_and_lap n_e u i).1.sub (cellFieldVec_contDiff_and_lap L n_e u i).1)
    (fun u i x => by
      have heq : (fun y : Vec3 => ⟪u, remFieldVec L y i⟫_ℂ) =
          fun y => ⟪u, contFieldVec y i⟫_ℂ - ⟪u, cellFieldVec L y i⟫_ℂ :=
        funext fun y => by
          rw [contFieldVec_eq_cell_add_rem L y i, inner_add_right]; ring
      have hc1 := (contFieldVec_contDiff_and_lap n_e u i).1
      have hc2 := (cellFieldVec_contDiff_and_lap L n_e u i).1
      have hd1 : ∀ r : Fin 3, coordDeriv r (fun y => ⟪u, contFieldVec y i⟫_ℂ - ⟪u, cellFieldVec L y i⟫_ℂ) x =
          coordDeriv r (fun y => ⟪u, contFieldVec y i⟫_ℂ) x -
            coordDeriv r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) x := fun r => by
        rw [coordDeriv_eq_fderiv ((hc1.sub hc2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r x,
          coordDeriv_eq_fderiv (hc1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r x,
          coordDeriv_eq_fderiv (hc2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r x,
          fderiv_fun_sub (hc1.differentiable (by norm_num) x) (hc2.differentiable (by norm_num) x)]
        rfl
      have hd2 : ∀ r : Fin 3, coordDeriv2 r (fun y => ⟪u, contFieldVec y i⟫_ℂ - ⟪u, cellFieldVec L y i⟫_ℂ) x =
          coordDeriv2 r (fun y => ⟪u, contFieldVec y i⟫_ℂ) x -
            coordDeriv2 r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) x := fun r => by
        have hf1 := contDiff_coordDeriv hc1 r
        have hf2 := contDiff_coordDeriv hc2 r
        have hfn : coordDeriv r (fun y => ⟪u, contFieldVec y i⟫_ℂ - ⟪u, cellFieldVec L y i⟫_ℂ) =
            fun y => coordDeriv r (fun z => ⟪u, contFieldVec z i⟫_ℂ) y -
              coordDeriv r (fun z => ⟪u, cellFieldVec L z i⟫_ℂ) y := funext fun y => by
          rw [coordDeriv_eq_fderiv ((hc1.sub hc2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r y,
            coordDeriv_eq_fderiv (hc1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r y,
            coordDeriv_eq_fderiv (hc2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r y,
            fderiv_fun_sub (hc1.differentiable (by norm_num) y) (hc2.differentiable (by norm_num) y)]
          rfl
        change coordDeriv r (coordDeriv r (fun y => ⟪u, contFieldVec y i⟫_ℂ - ⟪u, cellFieldVec L y i⟫_ℂ)) x =
          coordDeriv r (coordDeriv r (fun y => ⟪u, contFieldVec y i⟫_ℂ)) x -
            coordDeriv r (coordDeriv r (fun y => ⟪u, cellFieldVec L y i⟫_ℂ)) x
        rw [hfn, coordDeriv_eq_fderiv (hf1.sub hf2) r x,
          coordDeriv_eq_fderiv hf1 r x, coordDeriv_eq_fderiv hf2 r x,
          fderiv_fun_sub (hf1.differentiable (by simp) x) (hf2.differentiable (by simp) x)]
        rfl
      rw [heq, oneSubLapCutoff_eq_oneSubLapComb]
      simp_rw [hd1, hd2]
      rw [oneSubLapComb_sub,
        ← oneSubLapCutoff_eq_oneSubLapComb (n_e + 2) (fun y => ⟪u, contFieldVec y i⟫_ℂ) x,
        ← oneSubLapCutoff_eq_oneSubLapComb (n_e + 2) (fun y => ⟪u, cellFieldVec L y i⟫_ℂ) x,
        (contFieldVec_contDiff_and_lap n_e u i).2 x, (cellFieldVec_contDiff_and_lap L n_e u i).2 x]
      have hi1 : Integrable (fun k => ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap derivFormFactor (n_e + 2) x k i j⟫_ℂ) ballMeasure := by
        have hB1 : Integrable (fun k => 7 * sobCutConst * (3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹)) ballMeasure :=
          (integrable_inv_norm_ballMeasure.const_mul (3 * π ^ 4 / (2 * (2 * π) ^ 3))).const_mul (7 * sobCutConst)
        have hmeas : AEStronglyMeasurable (fun k => ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
            kernelOneSubLap derivFormFactor (n_e + 2) x k i j⟫_ℂ) ballMeasure := by
          refine (Lp.aestronglyMeasurable u).inner ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
            (Measurable.of_eval fun j => ?_)).aestronglyMeasurable
          unfold kernelOneSubLap oneSubLapComb
          refine (measurable_const.mul (measurable_derivFormFactor 0 x i j)).sub
            (Finset.measurable_sum Finset.univ fun r _ =>
              ((measurable_const.mul (measurable_derivFormFactor 0 x i j)).add
                (measurable_const.mul (measurable_derivFormFactor (Pi.single r 1) x i j))).add
                (measurable_const.mul (measurable_derivFormFactor (Pi.single r 2) x i j)))
        have hu_sq : Integrable (fun k => ‖(u : Vec3 → Vec3C) k‖ ^ 2) ballMeasure :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
        refine ((hu_sq.add hB1).const_mul (1 / 2)).mono' hmeas (ae_of_all _ fun k => ?_)
        have hcs := norm_inner_le_norm (𝕜 := ℂ) ((u : Vec3 → Vec3C) k)
          ((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap derivFormFactor (n_e + 2) x k i j)
        have hv : ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
            kernelOneSubLap derivFormFactor (n_e + 2) x k i j)‖ ^ 2 ≤
            7 * sobCutConst * (3 * π ^ 4 / (2 * (2 * π) ^ 3) * (‖k‖)⁻¹) := by
          rw [EuclideanSpace.norm_sq_eq]
          exact sum_norm_sq_kernelOneSubLap_le derivFormFactor (n_e + 2) contFactor_sq_bound x k i
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖(u : Vec3 → Vec3C) k‖ -
          ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap derivFormFactor (n_e + 2) x k i j)‖)]
      have hi2 : Integrable (fun k => ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
          kernelOneSubLap (derivCellFactor L) (n_e + 2) x k i j⟫_ℂ) ballMeasure := by
        let M := Classical.choose (cellFactor_sq_bound L)
        have hmeas : AEStronglyMeasurable (fun k => ⟪(u : Vec3 → Vec3C) k, (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
            kernelOneSubLap (derivCellFactor L) (n_e + 2) x k i j⟫_ℂ) ballMeasure := by
          refine (Lp.aestronglyMeasurable u).inner ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).measurable.comp
            (Measurable.of_eval fun j => ?_)).aestronglyMeasurable
          unfold kernelOneSubLap oneSubLapComb
          refine (measurable_const.mul (measurable_derivCellFactor L 0 x i j)).sub
            (Finset.measurable_sum Finset.univ fun r _ =>
              ((measurable_const.mul (measurable_derivCellFactor L 0 x i j)).add
                (measurable_const.mul (measurable_derivCellFactor L (Pi.single r 1) x i j))).add
                (measurable_const.mul (measurable_derivCellFactor L (Pi.single r 2) x i j)))
        have hu_sq : Integrable (fun k => ‖(u : Vec3 → Vec3C) k‖ ^ 2) ballMeasure :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
        refine ((hu_sq.add (integrable_const (7 * sobCutConst * M))).const_mul (1 / 2)).mono' hmeas (ae_of_all _ fun k => ?_)
        have hcs := norm_inner_le_norm (𝕜 := ℂ) ((u : Vec3 → Vec3C) k)
          ((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap (derivCellFactor L) (n_e + 2) x k i j)
        have hv : ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j =>
            kernelOneSubLap (derivCellFactor L) (n_e + 2) x k i j)‖ ^ 2 ≤ 7 * sobCutConst * M := by
          rw [EuclideanSpace.norm_sq_eq]
          exact sum_norm_sq_kernelOneSubLap_le (derivCellFactor L) (n_e + 2)
            (Classical.choose_spec (cellFactor_sq_bound L)).2 x k i
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖(u : Vec3 → Vec3C) k‖ -
          ‖((WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelOneSubLap (derivCellFactor L) (n_e + 2) x k i j)‖)]
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      simp only [PiLp.inner_apply, RCLike.inner_apply, WithLp.equiv_symm_apply, kernelOneSubLap, derivRemFactor,
        oneSubLapComb_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring)

/-- Exact coefficient additivity: `(contSmoothField n_e hn).coeff p = (cellSmoothField L hL n_e hn).coeff p + (remSmoothField L hL n_e hn).coeff p`. -/
lemma contSmoothField_coeff_eq_cell_add_rem {L : ℕ} (hL : 1 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    (p : SobolevIdx) :
    (contSmoothField n_e hn).coeff p =
      (cellSmoothField L hL n_e hn).coeff p + (remSmoothField L hL n_e hn).coeff p := by
  have hW : 0 < n_e + 2 := by linarith
  apply Lp.ext
  have h1 : ((contSmoothField n_e hn).coeff p : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff derivFormFactor (n_e + 2) p.1 p.2 j k :=
    (memLp_kernelFourierCoeff derivFormFactor hW
      (integrable_inv_norm_ballMeasure.const_mul (3 * π ^ 4 / (2 * (2 * π) ^ 3)))
      (fun γ _ i j => measurable_derivFormFactor_prod γ i j)
      (fun γ _ k i j => continuous_derivFormFactor_x γ k i j)
      contFactor_sq_bound
      p.1 p.2).coeFn_toLp
  have h2 : ((cellSmoothField L hL n_e hn).coeff p : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff (derivCellFactor L) (n_e + 2) p.1 p.2 j k :=
    (memLp_kernelFourierCoeff (derivCellFactor L) hW
      (integrable_const (Classical.choose (cellFactor_sq_bound L)))
      (fun γ _ i j => measurable_derivCellFactor_prod L γ i j)
      (fun γ _ k i j => continuous_derivCellFactor_x L γ k i j)
      (fun γ hγ x k i => (Classical.choose_spec (cellFactor_sq_bound L)).2 γ hγ x k i)
      p.1 p.2).coeFn_toLp
  have h3 : ((remSmoothField L hL n_e hn).coeff p : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff (derivRemFactor L) (n_e + 2) p.1 p.2 j k :=
    (memLp_kernelFourierCoeff (derivRemFactor L) hW
      (integrable_remFactorBound L)
      (fun γ _ i j => (measurable_derivFormFactor_prod γ i j).sub (measurable_derivCellFactor_prod L γ i j))
      (fun γ _ k i j => (continuous_derivFormFactor_x γ k i j).sub (continuous_derivCellFactor_x L γ k i j))
      (remFactor_sq_bound L)
      p.1 p.2).coeFn_toLp
  filter_upwards [Lp.coeFn_add ((cellSmoothField L hL n_e hn).coeff p) ((remSmoothField L hL n_e hn).coeff p),
    h1, h2, h3] with k hadd hk1 hk2 hk3
  rw [hadd, Pi.add_apply, hk1, hk2, hk3]
  ext j
  change kernelFourierCoeff derivFormFactor (n_e + 2) p.1 p.2 j k =
    kernelFourierCoeff (derivCellFactor L) (n_e + 2) p.1 p.2 j k +
      kernelFourierCoeff (derivRemFactor L) (n_e + 2) p.1 p.2 j k
  unfold kernelFourierCoeff fourier3DCoeff
  have hc_cont : Continuous fun x : Vec3 =>
      fourier3DMode (n_e + 2) (-p.1) x * kernelOneSubLap derivFormFactor (n_e + 2) x k p.2 j :=
    (continuous_fourier3DMode (n_e + 2) (-p.1)).mul
      (continuous_kernelOneSubLap_x derivFormFactor (n_e + 2) (fun γ _ k i j => continuous_derivFormFactor_x γ k i j) k p.2 j)
  have hc_cell : Continuous fun x : Vec3 =>
      fourier3DMode (n_e + 2) (-p.1) x * kernelOneSubLap (derivCellFactor L) (n_e + 2) x k p.2 j :=
    (continuous_fourier3DMode (n_e + 2) (-p.1)).mul
      (continuous_kernelOneSubLap_x (derivCellFactor L) (n_e + 2) (fun γ _ k i j => continuous_derivCellFactor_x L γ k i j) k p.2 j)
  have hsub_eq : (fun x : Vec3 =>
      fourier3DMode (n_e + 2) (-p.1) x * kernelOneSubLap (derivRemFactor L) (n_e + 2) x k p.2 j) =
      fun x => fourier3DMode (n_e + 2) (-p.1) x * kernelOneSubLap derivFormFactor (n_e + 2) x k p.2 j -
        fourier3DMode (n_e + 2) (-p.1) x * kernelOneSubLap (derivCellFactor L) (n_e + 2) x k p.2 j := by
    funext x; simp only [kernelOneSubLap, derivRemFactor, oneSubLapComb_sub, mul_sub]
  rw [hsub_eq, integral_sub (hc_cont.continuousOn.integrableOn_compact (isCompact_closedCenteredCube (n_e + 2)))
    (hc_cell.continuousOn.integrableOn_compact (isCompact_closedCenteredCube (n_e + 2)))]
  ring

/-- Simultaneous a.e. decomposition `A(q) = Ã_L(q) + R_L(q)` in `C(𝒞_e, ℝ³)` (T4). -/
theorem contField_eq_cell_add_rem_ae {L : ℕ} (hL : 1 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι : Type*} (b : HilbertBasis ι ℂ BallPhotonSpace) :
    ((contSmoothField n_e hn).fieldLp b : QSpace ι → FieldContSpace n_e) =ᵐ[qMeasure ι]
      fun q => ((cellSmoothField L hL n_e hn).fieldLp b : QSpace ι → FieldContSpace n_e) q +
        ((remSmoothField L hL n_e hn).fieldLp b : QSpace ι → FieldContSpace n_e) q :=
  SmoothFieldFamily.fieldLp_add_ae (contSmoothField n_e hn) (cellSmoothField L hL n_e hn)
    (remSmoothField L hL n_e hn) (contSmoothField_coeff_eq_cell_add_rem hL hn) b

/-- Weighted `ω⁻¹` sum bound for `remSmoothField` Fourier coefficients (Lemma 5.2(a) + Parseval). -/
lemma remSmoothField_weighted_tsum_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e) :
    ∑' p : SobolevIdx,
      ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ‖(((remSmoothField L (by omega) n_e hn).coeff p :
        BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) ≤
      ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := by
  have hW : 0 < n_e + 2 := by linarith
  have hρ1 : 1 ≤ √3 * (n_e + 2) / 2 := by
    have hrt3 : (1 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have hP := kernelFourierCoeff_weighted_parseval (derivRemFactor L) hW
    (integrable_remFactorBound L)
    (fun γ _ i j => (measurable_derivFormFactor_prod γ i j).sub (measurable_derivCellFactor_prod L γ i j))
    (fun γ _ k i j => (continuous_derivFormFactor_x γ k i j).sub (continuous_derivCellFactor_x L γ k i j))
    (remFactor_sq_bound L)
    (fun k => ENNReal.ofReal ((‖k‖)⁻¹)) (continuous_norm.measurable.inv.ennreal_ofReal)
  have hlhs_eq : (∑' p : SobolevIdx,
      ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ‖(((remSmoothField L (by omega) n_e hn).coeff p :
        BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2)) =
      ENNReal.ofReal ((n_e + 2)⁻¹ ^ 3) *
        ∫⁻ x in closedCenteredCube (n_e + 2),
          ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹) * ENNReal.ofReal
            (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2) := by
    rw [← hP]
    refine tsum_congr fun p => lintegral_congr fun k => ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg k))]
    rfl
  rw [hlhs_eq]
  have hinner_x : ∀ x ∈ closedCenteredCube (n_e + 2),
      ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹) * ENNReal.ofReal
          (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2) ≤
        ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := fun x hx => by
    have hx_norm : ‖x‖ ≤ √3 * (n_e + 2) / 2 := norm_le_of_mem_closedCenteredCube hW.le hx
    have hpt : ∀ k : Vec3,
        ENNReal.ofReal ((‖k‖)⁻¹) * ENNReal.ofReal
            (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2) ≤
        ENNReal.ofReal sobCutConst *
          (ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2) +
            ∑ r : Fin 3, ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2) +
            ∑ r : Fin 3, ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2)) := fun k => by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg k)),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
        ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
        ← ENNReal.ofReal_mul sobCutConst_pos.le]
      apply ENNReal.ofReal_le_ofReal
      have hcomb : ∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2 ≤
          sobCutConst * ((∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2) +
            (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2) +
            (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2)) := by
        calc ∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2
            ≤ ∑ i : Fin 3, ∑ j : Fin 3, sobCutConst * (‖derivRemFactor L 0 x k i j‖ ^ 2 +
                ∑ r : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2 +
                ∑ r : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_sq_oneSubLapComb_le (n_e + 2) x _ _ _
          _ = sobCutConst * ((∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2) +
                (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2) +
                (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2)) := by
              simp only [Fin.sum_univ_three]; ring
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 (norm_nonneg k))
      calc (‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2
          ≤ (‖k‖)⁻¹ * (sobCutConst * ((∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2) +
              (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2) +
              (∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2))) := hmul
        _ = sobCutConst * ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2 +
              (∑ r : Fin 3, (‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2) +
              (∑ r : Fin 3, (‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2)) := by
            simp only [← Finset.mul_sum]; ring
    have hm_γ : ∀ γ : Fin 3 → ℕ, Measurable fun k : Vec3 =>
        ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L γ x k i j‖ ^ 2) := fun γ =>
      (continuous_norm.measurable.inv.mul (Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ => (measurable_derivRemFactor L γ x i j).norm.pow_const 2)).ennreal_ofReal
    calc ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹) * ENNReal.ofReal
            (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2)
        ≤ ENNReal.ofReal sobCutConst *
            ((∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2)) +
              (∑ r : Fin 3, ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2)) +
              (∑ r : Fin 3, ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 2) x k i j‖ ^ 2))) := by
          have hm01 : Measurable (fun k : Vec3 =>
              ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L 0 x k i j‖ ^ 2) +
              ∑ r : Fin 3, ENNReal.ofReal ((‖k‖)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, ‖derivRemFactor L (Pi.single r 1) x k i j‖ ^ 2)) :=
            (hm_γ 0).add (Finset.measurable_sum _ fun r _ => hm_γ (Pi.single r 1))
          rw [← lintegral_finsetSum _ fun r _ => hm_γ (Pi.single r 1),
            ← lintegral_finsetSum _ fun r _ => hm_γ (Pi.single r 2),
            ← lintegral_add_left (hm_γ 0),
            ← lintegral_add_left hm01,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt
      _ ≤ ENNReal.ofReal sobCutConst *
            (ENNReal.ofReal (C_E * errVarsigma L (√3 * (n_e + 2) / 2)) +
              (∑ _r : Fin 3, ENNReal.ofReal (C_E * errVarsigma L (√3 * (n_e + 2) / 2))) +
              (∑ _r : Fin 3, ENNReal.ofReal (C_E * errVarsigma L (√3 * (n_e + 2) / 2)))) := by
          gcongr
          · exact lem_errorkernel_a_lintegral hL (by simp [multiDeg]) hρ1 hx_norm
          · exact lem_errorkernel_a_lintegral hL (multiDeg_single_one _) hρ1 hx_norm
          · exact lem_errorkernel_a_lintegral hL (multiDeg_single_two _) hρ1 hx_norm
      _ = ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := by
          have hnn : 0 ≤ C_E * errVarsigma L (√3 * (n_e + 2) / 2) := by
            have := C_E_pos; unfold errVarsigma
            have := rL_pos (by omega : 1 ≤ L); have := dL_pos (by omega : 1 ≤ L); positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add hnn (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul sobCutConst_pos.le]
          congr 1; ring
  calc ENNReal.ofReal ((n_e + 2)⁻¹ ^ 3) *
        ∫⁻ x in closedCenteredCube (n_e + 2),
          ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹) * ENNReal.ofReal
            (∑ i : Fin 3, ∑ j : Fin 3, ‖kernelOneSubLap (derivRemFactor L) (n_e + 2) x k i j‖ ^ 2)
      ≤ ENNReal.ofReal ((n_e + 2)⁻¹ ^ 3) *
          ∫⁻ _x in closedCenteredCube (n_e + 2),
            ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' (measurableSet_closedCenteredCube (n_e + 2)) hinner_x) zero_le
    _ = ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := by
        rw [setLIntegral_const, volume_closedCenteredCube hW.le, ← mul_assoc, mul_comm (ENNReal.ofReal ((n_e + 2)⁻¹ ^ 3)),
          mul_assoc, ← ENNReal.ofReal_mul (by positivity), show (n_e + 2)⁻¹ ^ 3 * (n_e + 2) ^ 3 = 1 by field_simp [hW.ne'],
          ENNReal.ofReal_one, mul_one]

/-- Unweighted `L²` sum bound for `remSmoothField` Fourier coefficients (`≤ 7 π sobCutConst C_E ς`). -/
lemma remSmoothField_tsum_norm_sq_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e) :
    ∑' p : SobolevIdx, ‖(remSmoothField L (by omega) n_e hn).coeff p‖ ^ 2 ≤
      7 * sobCutConst * π * C_E * errVarsigma L (√3 * (n_e + 2) / 2) := by
  have hpi := pi_pos
  have hnn : 0 ≤ 7 * sobCutConst * π * C_E * errVarsigma L (√3 * (n_e + 2) / 2) := by
    have := sobCutConst_pos; have := C_E_pos; unfold errVarsigma
    have := rL_pos (by omega : 1 ≤ L); have := dL_pos (by omega : 1 ≤ L); positivity
  have hzero_ae : ∀ᵐ k ∂ballMeasure, k ≠ 0 := by
    rw [ae_iff]
    have hsub : {k : Vec3 | ¬ k ≠ 0} = ({0} : Set Vec3) := by ext k; simp
    rw [hsub]
    exact (Measure.restrict_apply_eq_zero (measurableSet_singleton 0).nullMeasurableSet).2
      (measure_mono_null Set.inter_subset_left (measure_singleton 0))
  have henn : ENNReal.ofReal (∑' p : SobolevIdx, ‖(remSmoothField L (by omega) n_e hn).coeff p‖ ^ 2) ≤
      ENNReal.ofReal (7 * sobCutConst * π * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (remSmoothField L (by omega) n_e hn).summable_norm_sq]
    have hpt : ∀ p : SobolevIdx,
        ENNReal.ofReal (‖(remSmoothField L (by omega) n_e hn).coeff p‖ ^ 2) ≤
        ENNReal.ofReal π * ∫⁻ k in BallRegion, ENNReal.ofReal
          ((‖k‖)⁻¹ * ‖(((remSmoothField L (by omega) n_e hn).coeff p : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) := fun p => by
      rw [lp_ofReal_norm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ballRegion, hzero_ae] with k hk hk0
      rw [Metric.mem_ball, dist_zero_right] at hk
      rw [← ENNReal.ofReal_mul hpi.le]
      apply ENNReal.ofReal_le_ofReal
      have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
      have h1 : (1 : ℝ) ≤ π * (‖k‖)⁻¹ := by rw [← div_eq_mul_inv, one_le_div hkn]; exact hk.le
      nlinarith [sq_nonneg ‖(((remSmoothField L (by omega) n_e hn).coeff p : BallPhotonSpace) : Vec3 → Vec3C) k‖]
    calc ∑' p : SobolevIdx, ENNReal.ofReal (‖(remSmoothField L (by omega) n_e hn).coeff p‖ ^ 2)
        ≤ ∑' p : SobolevIdx, ENNReal.ofReal π * ∫⁻ k in BallRegion, ENNReal.ofReal
            ((‖k‖)⁻¹ * ‖(((remSmoothField L (by omega) n_e hn).coeff p : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) :=
          ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal π * ∑' p : SobolevIdx, ∫⁻ k in BallRegion, ENNReal.ofReal
            ((‖k‖)⁻¹ * ‖(((remSmoothField L (by omega) n_e hn).coeff p : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal π * ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := by
          gcongr; exact remSmoothField_weighted_tsum_le hL hn
      _ = ENNReal.ofReal (7 * sobCutConst * π * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) := by
          rw [← ENNReal.ofReal_mul hpi.le]; congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 henn

/-- Vacuum `L²` supremum-norm bound for `remSmoothField`. -/
theorem remSmoothField_lintegral_norm_sq_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι : Type*} (b : HilbertBasis ι ℂ BallPhotonSpace) :
    ∫⁻ q, ENNReal.ofReal (‖((remSmoothField L (by omega) n_e hn).fieldLp b :
        QSpace ι → FieldContSpace n_e) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E *
        errVarsigma L (√3 * (n_e + 2) / 2)) := by
  have hCS : 0 ≤ sobolevWeightSum (n_e + 2) := (sobolevWeightSum_pos (by linarith)).le
  refine ((remSmoothField L (by omega) n_e hn).lintegral_fieldLp_norm_sq_le b).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left (remSmoothField_tsum_norm_sq_le hL hn) hCS
  linarith

/-- **Remainder supremum-norm `dΓ(ω)` relative bound** (Section 5.4 Step 2):
`∫⁻ ‖R_L(q)‖²_∞ ‖Ψ(q)‖² dq ≤ 56 C_S C_cut C_E ς · dΓ(ω)[Ψ] + 28 C_S C_cut π C_E ς · ‖Ψ‖²`. -/
theorem remSmoothField_lintegral_sup_sq_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ BallPhotonSpace) (hb : ∀ a, ballConj.toEquiv (b a) = b a)
    (Ψ : Lp K 2 (qMeasure ι)) :
    ∫⁻ q, ENNReal.ofReal (‖((remSmoothField L (by omega) n_e hn).fieldLp b :
        QSpace ι → FieldContSpace n_e) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E *
          errVarsigma L (√3 * (n_e + 2) / 2)) *
        dGammaTensorForm ballConj b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero Ψ +
      ENNReal.ofReal (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E *
          errVarsigma L (√3 * (n_e + 2) / 2) * ‖Ψ‖ ^ 2) := by
  let F := remSmoothField L (by omega) n_e hn
  let I : SobolevIdx → ℝ≥0∞ := fun p =>
    ∫⁻ k in BallRegion, ENNReal.ofReal ((‖k‖)⁻¹ * ‖((F.coeff p : BallPhotonSpace) : Vec3 → Vec3C) k‖ ^ 2)
  have hI_sum_le : ∑' p : SobolevIdx, I p ≤
      ENNReal.ofReal (7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2)) :=
    remSmoothField_weighted_tsum_le hL hn
  have hI_sum_ne_top : ∑' p : SobolevIdx, I p ≠ ⊤ :=
    (hI_sum_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hI_ne_top : ∀ p : SobolevIdx, I p ≠ ⊤ := fun p =>
    ((ENNReal.le_tsum p).trans_lt (lt_top_iff_ne_top.2 hI_sum_ne_top)).ne
  let C : SobolevIdx → ℝ := fun p => √((I p).toReal)
  have hC_sq : ∀ p : SobolevIdx, C p ^ 2 = (I p).toReal := fun p =>
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hC_summ : Summable fun p : SobolevIdx => C p ^ 2 :=
    (ENNReal.summable_toReal hI_sum_ne_top).congr fun p => (hC_sq p).symm
  have hC_tsum_le : ∑' p : SobolevIdx, C p ^ 2 ≤
      7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2) := by
    have hnn : 0 ≤ 7 * sobCutConst * C_E * errVarsigma L (√3 * (n_e + 2) / 2) := by
      have := sobCutConst_pos; have := C_E_pos; unfold errVarsigma
      have := rL_pos (by omega : 1 ≤ L); have := dL_pos (by omega : 1 ≤ L); positivity
    have h1 : ENNReal.ofReal (∑' p : SobolevIdx, C p ^ 2) = ∑' p : SobolevIdx, I p := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hC_summ]
      refine tsum_congr fun p => by rw [hC_sq p, ENNReal.ofReal_toReal (hI_ne_top p)]
    exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (h1.symm ▸ hI_sum_le)
  have hrel : ∀ p : SobolevIdx,
      (∀ x : ballOmegaOp.toPMap.domain, ‖⟪F.coeff p, (x : BallPhotonSpace)⟫_ℂ‖ ^ 2 ≤
          C p ^ 2 * (⟪(x : BallPhotonSpace), ballOmegaOp.toPMap x⟫_ℂ).re) ∧
      (∀ x : ballOmegaOp.toPMap.domain, ‖⟪ballConj.toEquiv (F.coeff p), (x : BallPhotonSpace)⟫_ℂ‖ ^ 2 ≤
          C p ^ 2 * (⟪(x : BallPhotonSpace), ballOmegaOp.toPMap x⟫_ℂ).re) := fun p => by
    have hbd := ballOmegaCLM_inner_sq_le_of_lintegral (F.coeff p) (Real.sqrt_nonneg _)
      (by rw [hC_sq p, ENNReal.ofReal_toReal (hI_ne_top p)])
    exact ⟨fun x => hbd.1 x.1, fun x => hbd.2 x.1⟩
  have hmain := F.lintegral_sup_sq_mul_norm_sq_le b hb ballOmegaOp ballOmegaOp_isSemiboundedBelow_zero
    C hC_summ (fun p => (hrel p).1) (fun p => (hrel p).2) Ψ
  have hCS_pos : 0 < sobolevWeightSum (n_e + 2) := sobolevWeightSum_pos (by linarith)
  refine hmain.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have h1 := mul_le_mul_of_nonneg_left hC_tsum_le (by positivity : 0 ≤ 8 * sobolevWeightSum (n_e + 2))
    linarith
  · apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_left (remSmoothField_tsum_norm_sq_le hL hn)
      (by positivity : 0 ≤ 4 * sobolevWeightSum (n_e + 2))
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖Ψ‖)
    linarith

/-! #### Part 4.4: Generic Finite-Dimensional Torus Smooth Field Builder, Concrete Torus Families & Bounds -/

/-- Generic constructor of a `SmoothFieldFamily` on a finite-dimensional `EuclideanSpace ℂ ι`
from exponential mode vectors `vec x i q = amp i q * exp (-i ⟪κ q, x⟫)`. -/
private def mkTorusSmoothField {ι : Type*} [Fintype ι] (J : Conjugation (EuclideanSpace ℂ ι))
    (n_e : ℝ) (hn : 0 < n_e) (κ : ι → Vec3) (amp : Fin 3 → ι → ℂ)
    (hreal : ∀ (x : Vec3) (i : Fin 3),
      J.IsReal ((WithLp.equiv 2 (ι → ℂ)).symm fun q =>
        amp i q * Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ)))) :
    SmoothFieldFamily (EuclideanSpace ℂ ι) J n_e hn := by
  have hW : 0 < n_e + 2 := by linarith
  let v : Vec3 → Fin 3 → EuclideanSpace ℂ ι := fun x i =>
    (WithLp.equiv 2 (ι → ℂ)).symm fun q => amp i q * Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ))
  let g : (Fin 3 → ℕ) → Vec3 → Fin 3 → ι → ℂ := fun γ x i q =>
    amp i q * kPow γ (κ q) * Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ))
  let lap : Vec3 → Fin 3 → ι → ℂ := fun x i q =>
    oneSubLapComb (n_e + 2) x (g 0 x i q) (fun r => g (Pi.single r 1) x i q) (fun r => g (Pi.single r 2) x i q)
  have hcd_q : ∀ (i : Fin 3) (q : ι), ContDiff ℝ 2 (fun x : Vec3 => v x i q) := fun i q =>
    contDiff_const.mul (contDiff_two_exp_neg_I_inner (κ q))
  have hlap_q : ∀ (i : Fin 3) (q : ι) (x : Vec3),
      oneSubLapCutoff (n_e + 2) (fun y => v y i q) x = lap x i q := fun i q x => by
    rw [oneSubLapCutoff_eq_oneSubLapComb]
    have h0 : v x i q = g 0 x i q := by simp [v, g, kPow_zero]
    have hfd_exp_mul : ∀ (c : ℂ) (k y : Vec3),
        HasFDerivAt (fun z : Vec3 => c * Complex.exp (-Complex.I * (⟪k, z⟫_ℝ : ℂ)))
          (c • (Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) • ((innerSL ℝ k).smulRight (-Complex.I)))) y := fun c k y => by
      have h0' := hasFDerivAt_exp_neg_I_inner_smul (E := ℂ) k (1 : ℂ) y
      simp only [smul_eq_mul, mul_one] at h0'
      exact hasFDerivAt_const_mul_complex h0' c
    have h1 : ∀ r : Fin 3, coordDeriv r (fun y => v y i q) x = g (Pi.single r 1) x i q := fun r => by
      have hcd1 := (hcd_q i q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      rw [coordDeriv_eq_fderiv hcd1 r x]
      have hv_fn : (fun y : Vec3 => v y i q) = fun y => amp i q * Complex.exp (-Complex.I * (⟪κ q, y⟫_ℝ : ℂ)) := rfl
      have hfd := hfd_exp_mul (amp i q) (κ q) x
      rw [hv_fn, hfd.fderiv]
      change amp i q * (Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ)) * (⟪κ q, stdBasis r⟫_ℝ • (-Complex.I))) = _
      dsimp only [g]
      rw [inner_stdBasis_right, kPow_single_one, ← Complex.coe_smul, smul_eq_mul]; ring
    have h2 : ∀ r : Fin 3, coordDeriv2 r (fun y => v y i q) x = g (Pi.single r 2) x i q := fun r => by
      have heq : coordDeriv r (fun y => v y i q) =
          fun y => (amp i q * kPow (Pi.single r 1) (κ q)) * Complex.exp (-Complex.I * (⟪κ q, y⟫_ℝ : ℂ)) :=
        funext fun y => by
          have hcd1 := (hcd_q i q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
          rw [coordDeriv_eq_fderiv hcd1 r y]
          have hv_fn : (fun z : Vec3 => v z i q) = fun z => amp i q * Complex.exp (-Complex.I * (⟪κ q, z⟫_ℝ : ℂ)) := rfl
          have hfd := hfd_exp_mul (amp i q) (κ q) y
          rw [hv_fn, hfd.fderiv]
          change amp i q * (Complex.exp (-Complex.I * (⟪κ q, y⟫_ℝ : ℂ)) * (⟪κ q, stdBasis r⟫_ℝ • (-Complex.I))) = _
          rw [inner_stdBasis_right, kPow_single_one, ← Complex.coe_smul, smul_eq_mul]; ring
      change coordDeriv r (coordDeriv r (fun y => v y i q)) x = _
      rw [heq, coordDeriv_eq_fderiv
        ((contDiff_const.mul (contDiff_two_exp_neg_I_inner (κ q))).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r x]
      have hfd := hfd_exp_mul (amp i q * kPow (Pi.single r 1) (κ q)) (κ q) x
      rw [hfd.fderiv]
      change (amp i q * kPow (Pi.single r 1) (κ q)) *
        (Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ)) * (⟪κ q, stdBasis r⟫_ℝ • (-Complex.I))) = _
      dsimp only [g]
      rw [inner_stdBasis_right, kPow_single_one, kPow_single_two, ← Complex.coe_smul, smul_eq_mul]; ring
    rw [h0]; simp_rw [h1, h2]; rfl
  have hcont_lap : ∀ (i : Fin 3) (q : ι), Continuous fun x : Vec3 => lap x i q := fun i q => by
    have heq : (fun x : Vec3 => lap x i q) = oneSubLapCutoff (n_e + 2) (fun y => v y i q) :=
      funext fun x => (hlap_q i q x).symm
    rw [heq]
    exact continuous_oneSubLapCutoff (n_e + 2) (hcd_q i q)
  let c : SobolevIdx → EuclideanSpace ℂ ι := fun p =>
    (WithLp.equiv 2 (ι → ℂ)).symm fun q => fourier3DCoeff (n_e + 2) (fun x => lap x p.2 q) p.1
  have hsumm : Summable fun p : SobolevIdx => ‖c p‖ ^ 2 := by
    have hsumm_i : ∀ i : Fin 3, Summable fun n : Fin 3 → ℤ => ‖c (n, i)‖ ^ 2 := fun i => by
      have heq : (fun n : Fin 3 → ℤ => ‖c (n, i)‖ ^ 2) =
          fun n => ∑ q : ι, ‖fourier3DCoeff (n_e + 2) (fun x => lap x i q) n‖ ^ 2 :=
        funext fun n => EuclideanSpace.norm_sq_eq (c (n, i))
      rw [heq]
      exact summable_sum fun q _ => (hasSum_sq_fourier3DCoeff hW (hcont_lap i q)).summable
    have hprod : Summable fun p : Fin 3 × (Fin 3 → ℤ) => ‖c (p.2, p.1)‖ ^ 2 :=
      (summable_prod_of_nonneg fun _ => sq_nonneg _).2
        ⟨fun i => hsumm_i i, (hasSum_fintype _).summable⟩
    exact (Equiv.prodComm (Fin 3) (Fin 3 → ℤ)).summable_iff.1 hprod
  refine
    { vec := v
      vec_isReal := hreal
      coeff := c
      summable_norm_sq := hsumm
      eval_inner := fun u x i => ?_ }
  have hcd_u : ∀ j : Fin 3, ContDiff ℝ 2 (fun y : Vec3 => ⟪u, v y j⟫_ℂ) := fun j => by
    have heq : (fun y : Vec3 => ⟪u, v y j⟫_ℂ) = fun y => ∑ q : ι, conj (u q) * v y j q :=
      funext fun y => by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun q _ => by simp [RCLike.inner_apply, mul_comm]
    rw [heq]
    exact ContDiff.sum fun q _ => contDiff_const.mul (hcd_q j q)
  have hinner_eq : ∀ (n : Fin 3 → ℤ) (j : Fin 3),
      ⟪u, c (n, j)⟫_ℂ = fourier3DCoeff (n_e + 2) (oneSubLapCutoff (n_e + 2) (fun y => ⟪u, v y j⟫_ℂ)) n := fun n j => by
    have hlap_u : ∀ y : Vec3,
        oneSubLapCutoff (n_e + 2) (fun z => ⟪u, v z j⟫_ℂ) y = ∑ q : ι, conj (u q) * lap y j q := fun y => by
      have heq : (fun z : Vec3 => ⟪u, v z j⟫_ℂ) = fun z => ∑ q : ι, conj (u q) * v z j q :=
        funext fun z => by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun q _ => by simp [RCLike.inner_apply, mul_comm]
      have hd1 : ∀ r : Fin 3, coordDeriv r (fun z => ⟪u, v z j⟫_ℂ) y =
          ∑ q : ι, conj (u q) * coordDeriv r (fun z => v z j q) y := fun r => by
        rw [coordDeriv_eq_fderiv ((hcd_u j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r y, heq]
        have hfd : HasFDerivAt (fun z : Vec3 => ∑ q : ι, conj (u q) * v z j q)
            (∑ q : ι, conj (u q) • fderiv ℝ (fun z => v z j q) y) y :=
          HasFDerivAt.fun_sum fun q _ =>
            hasFDerivAt_const_mul_complex ((hcd_q j q).differentiable (by norm_num) y).hasFDerivAt (conj (u q))
        rw [hfd.fderiv, clm_sum_apply]
        refine Finset.sum_congr rfl fun q _ => by
          change conj (u q) * (fderiv ℝ (fun z => v z j q) y) (stdBasis r) = _
          rw [coordDeriv_eq_fderiv ((hcd_q j q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r y]
      have hd2 : ∀ r : Fin 3, coordDeriv2 r (fun z => ⟪u, v z j⟫_ℂ) y =
          ∑ q : ι, conj (u q) * coordDeriv2 r (fun z => v z j q) y := fun r => by
        have hfn : coordDeriv r (fun z => ⟪u, v z j⟫_ℂ) =
            fun z => ∑ q : ι, conj (u q) * coordDeriv r (fun w => v w j q) z := funext fun z => by
          rw [coordDeriv_eq_fderiv ((hcd_u j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r z, heq]
          have hfd : HasFDerivAt (fun w : Vec3 => ∑ q : ι, conj (u q) * v w j q)
              (∑ q : ι, conj (u q) • fderiv ℝ (fun w => v w j q) z) z :=
            HasFDerivAt.fun_sum fun q _ =>
              hasFDerivAt_const_mul_complex ((hcd_q j q).differentiable (by norm_num) z).hasFDerivAt (conj (u q))
          rw [hfd.fderiv, clm_sum_apply]
          refine Finset.sum_congr rfl fun q _ => by
            change conj (u q) * (fderiv ℝ (fun w => v w j q) z) (stdBasis r) = _
            rw [coordDeriv_eq_fderiv ((hcd_q j q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) r z]
        change coordDeriv r (coordDeriv r (fun z => ⟪u, v z j⟫_ℂ)) y = _
        rw [coordDeriv_eq_fderiv (contDiff_coordDeriv (hcd_u j) r) r y, hfn]
        have hfd : HasFDerivAt (fun z : Vec3 => ∑ q : ι, conj (u q) * coordDeriv r (fun w => v w j q) z)
            (∑ q : ι, conj (u q) • fderiv ℝ (coordDeriv r (fun w => v w j q)) y) y :=
          HasFDerivAt.fun_sum fun q _ =>
            hasFDerivAt_const_mul_complex ((contDiff_coordDeriv (hcd_q j q) r).differentiable (by simp) y).hasFDerivAt (conj (u q))
        rw [hfd.fderiv, clm_sum_apply]
        refine Finset.sum_congr rfl fun q _ => by
          change conj (u q) * (fderiv ℝ (coordDeriv r (fun w => v w j q)) y) (stdBasis r) = _
          rw [show coordDeriv2 r (fun w => v w j q) y = coordDeriv r (coordDeriv r (fun w => v w j q)) y from rfl,
            coordDeriv_eq_fderiv (contDiff_coordDeriv (hcd_q j q) r) r y]
      rw [oneSubLapCutoff_eq_oneSubLapComb]
      simp_rw [hd1, hd2, ← hlap_q j _ y, oneSubLapCutoff_eq_oneSubLapComb]
      unfold oneSubLapComb
      rw [congrFun heq y]
      simp only [Finset.mul_sum, Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [PiLp.inner_apply]
    unfold fourier3DCoeff
    simp_rw [hlap_u, Finset.mul_sum]
    have hint_q : ∀ q : ι, IntegrableOn
        (fun x : Vec3 => fourier3DMode (n_e + 2) (-n) x * (conj (u q) * lap x j q))
        (closedCenteredCube (n_e + 2)) volume := fun q =>
      ((continuous_fourier3DMode (n_e + 2) (-n)).mul
        (continuous_const.mul (hcont_lap j q))).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube (n_e + 2))
    rw [integral_finsetSum Finset.univ fun q _ => hint_q q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [RCLike.inner_apply, mul_comm]
    change conj (u q) * ((((n_e + 2)⁻¹ ^ 3 : ℝ) : ℂ) *
      ∫ y in closedCenteredCube (n_e + 2), fourier3DMode (n_e + 2) (-n) y * lap y j q) =
      (((n_e + 2)⁻¹ ^ 3 : ℝ) : ℂ) *
        ∫ y in closedCenteredCube (n_e + 2), fourier3DMode (n_e + 2) (-n) y * (conj (u q) * lap y j q)
    have hmul : (fun y : Vec3 => fourier3DMode (n_e + 2) (-n) y * (conj (u q) * lap y j q)) =
        fun y => conj (u q) * (fourier3DMode (n_e + 2) (-n) y * lap y j q) := funext fun y => by ring
    rw [hmul, integral_const_mul]; ring
  have hrec := sobolevEmbed_apply_of_contDiff (n_e := n_e) hn
    (u := fun y => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => ⟪u, v y j⟫_ℂ)
    hcd_u ⟨fun p => ⟪u, c p⟫_ℂ, memℓp_inner_coeff hsumm u⟩ hinner_eq x
  exact congrArg (fun w : Vec3C => w i) hrec

/-- Exact weighted 3D Parseval identity for `mkTorusSmoothField` against any nonnegative weight `w : ι → ℝ`. -/
private lemma mkTorusSmoothField_weighted_parseval {ι : Type*} [Fintype ι]
    (J : Conjugation (EuclideanSpace ℂ ι)) (n_e : ℝ) (hn : 0 < n_e)
    (κ : ι → Vec3) (amp : Fin 3 → ι → ℂ)
    (hreal : ∀ (x : Vec3) (i : Fin 3),
      J.IsReal ((WithLp.equiv 2 (ι → ℂ)).symm fun q =>
        amp i q * Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ))))
    (w : ι → ℝ) (hw : ∀ q, 0 ≤ w q) :
    let F := mkTorusSmoothField J n_e hn κ amp hreal
    let g : (Fin 3 → ℕ) → Vec3 → Fin 3 → ι → ℂ := fun γ x i q =>
      amp i q * kPow γ (κ q) * Complex.exp (-Complex.I * (⟪κ q, x⟫_ℝ : ℂ))
    HasSum (fun p : SobolevIdx => ∑ q : ι, w q * ‖F.coeff p q‖ ^ 2)
      (((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2),
        ∑ i : Fin 3, ∑ q : ι, w q *
          ‖oneSubLapComb (n_e + 2) x (g 0 x i q)
            (fun r => g (Pi.single r 1) x i q) (fun r => g (Pi.single r 2) x i q)‖ ^ 2) := by
  intro F g
  have hW : 0 < n_e + 2 := by linarith
  let lap : Vec3 → Fin 3 → ι → ℂ := fun x i q =>
    oneSubLapComb (n_e + 2) x (g 0 x i q) (fun r => g (Pi.single r 1) x i q) (fun r => g (Pi.single r 2) x i q)
  have hcont_lap : ∀ (i : Fin 3) (q : ι), Continuous fun x : Vec3 => lap x i q := fun i q => by
    unfold lap oneSubLapComb
    have hc0 := Complex.continuous_ofReal.comp (continuous_cutoff3D (n_e + 2))
    have hg_cont : ∀ γ : Fin 3 → ℕ, Continuous fun x : Vec3 => g γ x i q := fun γ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
    refine (hc0.mul (hg_cont 0)).sub (continuous_finsetSum Finset.univ fun r _ => ?_)
    exact (((Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv2 (n_e + 2) r)).mul (hg_cont 0)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv (n_e + 2) r))).mul
        (hg_cont (Pi.single r 1)))).add (hc0.mul (hg_cont (Pi.single r 2)))
  have hslice : ∀ i : Fin 3,
      HasSum (fun n : Fin 3 → ℤ => ∑ q : ι, w q * ‖F.coeff (n, i) q‖ ^ 2)
        (((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2), ∑ q : ι, w q * ‖lap x i q‖ ^ 2) := fun i => by
    have hq : ∀ q : ι, HasSum (fun n : Fin 3 → ℤ => w q * ‖F.coeff (n, i) q‖ ^ 2)
        (w q * (((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2), ‖lap x i q‖ ^ 2)) := fun q => by
      have h1 := (hasSum_sq_fourier3DCoeff hW (hcont_lap i q)).mul_left (w q)
      exact h1
    have hsum := hasSum_sum fun q (_ : q ∈ Finset.univ) => hq q
    have hint_q : ∀ q : ι, IntegrableOn (fun x : Vec3 => w q * ‖lap x i q‖ ^ 2)
        (closedCenteredCube (n_e + 2)) volume := fun q =>
      (continuous_const.mul ((hcont_lap i q).norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube (n_e + 2))
    have hEq : (∑ q : ι, w q * (((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2), ‖lap x i q‖ ^ 2)) =
        ((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2), ∑ q : ι, w q * ‖lap x i q‖ ^ 2 := by
      rw [integral_finsetSum Finset.univ fun q _ => hint_q q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [integral_const_mul]; ring
    rwa [hEq] at hsum
  have hsumm_prod : Summable fun p : Fin 3 × (Fin 3 → ℤ) => ∑ q : ι, w q * ‖F.coeff (p.2, p.1) q‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ => Finset.sum_nonneg fun q _ => mul_nonneg (hw q) (sq_nonneg _)).2
      ⟨fun i => (hslice i).summable, (hasSum_fintype _).summable⟩
  have htsum_eq : ∑' p : Fin 3 × (Fin 3 → ℤ), ∑ q : ι, w q * ‖F.coeff (p.2, p.1) q‖ ^ 2 =
      ((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2), ∑ i : Fin 3, ∑ q : ι, w q * ‖lap x i q‖ ^ 2 := by
    rw [hsumm_prod.tsum_prod' (fun i => (hslice i).summable), tsum_fintype]
    simp_rw [(hslice _).tsum_eq]
    rw [← Finset.mul_sum, ← integral_finsetSum]
    intro i _
    exact (continuous_finsetSum Finset.univ fun q _ =>
      continuous_const.mul ((hcont_lap i q).norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedCenteredCube (n_e + 2))
  have hhas_prod : HasSum (fun p : Fin 3 × (Fin 3 → ℤ) => ∑ q : ι, w q * ‖F.coeff (p.2, p.1) q‖ ^ 2)
      (((n_e + 2)⁻¹ ^ 3) * ∫ x in closedCenteredCube (n_e + 2), ∑ i : Fin 3, ∑ q : ι, w q * ‖lap x i q‖ ^ 2) :=
    htsum_eq ▸ hsumm_prod.hasSum
  exact (Equiv.prodComm (Fin 3) (Fin 3 → ℤ)).hasSum_iff.1 hhas_prod

private def torusAmp (L : ℕ) (i : Fin 3) (p : TorusModeIdx L) : ℂ :=
  (((√((L : ℝ) ^ 3))⁻¹ * (√(2 * ‖torusWavevec L p.1.1‖))⁻¹ : ℝ) : ℂ) *
    (Pperp (torusWavevec L p.1.1) p.2 i : ℂ)

private lemma torusAmp_mul_exp (L : ℕ) (γ : Fin 3 → ℕ) (x : Vec3) (i : Fin 3) (p : TorusModeIdx L) :
    torusAmp L i p * kPow γ (torusWavevec L p.1.1) *
        Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)) =
      derivTorusCoeff L γ x p.1.1 i p.2 := by
  unfold torusAmp derivTorusCoeff; ring

/-- Full torus smooth field family `A^L(x)` on `TorusPhotonSpace L`. -/
def torusSmoothField (L : ℕ) (n_e : ℝ) (hn : 0 < n_e) :
    SmoothFieldFamily (TorusPhotonSpace L) (torusConj L) n_e hn :=
  mkTorusSmoothField (torusConj L) n_e hn (fun p => torusWavevec L p.1.1) (torusAmp L)
    (fun x i => by
      have hvec : ((WithLp.equiv 2 (TorusModeIdx L → ℂ)).symm fun p =>
          torusAmp L i p * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ))) =
          torusFieldVec L x i := by
        ext p
        change torusAmp L i p * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x⟫_ℝ : ℂ)) =
          derivTorusCoeff L 0 x p.1.1 i p.2
        have h := torusAmp_mul_exp L 0 x i p
        simpa only [kPow_zero, mul_one] using h
      rw [hvec]
      exact torusFieldVec_isReal L x i)

/-- Inner torus smooth field family `A^{L,ℳ}(x)` on `TorusInnerSpace L`. -/
def torusInnerSmoothField (L : ℕ) (hL : 1 ≤ L) (n_e : ℝ) (hn : 0 < n_e) :
    SmoothFieldFamily (TorusInnerSpace L) (torusInnerConj hL) n_e hn :=
  mkTorusSmoothField (torusInnerConj hL) n_e hn
    (fun p => torusWavevec L p.1.1.1) (fun i p => torusAmp L i p.1)
    (fun x i => by
      have hvec : ((WithLp.equiv 2 (InnerModeIdx L → ℂ)).symm fun p =>
          torusAmp L i p.1 * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1.1, x⟫_ℝ : ℂ))) =
          torusInnerFieldVec L x i := by
        ext p
        change torusAmp L i p.1 * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1.1, x⟫_ℝ : ℂ)) =
          derivTorusCoeff L 0 x p.1.1.1 i p.1.2
        have h := torusAmp_mul_exp L 0 x i p.1
        simpa only [kPow_zero, mul_one] using h
      rw [hvec]
      exact torusInnerFieldVec_isReal hL x i)

/-- Outer torus smooth field family `A^{L,𝒪}(x)` on `TorusOuterSpace L`. -/
def torusOuterSmoothField (L : ℕ) (hL : 1 ≤ L) (n_e : ℝ) (hn : 0 < n_e) :
    SmoothFieldFamily (TorusOuterSpace L) (torusOuterConj hL) n_e hn :=
  mkTorusSmoothField (torusOuterConj hL) n_e hn
    (fun p => torusWavevec L p.1.1.1) (fun i p => torusAmp L i p.1)
    (fun x i => by
      have hvec : ((WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm fun p =>
          torusAmp L i p.1 * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1.1, x⟫_ℝ : ℂ))) =
          torusOuterFieldVec L x i := by
        ext p
        change torusAmp L i p.1 * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1.1, x⟫_ℝ : ℂ)) =
          derivTorusCoeff L 0 x p.1.1.1 i p.1.2
        have h := torusAmp_mul_exp L 0 x i p.1
        simpa only [kPow_zero, mul_one] using h
      rw [hvec]
      exact torusOuterFieldVec_isReal hL x i)

lemma torusSplitEquiv_conj_left {L : ℕ} (hL : 1 ≤ L) (x : TorusInnerSpace L) :
    (torusConj L).toEquiv (torusSplitEquiv hL (WithLp.toLp 2 (x, 0))) =
      torusSplitEquiv hL (WithLp.toLp 2 ((torusInnerConj hL).toEquiv x, 0)) := by
  ext q
  change conj (torusSplitFun hL (WithLp.toLp 2 (x, 0)) (negTorusBallMode q.1, q.2)) =
    torusSplitFun hL (WithLp.toLp 2 ((torusInnerConj hL).toEquiv x, 0)) q
  rw [torusSplitFun_apply, torusSplitFun_apply]
  by_cases hq : q.1.1 ∈ innerModes L
  · have hqn : (negTorusBallMode q.1).1 ∈ innerModes L := by
      rw [negTorusBallMode_val]; exact neg_mem_innerModes hL hq
    simp only [hq, hqn, ↓reduceDIte]
    rfl
  · have hqn : (negTorusBallMode q.1).1 ∉ innerModes L := fun h => hq (by
      rw [negTorusBallMode_val] at h
      have := neg_mem_innerModes hL h; simpa using this)
    simp only [hq, hqn, ↓reduceDIte, PiLp.zero_apply, map_zero]

lemma torusSplitEquiv_conj_right {L : ℕ} (hL : 1 ≤ L) (x : TorusOuterSpace L) :
    (torusConj L).toEquiv (torusSplitEquiv hL (WithLp.toLp 2 (0, x))) =
      torusSplitEquiv hL (WithLp.toLp 2 (0, (torusOuterConj hL).toEquiv x)) := by
  ext q
  change conj (torusSplitFun hL (WithLp.toLp 2 (0, x)) (negTorusBallMode q.1, q.2)) =
    torusSplitFun hL (WithLp.toLp 2 (0, (torusOuterConj hL).toEquiv x)) q
  rw [torusSplitFun_apply, torusSplitFun_apply]
  by_cases hq : q.1.1 ∈ innerModes L
  · have hqn : (negTorusBallMode q.1).1 ∈ innerModes L := by
      rw [negTorusBallMode_val]; exact neg_mem_innerModes hL hq
    simp only [hq, hqn, ↓reduceDIte, PiLp.zero_apply, map_zero]
  · have hqn : (negTorusBallMode q.1).1 ∉ innerModes L := fun h => hq (by
      rw [negTorusBallMode_val] at h
      have := neg_mem_innerModes hL h; simpa using this)
    simp only [hq, hqn, ↓reduceDIte]
    rfl

lemma ballSplitEquiv_conj_left {L : ℕ} (hL : 1 ≤ L) (x : innerSubspace hL) :
    ballConj.toEquiv (ballSplitEquiv hL (WithLp.toLp 2 (x, 0))) =
      ballSplitEquiv hL (WithLp.toLp 2 ((innerBallConj hL).toEquiv x, 0)) := by
  change ballConj.toEquiv ((x : BallPhotonSpace) + 0) = (ballConj.toEquiv (x : BallPhotonSpace)) + 0
  rw [add_zero, add_zero]

lemma ballSplitEquiv_conj_right {L : ℕ} (hL : 1 ≤ L) (x : (innerSubspace hL)ᗮ) :
    ballConj.toEquiv (ballSplitEquiv hL (WithLp.toLp 2 (0, x))) =
      ballSplitEquiv hL (WithLp.toLp 2 (0, (perpBallConj hL).toEquiv x)) := by
  change ballConj.toEquiv (0 + (x : BallPhotonSpace)) = 0 + ballConj.toEquiv (x : BallPhotonSpace)
  rw [zero_add, zero_add]

/-- Exact torus splitting of Sobolev coefficients: `A^L = A^ℳ ⊕ A^𝒪`. -/
lemma torusSmoothField_coeff_eq_inner_add_outer {L : ℕ} (hL : 1 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    (p : SobolevIdx) :
    (torusSmoothField L n_e hn).coeff p =
      ((torusInnerSmoothField L hL n_e hn).mapBlockLeft (torusSplitEquiv hL) (torusSplitEquiv_conj_left hL)).coeff p +
      ((torusOuterSmoothField L hL n_e hn).mapBlockRight (torusSplitEquiv hL) (torusSplitEquiv_conj_right hL)).coeff p := by
  ext q
  rw [PiLp.add_apply]
  change (torusSmoothField L n_e hn).coeff p q =
    torusSplitFun hL (WithLp.toLp 2 ((torusInnerSmoothField L hL n_e hn).coeff p, 0)) q +
      torusSplitFun hL (WithLp.toLp 2 (0, (torusOuterSmoothField L hL n_e hn).coeff p)) q
  rw [torusSplitFun_apply, torusSplitFun_apply]
  by_cases hq : q.1.1 ∈ innerModes L
  · simp only [hq, ↓reduceDIte, PiLp.zero_apply, add_zero]; rfl
  · simp only [hq, ↓reduceDIte, PiLp.zero_apply, zero_add]; rfl

/-- Simultaneous a.e. torus decomposition `A^L(q) = A^ℳ(q ∘ inl) + A^𝒪(q ∘ inr)` in `C(𝒞_e, ℝ³)`. -/
theorem torusField_eq_inner_add_outer_ae {L : ℕ} (hL : 1 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ (TorusInnerSpace L))
    (b₂ : HilbertBasis ι₂ ℂ (TorusOuterSpace L))
    (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ (TorusPhotonSpace L))
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = torusSplitEquiv hL (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = torusSplitEquiv hL (WithLp.toLp 2 (0, b₂ j))) :
    ((torusSmoothField L n_e hn).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q =>
        ((torusInnerSmoothField L hL n_e hn).fieldLp b₁ : QSpace ι₁ → FieldContSpace n_e) (fun i => q (Sum.inl i)) +
        ((torusOuterSmoothField L hL n_e hn).fieldLp b₂ : QSpace ι₂ → FieldContSpace n_e) (fun j => q (Sum.inr j)) := by
  have hadd := SmoothFieldFamily.fieldLp_add_ae (torusSmoothField L n_e hn)
    ((torusInnerSmoothField L hL n_e hn).mapBlockLeft (torusSplitEquiv hL) (torusSplitEquiv_conj_left hL))
    ((torusOuterSmoothField L hL n_e hn).mapBlockRight (torusSplitEquiv hL) (torusSplitEquiv_conj_right hL))
    (torusSmoothField_coeff_eq_inner_add_outer hL hn) b
  have hl := SmoothFieldFamily.mapBlockLeft_fieldLp_ae (torusInnerSmoothField L hL n_e hn)
    (torusSplitEquiv hL) (torusSplitEquiv_conj_left hL) b₁ b₂ b hE_inl hE_inr
  have hr := SmoothFieldFamily.mapBlockRight_fieldLp_ae (torusOuterSmoothField L hL n_e hn)
    (torusSplitEquiv hL) (torusSplitEquiv_conj_right hL) b₁ b₂ b hE_inl hE_inr
  filter_upwards [hadd, hl, hr] with q h1 h2 h3
  rw [h1, h2, h3]

/-- Exact unitary identification of Sobolev coefficients: `Ã_L` on `BallPhotonSpace` equals
`innerUnitary hL` pushforward + left-block embedding of `A^{L,ℳ}` on `TorusInnerSpace L`. -/
lemma cellSmoothField_coeff_eq_mapUnitary_torusInner {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    (p : SobolevIdx) :
    (cellSmoothField L (by omega) n_e hn).coeff p =
      (((torusInnerSmoothField L (by omega) n_e hn).mapUnitary (innerUnitary hL) (innerUnitary_conj hL)).mapBlockLeft
        (ballSplitEquiv (by omega)) (ballSplitEquiv_conj_left (by omega))).coeff p := by
  have hW : 0 < n_e + 2 := by linarith
  have hL1 : 1 ≤ L := by omega
  have hpi := pi_pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  -- Expand the RHS as `∑ q : InnerModeIdx L, (torusInnerSmoothField.coeff p q) • innerCellVec hL1 q`.
  have hrhs_val : ((((torusInnerSmoothField L hL1 n_e hn).mapUnitary (innerUnitary hL)
      (innerUnitary_conj hL)).mapBlockLeft (ballSplitEquiv hL1) (ballSplitEquiv_conj_left hL1)).coeff p :
      BallPhotonSpace) =
      ∑ q : InnerModeIdx L, ((torusInnerSmoothField L hL1 n_e hn).coeff p q) • innerCellVec hL1 q := by
    change ((innerUnitary hL ((torusInnerSmoothField L hL1 n_e hn).coeff p) : BallPhotonSpace) + 0) = _
    rw [add_zero, innerUnitary_apply_val hL]
  rw [hrhs_val]
  have hsum_ae : ∀ S : Finset (InnerModeIdx L),
      ((∑ q ∈ S, ((torusInnerSmoothField L hL1 n_e hn).coeff p q) • innerCellVec hL1 q : BallPhotonSpace) :
        Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => ∑ q ∈ S, ((torusInnerSmoothField L hL1 n_e hn).coeff p q) •
        (if k ∈ freqCell L q.1.1.1 then
          ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) • EuclideanSpace.single q.1.2 (1 : ℂ)
        else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero Vec3C 2 ballMeasure).trans (ae_of_all _ fun _ => rfl)
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (((torusInnerSmoothField L hL1 n_e hn).coeff p a) • innerCellVec hL1 a)
          (∑ q ∈ S, ((torusInnerSmoothField L hL1 n_e hn).coeff p q) • innerCellVec hL1 q),
        Lp.coeFn_smul ((torusInnerSmoothField L hL1 n_e hn).coeff p a) (innerCellVec hL1 a),
        innerCellVec_coeFn hL1 a, ih] with k h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert ha]
  have hlhs_ae : ((cellSmoothField L hL1 n_e hn).coeff p : Vec3 → Vec3C) =ᵐ[ballMeasure]
      fun k => (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun j => kernelFourierCoeff (derivCellFactor L) (n_e + 2) p.1 p.2 j k :=
    (memLp_kernelFourierCoeff (derivCellFactor L) hW
      (integrable_const (Classical.choose (cellFactor_sq_bound L)))
      (fun γ _ i j => measurable_derivCellFactor_prod L γ i j)
      (fun γ _ k i j => continuous_derivCellFactor_x L γ k i j)
      (fun γ hγ x k i => (Classical.choose_spec (cellFactor_sq_bound L)).2 γ hγ x k i)
      p.1 p.2).coeFn_toLp
  apply Lp.ext
  filter_upwards [hlhs_ae, hsum_ae Finset.univ] with k hk_l hk_r
  rw [hk_l, hk_r]
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change kernelFourierCoeff (derivCellFactor L) (n_e + 2) p.1 p.2 j k = _
  -- Show that for every `x`, `derivCellFactor L γ x k p.2 j = ∑ q with q.1.2 = j, 1_{k ∈ freqCell} (2π/L)^{-3/2} derivTorusCoeff`.
  have hcell_pt : ∀ (γ : Fin 3 → ℕ) (x : Vec3),
      derivCellFactor L γ x k p.2 j =
        ∑ q : InnerModeIdx L,
          if k ∈ freqCell L q.1.1.1 then
            if j = q.1.2 then
              ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) * derivTorusCoeff L γ x q.1.1.1 p.2 q.1.2
            else 0
          else 0 := fun γ x => by
    unfold derivCellFactor
    have hbij : ∑ m ∈ innerModes L, (if k ∈ freqCell L m then derivFormFactor γ x (torusWavevec L m) p.2 j else 0) =
        ∑ q ∈ Finset.univ.filter (fun q : InnerModeIdx L => q.1.2 = j),
          (if k ∈ freqCell L q.1.1.1 then derivFormFactor γ x (torusWavevec L q.1.1.1) p.2 j else 0) := by
      refine Finset.sum_bij
        (fun m hm => ⟨⟨⟨m, by
          rw [torusBallModes_eq_ballLatticeAll_erase hL1]
          exact (Finset.mem_filter.1 hm).1⟩, j⟩, hm⟩)
        (fun m hm => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        (fun m₁ _ m₂ _ h => by
          have h1 := congrArg (fun q : InnerModeIdx L => q.1.1.1) h
          exact h1)
        (fun q hq => ⟨q.1.1.1, q.2, by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext; rfl
          · exact (Finset.mem_filter.1 hq).2.symm⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqj : q.1.2 = j
    · subst hqj
      simp only [↓reduceIte]
      by_cases hkm : k ∈ freqCell L q.1.1.1
      · simp only [hkm, ↓reduceIte]
        have hm := q.2
        have hne : torusWavevec L q.1.1.1 ≠ 0 := by
          have := (Finset.mem_filter.1 hm).2.1
          exact norm_pos_iff.1 (lt_of_lt_of_le (rL_pos hL1) this)
        have hlt : ‖torusWavevec L q.1.1.1‖ < π := by
          have := (Finset.mem_filter.1 hm).2.2; linarith [dL_pos hL1]
        have hnc : ¬ (torusWavevec L q.1.1.1 = 0 ∨ π ≤ ‖torusWavevec L q.1.1.1‖) := by
          push Not; exact ⟨hne, hlt⟩
        unfold derivFormFactor derivTorusCoeff
        simp only [hnc, ↓reduceIte]
        have hsq3 : √(2 * π) ^ 3 = √((2 * π) ^ 3) := by
          have h1 : (√(2 * π) ^ 3) ^ 2 = (√((2 * π) ^ 3)) ^ 2 := by
            rw [← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by rfl, pow_mul,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith [pow_nonneg (Real.sqrt_nonneg (2 * π)) 3, Real.sqrt_nonneg ((2 * π) ^ 3)]
        have hsqrt_eq : ((√(2 * π) ^ 3)⁻¹ : ℝ) = (√((2 * π / (L : ℝ)) ^ 3))⁻¹ * (√((L : ℝ) ^ 3))⁻¹ := by
          rw [hsq3, ← mul_inv, ← Real.sqrt_mul (by positivity), ← mul_pow, div_mul_cancel₀ _ hLpos.ne']
        have hcast : (((√(2 * π) ^ 3)⁻¹ : ℝ) : ℂ) =
            ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) * (((√((L : ℝ) ^ 3))⁻¹ : ℝ) : ℂ) := by
          exact_mod_cast hsqrt_eq
        push_cast at hcast ⊢
        rw [hcast]; ring
      · simp [hkm]
    · have hjq : j ≠ q.1.2 := fun h => hqj h.symm
      simp [hqj, hjq]
  -- Pull the finite sum over `q : InnerModeIdx L` out of `oneSubLapComb` and `fourier3DCoeff`.
  have hlap_eq : ∀ x : Vec3,
      kernelOneSubLap (derivCellFactor L) (n_e + 2) x k p.2 j =
        ∑ q : InnerModeIdx L,
          if k ∈ freqCell L q.1.1.1 then
            if j = q.1.2 then
              ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) *
                oneSubLapComb (n_e + 2) x
                  (derivTorusCoeff L 0 x q.1.1.1 p.2 q.1.2)
                  (fun r => derivTorusCoeff L (Pi.single r 1) x q.1.1.1 p.2 q.1.2)
                  (fun r => derivTorusCoeff L (Pi.single r 2) x q.1.1.1 p.2 q.1.2)
            else 0
          else 0 := fun x => by
    unfold kernelOneSubLap
    simp_rw [hcell_pt]
    unfold oneSubLapComb
    simp only [Finset.mul_sum, Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hkm : k ∈ freqCell L q.1.1.1
    · by_cases hjq : j = q.1.2
      · simp only [hkm, hjq, ↓reduceIte]; ring
      · simp [hkm, hjq]
    · simp [hkm]
  unfold kernelFourierCoeff fourier3DCoeff
  simp_rw [hlap_eq, Finset.mul_sum]
  have hint_q : ∀ q : InnerModeIdx L,
      IntegrableOn (fun x : Vec3 => fourier3DMode (n_e + 2) (-p.1) x *
        if k ∈ freqCell L q.1.1.1 then
          if j = q.1.2 then
            ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) *
              oneSubLapComb (n_e + 2) x
                (derivTorusCoeff L 0 x q.1.1.1 p.2 q.1.2)
                (fun r => derivTorusCoeff L (Pi.single r 1) x q.1.1.1 p.2 q.1.2)
                (fun r => derivTorusCoeff L (Pi.single r 2) x q.1.1.1 p.2 q.1.2)
          else 0
        else 0) (closedCenteredCube (n_e + 2)) volume := fun q => by
    by_cases hkm : k ∈ freqCell L q.1.1.1
    · by_cases hjq : j = q.1.2
      · simp only [hkm, hjq, ↓reduceIte]
        have hc : Continuous fun x : Vec3 => fourier3DMode (n_e + 2) (-p.1) x *
            (((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) *
              oneSubLapComb (n_e + 2) x
                (derivTorusCoeff L 0 x q.1.1.1 p.2 q.1.2)
                (fun r => derivTorusCoeff L (Pi.single r 1) x q.1.1.1 p.2 q.1.2)
                (fun r => derivTorusCoeff L (Pi.single r 2) x q.1.1.1 p.2 q.1.2)) := by
          refine (continuous_fourier3DMode (n_e + 2) (-p.1)).mul
            (continuous_const.mul ?_)
          have hg : ∀ γ : Fin 3 → ℕ, Continuous fun x : Vec3 => derivTorusCoeff L γ x q.1.1.1 p.2 q.1.2 := fun γ => by
            unfold derivTorusCoeff
            exact (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).mul
              continuous_const
          unfold oneSubLapComb
          have hc0 := Complex.continuous_ofReal.comp (continuous_cutoff3D (n_e + 2))
          refine (hc0.mul (hg 0)).sub (continuous_finsetSum Finset.univ fun r _ => ?_)
          exact (((Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv2 (n_e + 2) r)).mul (hg 0)).add
            ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv (n_e + 2) r))).mul
              (hg (Pi.single r 1)))).add (hc0.mul (hg (Pi.single r 2)))
        exact hc.continuousOn.integrableOn_compact (isCompact_closedCenteredCube (n_e + 2))
      · simp [hkm, hjq]
    · simp [hkm]
  rw [integral_finsetSum _ fun q _ => hint_q q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hkm : k ∈ freqCell L q.1.1.1
  · by_cases hjq : j = q.1.2
    · simp only [hkm, hjq, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_one]
      have hpull : (fun x : Vec3 => fourier3DMode (n_e + 2) (-p.1) x *
          (((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) *
            oneSubLapComb (n_e + 2) x
              (derivTorusCoeff L 0 x q.1.1.1 p.2 q.1.2)
              (fun r => derivTorusCoeff L (Pi.single r 1) x q.1.1.1 p.2 q.1.2)
              (fun r => derivTorusCoeff L (Pi.single r 2) x q.1.1.1 p.2 q.1.2))) =
          fun x => ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) *
            (fourier3DMode (n_e + 2) (-p.1) x *
              oneSubLapComb (n_e + 2) x
                (torusAmp L p.2 q.1 * kPow 0 (torusWavevec L q.1.1.1) *
                  Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))
                (fun r => torusAmp L p.2 q.1 * kPow (Pi.single r 1) (torusWavevec L q.1.1.1) *
                  Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))
                (fun r => torusAmp L p.2 q.1 * kPow (Pi.single r 2) (torusWavevec L q.1.1.1) *
                  Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))) := by
        funext x
        simp_rw [torusAmp_mul_exp]; ring
      rw [hpull, integral_const_mul]
      change (((n_e + 2)⁻¹ ^ 3 : ℝ) : ℂ) * (((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ) * _) =
        ((((n_e + 2)⁻¹ ^ 3 : ℝ) : ℂ) * _) * ((√((2 * π / (L : ℝ)) ^ 3))⁻¹ : ℂ)
      ring
    · simp [hkm, hjq]
  · simp [hkm]

/-- Simultaneous a.e. identification of `cellSmoothField` in an adapted split basis of `BallPhotonSpace`
with the Q-space pullback of `torusInnerSmoothField` on `TorusInnerSpace L`. -/
theorem cellField_eq_torusInner_ae {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ (TorusInnerSpace L))
    (b₁' : HilbertBasis ι₁ ℂ (innerSubspace (by omega : 1 ≤ L)))
    (hb₁' : ∀ i : ι₁, b₁' i = innerUnitary hL (b₁ i))
    (b₂ : HilbertBasis ι₂ ℂ (innerSubspace (by omega : 1 ≤ L))ᗮ)
    (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ BallPhotonSpace)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (b₁' i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = ballSplitEquiv (by omega : 1 ≤ L) (WithLp.toLp 2 (0, b₂ j))) :
    ((cellSmoothField L (by omega) n_e hn).fieldLp b : QSpace (ι₁ ⊕ ι₂) → FieldContSpace n_e) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => ((torusInnerSmoothField L (by omega) n_e hn).fieldLp b₁ : QSpace ι₁ → FieldContSpace n_e)
        (fun i => q (Sum.inl i)) := by
  let F_in := (torusInnerSmoothField L (by omega) n_e hn).mapUnitary (innerUnitary hL) (innerUnitary_conj hL)
  let F_left := F_in.mapBlockLeft (ballSplitEquiv (by omega : 1 ≤ L)) (ballSplitEquiv_conj_left (by omega : 1 ≤ L))
  have hcoeff : ∀ p, (cellSmoothField L (by omega) n_e hn).coeff p = F_left.coeff p :=
    cellSmoothField_coeff_eq_mapUnitary_torusInner hL hn
  have hflp_eq : (cellSmoothField L (by omega) n_e hn).fieldLp b = F_left.fieldLp b := by
    have hmc : (cellSmoothField L (by omega) n_e hn).modeCoeff b = F_left.modeCoeff b := by
      funext a; ext p
      change ⟪b a, (cellSmoothField L (by omega) n_e hn).coeff p⟫_ℂ = ⟪b a, F_left.coeff p⟫_ℂ
      rw [hcoeff p]
    unfold SmoothFieldFamily.fieldLp SmoothFieldFamily.sobolevSeries hilbertGaussianSeries
    simp_rw [hmc]
  have hunit : F_in.fieldLp b₁' = (torusInnerSmoothField L (by omega) n_e hn).fieldLp b₁ :=
    SmoothFieldFamily.mapUnitary_fieldLp _ (innerUnitary hL) (innerUnitary_conj hL) b₁ b₁' hb₁'
  have hblk := SmoothFieldFamily.mapBlockLeft_fieldLp_ae F_in
    (ballSplitEquiv (by omega : 1 ≤ L)) (ballSplitEquiv_conj_left (by omega : 1 ≤ L)) b₁' b₂ b hE_inl hE_inr
  rw [hflp_eq]
  rw [hunit] at hblk
  exact hblk

/-- Exact identification of `(torusSmoothField L n_e hn).fieldLp b` with `torusClassicalFieldVec L b`
on `closedCenteredCube n_e` for any finite Hilbert basis `b` of `TorusPhotonSpace L`. -/
theorem torusSmoothField_fieldLp_eq_torusClassicalFieldVec (L : ℕ) {n_e : ℝ} (hn : 0 < n_e)
    {ι : Type*} [Fintype ι] (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) :
    ∀ᵐ q ∂qMeasure ι, ∀ x : closedCenteredCube n_e,
      ((torusSmoothField L n_e hn).fieldLp b : QSpace ι → FieldContSpace n_e) q x =
        torusClassicalFieldVec L b q x.1 := by
  filter_upwards [(torusSmoothField L n_e hn).fieldLp_finite_ae b] with q hq x
  ext i
  rw [hq x i]
  change ∑ a : ι, q a * (⟪b a, (torusSmoothField L n_e hn).vec x.1 i⟫_ℂ).re =
    ∑ a : ι, q a * (⟪b a, torusFieldVec L x.1 i⟫_ℂ).re
  refine Finset.sum_congr rfl fun a _ => ?_
  have hvec : (torusSmoothField L n_e hn).vec x.1 i = torusFieldVec L x.1 i := by
    ext p
    change torusAmp L i p * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1, x.1⟫_ℝ : ℂ)) =
      derivTorusCoeff L 0 x.1 p.1.1 i p.2
    have h := torusAmp_mul_exp L 0 x.1 i p
    simpa only [kPow_zero, mul_one] using h
  rw [hvec]

/-- Weighted outer-mode Sobolev coefficient bound (`Lemma 5.2(b)` + 3D Parseval):
`∑' p, ∑ q : OuterModeIdx L, ‖coeff p q‖² / ‖κ(q)‖ ≤ 7 sobCutConst C_E (r_L + d_L)`. -/
lemma torusOuterSmoothField_weighted_tsum_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e) :
    HasSum (fun p : SobolevIdx =>
        ∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L (by omega) n_e hn).coeff p q‖ ^ 2 /
          ‖torusWavevec L q.1.1.1‖)
      (∑' p : SobolevIdx,
        ∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L (by omega) n_e hn).coeff p q‖ ^ 2 /
          ‖torusWavevec L q.1.1.1‖) ∧
    (∑' p : SobolevIdx,
        ∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L (by omega) n_e hn).coeff p q‖ ^ 2 /
          ‖torusWavevec L q.1.1.1‖) ≤
      7 * sobCutConst * C_E * (rL L + dL L) := by
  have hW : 0 < n_e + 2 := by linarith
  have hL1 : 1 ≤ L := by omega
  have hP := mkTorusSmoothField_weighted_parseval (torusOuterConj hL1) n_e hn
    (fun q : OuterModeIdx L => torusWavevec L q.1.1.1) (fun i q => torusAmp L i q.1)
    (fun x i => by
      have hvec : ((WithLp.equiv 2 (OuterModeIdx L → ℂ)).symm fun p =>
          torusAmp L i p.1 * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1.1, x⟫_ℝ : ℂ))) =
          torusOuterFieldVec L x i := by
        ext p
        change torusAmp L i p.1 * Complex.exp (-Complex.I * (⟪torusWavevec L p.1.1.1, x⟫_ℝ : ℂ)) =
          derivTorusCoeff L 0 x p.1.1.1 i p.1.2
        have h := torusAmp_mul_exp L 0 x i p.1
        simpa only [kPow_zero, mul_one] using h
      rw [hvec]; exact torusOuterFieldVec_isReal hL1 x i)
    (fun q : OuterModeIdx L => (‖torusWavevec L q.1.1.1‖)⁻¹)
    (fun q => inv_nonneg.2 (norm_nonneg _))
  dsimp only at hP
  have hP' := hP.congr_fun
    (g := fun p : SobolevIdx =>
      ∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖)
    fun p => Finset.sum_congr rfl fun q _ => by
      change ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖ =
        (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2
      rw [div_eq_mul_inv, mul_comm]
  refine ⟨hP'.summable.hasSum, ?_⟩
  rw [hP'.tsum_eq]
  -- Pointwise bound on the integrand over `x ∈ closedCenteredCube (n_e + 2)` via `lem_errorkernel_b`.
  have hbij_γ : ∀ (γ : Fin 3 → ℕ) (x : Vec3),
      ∑ i : Fin 3, ∑ q : OuterModeIdx L,
          (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L γ x q.1.1.1 i q.1.2‖ ^ 2 =
        ∑ m ∈ outerModes L, ∑ i : Fin 3, ∑ j : Fin 3,
          ‖derivTorusCoeff L γ x m i j‖ ^ 2 / ‖torusWavevec L m‖ := fun γ x => by
    rw [Finset.sum_comm]
    have hsum_q : ∑ q : OuterModeIdx L, ∑ i : Fin 3,
          (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L γ x q.1.1.1 i q.1.2‖ ^ 2 =
        ∑ m ∈ outerModes L, ∑ j : Fin 3, ∑ i : Fin 3,
          (‖torusWavevec L m‖)⁻¹ * ‖derivTorusCoeff L γ x m i j‖ ^ 2 := by
      conv_rhs => rw [← Finset.sum_product']
      refine Finset.sum_bij (fun q _ => (q.1.1.1, q.1.2))
        (fun q _ => Finset.mem_product.2 ⟨q.2, Finset.mem_univ _⟩)
        (fun q₁ _ q₂ _ h => by
          have h1 := (Prod.mk.inj h).1
          have h2 := (Prod.mk.inj h).2
          exact Subtype.ext (Prod.ext (Subtype.ext h1) h2))
        (fun p hp => by
          have hm : p.1 ∈ outerModes L := (Finset.mem_product.1 hp).1
          have hm_ball : p.1 ∈ torusBallModes L := by
            rw [torusBallModes_eq_ballLatticeAll_erase hL1]
            exact (Finset.mem_filter.1 hm).1
          exact ⟨⟨⟨⟨p.1, hm_ball⟩, p.2⟩, hm⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_q]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [div_eq_mul_inv, mul_comm]
  have hpt_x : ∀ x : Vec3,
      ∑ i : Fin 3, ∑ q : OuterModeIdx L, (‖torusWavevec L q.1.1.1‖)⁻¹ *
          ‖oneSubLapComb (n_e + 2) x
            (torusAmp L i q.1 * kPow 0 (torusWavevec L q.1.1.1) *
              Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))
            (fun r => torusAmp L i q.1 * kPow (Pi.single r 1) (torusWavevec L q.1.1.1) *
              Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))
            (fun r => torusAmp L i q.1 * kPow (Pi.single r 2) (torusWavevec L q.1.1.1) *
              Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))‖ ^ 2 ≤
        7 * sobCutConst * C_E * (rL L + dL L) := fun x => by
    simp_rw [torusAmp_mul_exp]
    have h1 : ∀ (i : Fin 3) (q : OuterModeIdx L),
        (‖torusWavevec L q.1.1.1‖)⁻¹ *
          ‖oneSubLapComb (n_e + 2) x (derivTorusCoeff L 0 x q.1.1.1 i q.1.2)
            (fun r => derivTorusCoeff L (Pi.single r 1) x q.1.1.1 i q.1.2)
            (fun r => derivTorusCoeff L (Pi.single r 2) x q.1.1.1 i q.1.2)‖ ^ 2 ≤
        sobCutConst * ((‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L 0 x q.1.1.1 i q.1.2‖ ^ 2 +
          (∑ r : Fin 3, (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L (Pi.single r 1) x q.1.1.1 i q.1.2‖ ^ 2) +
          (∑ r : Fin 3, (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L (Pi.single r 2) x q.1.1.1 i q.1.2‖ ^ 2)) := fun i q => by
      have hm := mul_le_mul_of_nonneg_left (norm_sq_oneSubLapComb_le (n_e + 2) x
        (derivTorusCoeff L 0 x q.1.1.1 i q.1.2)
        (fun r => derivTorusCoeff L (Pi.single r 1) x q.1.1.1 i q.1.2)
        (fun r => derivTorusCoeff L (Pi.single r 2) x q.1.1.1 i q.1.2))
        (inv_nonneg.2 (norm_nonneg (torusWavevec L q.1.1.1)))
      refine hm.trans_eq ?_
      simp only [← Finset.mul_sum]; ring
    calc ∑ i : Fin 3, ∑ q : OuterModeIdx L, _
        ≤ ∑ i : Fin 3, ∑ q : OuterModeIdx L,
            sobCutConst * ((‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L 0 x q.1.1.1 i q.1.2‖ ^ 2 +
              (∑ r : Fin 3, (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L (Pi.single r 1) x q.1.1.1 i q.1.2‖ ^ 2) +
              (∑ r : Fin 3, (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L (Pi.single r 2) x q.1.1.1 i q.1.2‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => h1 i q
      _ = sobCutConst *
            ((∑ i : Fin 3, ∑ q : OuterModeIdx L, (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L 0 x q.1.1.1 i q.1.2‖ ^ 2) +
             (∑ r : Fin 3, ∑ i : Fin 3, ∑ q : OuterModeIdx L,
                (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L (Pi.single r 1) x q.1.1.1 i q.1.2‖ ^ 2) +
             (∑ r : Fin 3, ∑ i : Fin 3, ∑ q : OuterModeIdx L,
                (‖torusWavevec L q.1.1.1‖)⁻¹ * ‖derivTorusCoeff L (Pi.single r 2) x q.1.1.1 i q.1.2‖ ^ 2)) := by
          simp only [Fin.sum_univ_three]
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          ring
      _ ≤ sobCutConst * (C_E * (rL L + dL L) + (∑ _r : Fin 3, C_E * (rL L + dL L)) +
            (∑ _r : Fin 3, C_E * (rL L + dL L))) := by
          refine mul_le_mul_of_nonneg_left ?_ sobCutConst_pos.le
          simp_rw [hbij_γ]
          exact add_le_add (add_le_add (lem_errorkernel_b hL (by simp [multiDeg]) x)
            (Finset.sum_le_sum fun r _ => lem_errorkernel_b hL (multiDeg_single_one r) x))
            (Finset.sum_le_sum fun r _ => lem_errorkernel_b hL (multiDeg_single_two r) x)
      _ = 7 * sobCutConst * C_E * (rL L + dL L) := by simp; ring
  have hcont_int : Continuous fun x : Vec3 =>
      ∑ i : Fin 3, ∑ q : OuterModeIdx L, (‖torusWavevec L q.1.1.1‖)⁻¹ *
        ‖oneSubLapComb (n_e + 2) x
          (torusAmp L i q.1 * kPow 0 (torusWavevec L q.1.1.1) *
            Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))
          (fun r => torusAmp L i q.1 * kPow (Pi.single r 1) (torusWavevec L q.1.1.1) *
            Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))
          (fun r => torusAmp L i q.1 * kPow (Pi.single r 2) (torusWavevec L q.1.1.1) *
            Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)))‖ ^ 2 := by
    refine continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun q _ =>
      continuous_const.mul ((?_: Continuous _).norm.pow 2)
    have hg : ∀ γ : Fin 3 → ℕ, Continuous fun x : Vec3 =>
        torusAmp L i q.1 * kPow γ (torusWavevec L q.1.1.1) *
          Complex.exp (-Complex.I * (⟪torusWavevec L q.1.1.1, x⟫_ℝ : ℂ)) := fun γ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
    unfold oneSubLapComb
    have hc0 := Complex.continuous_ofReal.comp (continuous_cutoff3D (n_e + 2))
    refine (hc0.mul (hg 0)).sub (continuous_finsetSum Finset.univ fun r _ => ?_)
    exact (((Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv2 (n_e + 2) r)).mul (hg 0)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cutoff3DDeriv (n_e + 2) r))).mul
        (hg (Pi.single r 1)))).add (hc0.mul (hg (Pi.single r 2)))
  have hint_le := setIntegral_mono_on (μ := volume)
    (hcont_int.continuousOn.integrableOn_compact (isCompact_closedCenteredCube (n_e + 2)))
    (continuousOn_const.integrableOn_compact (isCompact_closedCenteredCube (n_e + 2)))
    (measurableSet_closedCenteredCube (n_e + 2))
    fun x _ => hpt_x x
  rw [setIntegral_const, smul_eq_mul,
    show volume.real (closedCenteredCube (n_e + 2)) = (n_e + 2) ^ 3 from by
      unfold Measure.real; rw [volume_closedCenteredCube hW.le, ENNReal.toReal_ofReal (by positivity)]] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (n_e + 2)⁻¹ ^ 3)
  refine hmul.trans_eq ?_
  field_simp [hW.ne']

/-- Unweighted outer-mode Sobolev coefficient bound (`≤ 7 π sobCutConst C_E (r_L + d_L)`). -/
lemma torusOuterSmoothField_tsum_norm_sq_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e) :
    ∑' p : SobolevIdx, ‖(torusOuterSmoothField L (by omega) n_e hn).coeff p‖ ^ 2 ≤
      7 * sobCutConst * π * C_E * (rL L + dL L) := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hhas, hbd⟩ := torusOuterSmoothField_weighted_tsum_le hL hn
  have hpt : ∀ p : SobolevIdx,
      ‖(torusOuterSmoothField L hL1 n_e hn).coeff p‖ ^ 2 ≤
        π * ∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 /
          ‖torusWavevec L q.1.1.1‖ := fun p => by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hlt : ‖torusWavevec L q.1.1.1‖ < π := by
      rw [torusWavevec_eq_torusLatticeWaveVec]; exact norm_torusLatticeWaveVec_lt_pi_of_ball hL1 q.1.1.2
    have hpos : 0 < ‖torusWavevec L q.1.1.1‖ := by
      have hne : q.1.1.1 ≠ 0 := (Finset.mem_erase.1 q.1.1.2).1
      rw [norm_torusWavevec hL1]
      exact mul_pos (by have := pi_pos; positivity) (Real.sqrt_pos.2 (intSqNorm3_pos hne))
    have h1 : (1 : ℝ) ≤ π / ‖torusWavevec L q.1.1.1‖ := (one_le_div hpos).2 hlt.le
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖)
    linarith [show π / ‖torusWavevec L q.1.1.1‖ * ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 =
      π * (‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖) by ring]
  have htsum : ∑' p : SobolevIdx, ‖(torusOuterSmoothField L hL1 n_e hn).coeff p‖ ^ 2 ≤
      π * ∑' p : SobolevIdx, ∑ q : OuterModeIdx L,
        ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖ := by
    rw [← tsum_mul_left]
    exact (torusOuterSmoothField L hL1 n_e hn).summable_norm_sq.tsum_le_tsum hpt (hhas.summable.mul_left π)
  have hmul := mul_le_mul_of_nonneg_left hbd pi_pos.le
  linarith

/-- Vacuum `L²` supremum-norm bound for `torusOuterSmoothField` (Section 5.4 Step 4):
`∫⁻ ‖A^{L,𝒪}(q)‖²_∞ dq ≤ 7 C_S C_cut π C_E (r_L + d_L)`. -/
theorem torusOuterSmoothField_lintegral_norm_sq_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι : Type*} (b : HilbertBasis ι ℂ (TorusOuterSpace L)) :
    ∫⁻ q, ENNReal.ofReal (‖((torusOuterSmoothField L (by omega) n_e hn).fieldLp b :
        QSpace ι → FieldContSpace n_e) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (7 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L)) := by
  have hCS : 0 ≤ sobolevWeightSum (n_e + 2) := (sobolevWeightSum_pos (by linarith)).le
  refine ((torusOuterSmoothField L (by omega) n_e hn).lintegral_fieldLp_norm_sq_le b).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left (torusOuterSmoothField_tsum_norm_sq_le hL hn) hCS
  linarith

private lemma torusFreqCLM_inner_re (L : ℕ) (v : TorusPhotonSpace L) :
    (⟪v, torusFreqCLM L v⟫_ℂ).re = ∑ p : TorusModeIdx L, ‖torusWavevec L p.1.1‖ * ‖v p‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (⟪v p, (‖torusWavevec L p.1.1‖ : ℂ) * v p⟫_ℂ).re = _
  simp only [RCLike.inner_apply]
  have hmul : (‖torusWavevec L p.1.1‖ : ℂ) * v p * starRingEnd ℂ (v p) =
      ((‖torusWavevec L p.1.1‖ * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]

/-- **Outer-mode supremum-norm `dΓ(ω_L)` relative bound on `TorusPhotonSpace L`** (for Theorem 5.1(b)):
`∫⁻ ‖A^{L,𝒪}(q)‖²_∞ ‖Ψ(q)‖² dq ≤ 56 C_S C_cut C_E (r_L + d_L) dΓ(ω_L)[Ψ] + 28 C_S C_cut π C_E (r_L + d_L) ‖Ψ‖²`. -/
theorem torusOuterBlockRight_lintegral_sup_sq_le {L : ℕ} (hL : 119 ≤ L) {n_e : ℝ} (hn : 0 < n_e)
    {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ (TorusPhotonSpace L)) (hb : ∀ a, (torusConj L).toEquiv (b a) = b a)
    (Ψ : Lp K 2 (qMeasure ι)) :
    let F_O := (torusOuterSmoothField L (by omega) n_e hn).mapBlockRight
      (torusSplitEquiv (by omega)) (torusSplitEquiv_conj_right (by omega))
    ∫⁻ q, ENNReal.ofReal (‖(F_O.fieldLp b : QSpace ι → FieldContSpace n_e) q‖ ^ 2 *
        ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (56 * sobolevWeightSum (n_e + 2) * sobCutConst * C_E * (rL L + dL L)) *
        dGammaTensorForm (torusConj L) b hb (torusFreqOp L) (torusFreqOp_isSemiboundedBelow_zero L) Ψ +
      ENNReal.ofReal (28 * sobolevWeightSum (n_e + 2) * sobCutConst * π * C_E * (rL L + dL L) * ‖Ψ‖ ^ 2) := by
  intro F_O
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hhas, hbd⟩ := torusOuterSmoothField_weighted_tsum_le hL hn
  let C : SobolevIdx → ℝ := fun p =>
    √(∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 /
      ‖torusWavevec L q.1.1.1‖)
  have hC_sq : ∀ p : SobolevIdx, C p ^ 2 =
      ∑ q : OuterModeIdx L, ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 /
        ‖torusWavevec L q.1.1.1‖ := fun p =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
  have hC_summ : Summable fun p : SobolevIdx => C p ^ 2 :=
    hhas.summable.congr fun p => (hC_sq p).symm
  have hC_tsum_le : ∑' p : SobolevIdx, C p ^ 2 ≤ 7 * sobCutConst * C_E * (rL L + dL L) := by
    simpa only [hC_sq] using hbd
  have hcs_outer : ∀ (v : TorusOuterSpace L) (x : TorusPhotonSpace L),
      ‖⟪torusSplitEquiv hL1 (WithLp.toLp 2 (0, v)), x⟫_ℂ‖ ^ 2 ≤
        (∑ q : OuterModeIdx L, ‖v q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖) *
          (⟪x, torusFreqCLM L x⟫_ℂ).re := fun v x => by
    have hinner : ⟪torusSplitEquiv hL1 (WithLp.toLp 2 (0, v)), x⟫_ℂ =
        ∑ q : OuterModeIdx L, conj (v q) * x q.1 := by
      rw [PiLp.inner_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : TorusModeIdx L => r.1.1 ∈ innerModes L)]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : TorusModeIdx L => r.1.1 ∈ innerModes L),
          ⟪(torusSplitEquiv hL1 (WithLp.toLp 2 (0, v))) r, x r⟫_ℂ = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        change ⟪torusSplitFun hL1 (WithLp.toLp 2 (0, v)) r, x r⟫_ℂ = 0
        rw [torusSplitFun_apply, dite_eq_left (Finset.mem_filter.1 hr).2]
        simp
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun r hr => (⟨r, mem_outerModes_of_not_inner hL1 (Finset.mem_filter.1 hr).2⟩ : OuterModeIdx L))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q _ => ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hi => (torusModeIdx_mem_inner_or_outer hL1 q.1).1 hi q.2⟩, rfl⟩) ?_
      intro r hr
      have hrni : r.1.1 ∉ innerModes L := (Finset.mem_filter.1 hr).2
      change ⟪torusSplitFun hL1 (WithLp.toLp 2 (0, v)) r, x r⟫_ℂ = _
      rw [torusSplitFun_apply, dite_eq_right hrni]
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner, torusFreqCLM_inner_re]
    have htr : ‖∑ q : OuterModeIdx L, conj (v q) * x q.1‖ ≤
        ∑ q : OuterModeIdx L, (‖v q‖ / √‖torusWavevec L q.1.1.1‖) *
          (√‖torusWavevec L q.1.1.1‖ * ‖x q.1‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul, Complex.norm_conj]
      have hpos : 0 < ‖torusWavevec L q.1.1.1‖ := by
        have hne : q.1.1.1 ≠ 0 := (Finset.mem_erase.1 q.1.1.2).1
        rw [norm_torusWavevec hL1]
        exact mul_pos (by have := pi_pos; positivity) (Real.sqrt_pos.2 (intSqNorm3_pos hne))
      have hrt : √‖torusWavevec L q.1.1.1‖ ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      exact le_of_eq (by field_simp [hrt])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : OuterModeIdx L => ‖v q‖ / √‖torusWavevec L q.1.1.1‖)
      (fun q : OuterModeIdx L => √‖torusWavevec L q.1.1.1‖ * ‖x q.1‖)
    have hsq1 : ∑ q : OuterModeIdx L, (‖v q‖ / √‖torusWavevec L q.1.1.1‖) ^ 2 =
        ∑ q : OuterModeIdx L, ‖v q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖ :=
      Finset.sum_congr rfl fun q _ => by rw [div_pow, Real.sq_sqrt (norm_nonneg _)]
    have hsq2 : ∑ q : OuterModeIdx L, (√‖torusWavevec L q.1.1.1‖ * ‖x q.1‖) ^ 2 ≤
        ∑ r : TorusModeIdx L, ‖torusWavevec L r.1.1‖ * ‖x r‖ ^ 2 := by
      have heq : ∑ q : OuterModeIdx L, (√‖torusWavevec L q.1.1.1‖ * ‖x q.1‖) ^ 2 =
          ∑ r ∈ Finset.univ.filter (fun r : TorusModeIdx L => r.1.1 ∉ innerModes L),
            ‖torusWavevec L r.1.1‖ * ‖x r‖ ^ 2 := by
        refine Finset.sum_bij (fun q _ => q.1)
          (fun q _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hi => (torusModeIdx_mem_inner_or_outer hL1 q.1).1 hi q.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun r hr => ⟨⟨r, mem_outerModes_of_not_inner hL1 (Finset.mem_filter.1 hr).2⟩, Finset.mem_univ _, rfl⟩) ?_
        intro q _; rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    calc ‖∑ q : OuterModeIdx L, conj (v q) * x q.1‖ ^ 2
        ≤ (∑ q : OuterModeIdx L, (‖v q‖ / √‖torusWavevec L q.1.1.1‖) * (√‖torusWavevec L q.1.1.1‖ * ‖x q.1‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htr 2
      _ ≤ (∑ q : OuterModeIdx L, (‖v q‖ / √‖torusWavevec L q.1.1.1‖) ^ 2) *
            (∑ q : OuterModeIdx L, (√‖torusWavevec L q.1.1.1‖ * ‖x q.1‖) ^ 2) := hcs
      _ ≤ (∑ q : OuterModeIdx L, ‖v q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖) *
            (∑ r : TorusModeIdx L, ‖torusWavevec L r.1.1‖ * ‖x r‖ ^ 2) := by
          rw [hsq1]
          exact mul_le_mul_of_nonneg_left hsq2
            (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
  have hC1 : ∀ p (x : (torusFreqOp L).toPMap.domain),
      ‖⟪F_O.coeff p, (x : TorusPhotonSpace L)⟫_ℂ‖ ^ 2 ≤
        C p ^ 2 * (⟪(x : TorusPhotonSpace L), (torusFreqOp L).toPMap x⟫_ℂ).re := fun p x => by
    rw [hC_sq p]
    exact hcs_outer ((torusOuterSmoothField L hL1 n_e hn).coeff p) x.1
  have hC2 : ∀ p (x : (torusFreqOp L).toPMap.domain),
      ‖⟪(torusConj L).toEquiv (F_O.coeff p), (x : TorusPhotonSpace L)⟫_ℂ‖ ^ 2 ≤
        C p ^ 2 * (⟪(x : TorusPhotonSpace L), (torusFreqOp L).toPMap x⟫_ℂ).re := fun p x => by
    have hconj_eq : (torusConj L).toEquiv (F_O.coeff p) =
        torusSplitEquiv hL1 (WithLp.toLp 2 (0, (torusOuterConj hL1).toEquiv ((torusOuterSmoothField L hL1 n_e hn).coeff p))) :=
      torusSplitEquiv_conj_right hL1 _
    rw [hconj_eq, hC_sq p]
    have hsum_eq : ∑ q : OuterModeIdx L,
          ‖(torusOuterConj hL1).toEquiv ((torusOuterSmoothField L hL1 n_e hn).coeff p) q‖ ^ 2 /
            ‖torusWavevec L q.1.1.1‖ =
        ∑ q : OuterModeIdx L,
          ‖(torusOuterSmoothField L hL1 n_e hn).coeff p q‖ ^ 2 / ‖torusWavevec L q.1.1.1‖ := by
      refine Finset.sum_bij (fun q _ => negOuterModeIdx hL1 q) (fun _ _ => Finset.mem_univ _)
        (fun q₁ _ q₂ _ h => by
          have h' := congrArg (negOuterModeIdx hL1) h
          rwa [negOuterModeIdx_involutive hL1, negOuterModeIdx_involutive hL1] at h')
        (fun q _ => ⟨negOuterModeIdx hL1 q, Finset.mem_univ _, negOuterModeIdx_involutive hL1 q⟩) ?_
      intro q _
      change ‖conj ((torusOuterSmoothField L hL1 n_e hn).coeff p (negOuterModeIdx hL1 q))‖ ^ 2 /
          ‖torusWavevec L q.1.1.1‖ = _
      rw [Complex.norm_conj]
      have hwn : ‖torusWavevec L (negOuterModeIdx hL1 q).1.1.1‖ = ‖torusWavevec L q.1.1.1‖ := by
        change ‖torusWavevec L (-q.1.1.1)‖ = _
        rw [torusWavevec_neg, norm_neg]
      rw [hwn]
    rw [← hsum_eq]
    exact hcs_outer ((torusOuterConj hL1).toEquiv ((torusOuterSmoothField L hL1 n_e hn).coeff p)) x.1
  have hnorm_O : ∑' p : SobolevIdx, ‖F_O.coeff p‖ ^ 2 ≤ 7 * sobCutConst * π * C_E * (rL L + dL L) := by
    have heq : (fun p : SobolevIdx => ‖F_O.coeff p‖ ^ 2) =
        fun p => ‖(torusOuterSmoothField L hL1 n_e hn).coeff p‖ ^ 2 := funext fun p => by
      change ‖torusSplitEquiv hL1 (WithLp.toLp 2 (0, (torusOuterSmoothField L hL1 n_e hn).coeff p))‖ ^ 2 = _
      rw [(torusSplitEquiv hL1).norm_map, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : TorusInnerSpace L)‖ ^ 2 + ‖(torusOuterSmoothField L hL1 n_e hn).coeff p‖ ^ 2 = _
      simp
    rw [heq]
    exact torusOuterSmoothField_tsum_norm_sq_le hL hn
  have hmain := F_O.lintegral_sup_sq_mul_norm_sq_le b hb (torusFreqOp L)
    (torusFreqOp_isSemiboundedBelow_zero L) C hC_summ hC1 hC2 Ψ
  have hCS_pos : 0 < sobolevWeightSum (n_e + 2) := sobolevWeightSum_pos (by linarith)
  refine hmain.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have h1 := mul_le_mul_of_nonneg_left hC_tsum_le (by positivity : 0 ≤ 8 * sobolevWeightSum (n_e + 2))
    linarith
  · apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_left hnorm_O (by positivity : 0 ≤ 4 * sobolevWeightSum (n_e + 2))
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖Ψ‖)
    linarith

end ConcreteSmoothFields

end PauliFierzUV.PaperI
