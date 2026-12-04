import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Analysis.Basic
import PauliFierzUV.Foundations.Analysis.Fourier.PhysicsFourier
import PauliFierzUV.Foundations.Analysis.Fourier.BandLimited
import PauliFierzUV.Foundations.Analysis.Sobolev.WeakGrad
import PauliFierzUV.Foundations.Analysis.Sobolev.CubeExtension
import PauliFierzUV.Foundations.Analysis.Sobolev.PoincareSobolev
import PauliFierzUV.Foundations.Analysis.Neumann.GaugeProjection
import PauliFierzUV.PaperI.AgmonLattice
import PauliFierzUV.PaperI.CoherentBound
import PauliFierzUV.PaperI.FiniteModeModel
import PauliFierzUV.PaperI.FrameJensen
import PauliFierzUV.PaperI.HardyFieldSpace
import PauliFierzUV.PaperI.HardyFieldSpaceExt
import PauliFierzUV.PaperI.TorusGeometry

/-!
# Paper I, Section 6.2: Gram Matrix Trace Bounds (Lemma 6.6)

Paper I is arXiv:2610.34122. This module proves the Hilbert–Schmidt trace identities for `Π'` and
the scalar band projection `P`, and all parts of Lemma 6.6 (`lem:gram`) on `ℝ³` and `𝕋_L`
(Corollary 6.7 (`cor:hardy`) builds on this module in `PauliFierzUV.PaperI.HardyGap`):

1. **Hilbert–Schmidt trace identities for `Π'` and the scalar band projection `P`** on `ℝ³`:
   - `opTrace_bandProjR3_mul_weight_sq`: `Tr(Π' M_{w²} Π') = (π / 3) ∫ w²` for `w ∈ L² ∩ L^∞`.
   - `opTrace_scalarBandProjR3_mul_weight_sq`: `Tr(P M_{w²} P) = (π / 6) ∫ w²`.
   - Exact integral-kernel representation of `Π' M_{1_Q}` via `Fourier.transverseKernelInt`,
     and `opTrace_sq_adjoint_mul_self_eq` (`Tr((S^* S)²) = Tr((S S^*)²)`).
2. **Lemma 6.6 (`lem:gram`) (a), (b), (c)**:
   - (a) `Tr(B_Q) = ρ_m |Q|` and `L_Q = Tr(B_Q - B_Q²) = ‖1_{Q^c} Π' 1_Q‖_{HS}² = ∫_Q ∫_{Q^c} ‖K(x - y)‖_{HS}²`.
   - (b) `0 ≤ ρ_m |Q| - tr G_Q ≤ L_Q` on both `ℝ³` and `𝕋_L` via the `D_Q · χ̂₁` Fourier representation.
   - (c) On `ℝ³`, `L_Q ≤ 216 π s² log(1 + s / 2) ≤ 72 π C_K² s² log(1 + s / 2)` (`C_K = 3`).
-/

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate ContDiff Matrix

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Analysis
open PauliFierzUV.Foundations.Analysis.Neumann
open PauliFierzUV.Foundations.Analysis.Fourier (physFourierInt physFourierInvInt physFourierₗᵢ
  norm_physFourierₗᵢ inner_physFourierₗᵢ physFourierₗᵢ_eq_physFourierInt_ae
  transverseKernelInt transverseKernelInt_zero transverseKernelInt_eq_closedForm
  transverseKernel_hs_le_three)

/-! ### Section 1: Hilbert–Schmidt Trace Formulas & Integral-Kernel Representation -/

section HilbertSchmidtTraces

/-- Abstract cyclic trace identity for squares: `Tr((S^* S)²) = Tr((S S^*)²)` for any bounded
operator `S : H₁ →L[ℂ] H₂` and any Hilbert bases `b₁`, `b₂`. -/
lemma opTrace_sq_adjoint_mul_self_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (S : H₁ →L[ℂ] H₂) :
    opTrace b₁ ((S.adjoint.comp S).comp (S.adjoint.comp S))
      = opTrace b₂ ((S.comp S.adjoint).comp (S.comp S.adjoint)) := by
  let X : H₁ →L[ℂ] H₁ := S.adjoint.comp S
  have hXpos : X.IsPositive := by
    have h := ContinuousLinearMap.isPositive_self_comp_adjoint S.adjoint
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  let Q : H₁ →L[ℂ] H₁ := opSqrt X
  have hQadj : Q.adjoint = Q := opSqrt_adjoint X
  have hQ2 : Q.comp Q = X := opSqrt_comp_self hXpos
  let R : H₁ →L[ℂ] H₂ := S.comp Q
  have hR1 : R.adjoint.comp R = X.comp X := by
    have hcomm : Q.comp X = X.comp Q := by
      calc Q.comp X = Q.comp (Q.comp Q) := by rw [hQ2]
        _ = (Q.comp Q).comp Q := by ext v; rfl
        _ = X.comp Q := by rw [hQ2]
    calc R.adjoint.comp R = (Q.adjoint.comp S.adjoint).comp (S.comp Q) := by
            simp only [R, ContinuousLinearMap.adjoint_comp]
      _ = Q.comp ((S.adjoint.comp S).comp Q) := by rw [hQadj]; ext v; rfl
      _ = (Q.comp X).comp Q := by ext v; rfl
      _ = (X.comp Q).comp Q := by rw [hcomm]
      _ = X.comp (Q.comp Q) := by ext v; rfl
      _ = X.comp X := by rw [hQ2]
  have hR2 : R.comp R.adjoint = (S.comp S.adjoint).comp (S.comp S.adjoint) := by
    calc R.comp R.adjoint = (S.comp Q).comp (Q.adjoint.comp S.adjoint) := by
            simp only [R, ContinuousLinearMap.adjoint_comp]
      _ = S.comp ((Q.comp Q).comp S.adjoint) := by rw [hQadj]; ext v; rfl
      _ = S.comp (X.comp S.adjoint) := by rw [hQ2]
      _ = (S.comp S.adjoint).comp (S.comp S.adjoint) := by ext v; rfl
  rw [← hR1, ← hR2]
  exact opTrace_adjoint_mul_self_eq b₁ b₂ R

/-- `opTrace` of `T^* T` equals `∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)`. -/
lemma opTrace_adjoint_comp_eq_tsum_norm_sq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ι : Type*} (b : HilbertBasis ι ℂ H₁) (T : H₁ →L[ℂ] H₂) :
    opTrace b (T.adjoint.comp T) = ∑' i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
  unfold opTrace
  refine tsum_congr fun i => ?_
  congr 1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T (b i))

/-- Bounded measurable real weight multiplication operator `M_w` on `L²(ℝ³; E)`. -/
private lemma memLp_realWeight_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : Vec3 → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M)
    (f : Lp E 2 (volume : Measure Vec3)) :
    MemLp (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → E) x) 2 volume := by
  refine ((Lp.memLp f).norm.const_mul (max M 0)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hw_bd x).trans (le_max_left _ _)) (norm_nonneg _)

/-- Multiplication operator `M_w : Lp E 2 volume →L[ℂ] Lp E 2 volume` for bounded measurable real `w`. -/
def realWeightMulOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : Vec3 → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M) :
    Lp E 2 (volume : Measure Vec3) →L[ℂ] Lp E 2 (volume : Measure Vec3) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_realWeight_mul hw_m hw_bd f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_realWeight_mul hw_m hw_bd (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_realWeight_mul hw_m hw_bd f).toLp _)
            ((memLp_realWeight_mul hw_m hw_bd g).toLp _),
          (memLp_realWeight_mul hw_m hw_bd f).coeFn_toLp,
          (memLp_realWeight_mul hw_m hw_bd g).coeFn_toLp, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_realWeight_mul hw_m hw_bd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_realWeight_mul hw_m hw_bd f).toLp _),
          (memLp_realWeight_mul hw_m hw_bd f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    (max M 0) fun f => by
      change ‖(memLp_realWeight_mul hw_m hw_bd f).toLp _‖ ≤ max M 0 * ‖f‖
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (le_max_right M 0), ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) ?_
      rw [eLpNorm_congr_ae (memLp_realWeight_mul hw_m hw_bd f).coeFn_toLp,
        ← Real.enorm_eq_ofReal (le_max_right M 0), ← eLpNorm_const_smul (max M 0) (f : Vec3 → E)]
      refine eLpNorm_mono_ae (memLp_realWeight_mul hw_m hw_bd f).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (le_max_right M 0)]
      exact mul_le_mul_of_nonneg_right ((hw_bd x).trans (le_max_left _ _)) (norm_nonneg _)

lemma realWeightMulOp_coeFn_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : Vec3 → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M)
    (f : Lp E 2 (volume : Measure Vec3)) :
    ((realWeightMulOp hw_m hw_bd f : Lp E 2 volume) : Vec3 → E) =ᵐ[volume]
      fun x => (w x : ℂ) • (f : Vec3 → E) x :=
  (memLp_realWeight_mul hw_m hw_bd f).coeFn_toLp

lemma realWeightMulOp_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {w : Vec3 → ℝ} {M : ℝ} (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M) :
    (realWeightMulOp (E := E) hw_m hw_bd).adjoint = realWeightMulOp (E := E) hw_m hw_bd := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [realWeightMulOp_coeFn_ae hw_m hw_bd g, realWeightMulOp_coeFn_ae hw_m hw_bd f] with x hg hf
  rw [hg, hf, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Indicator multiplication operator `M_{1_S}` on `L²(ℝ³; ℂ³)` for measurable `S`. -/
def indicatorMulOp (S : Set Vec3) (hS : MeasurableSet S) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  realWeightMulOp (w := S.indicator (fun _ => (1 : ℝ))) (M := 1)
    (aestronglyMeasurable_const.indicator hS)
    (fun x => by by_cases hx : x ∈ S <;> simp [hx])

lemma indicatorMulOp_coeFn_ae {S : Set Vec3} (hS : MeasurableSet S)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((indicatorMulOp S hS f : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun x => S.indicator (f : Vec3 → Vec3C) x := by
  filter_upwards [realWeightMulOp_coeFn_ae (w := S.indicator (fun _ => (1 : ℝ))) (M := 1)
    (aestronglyMeasurable_const.indicator hS) (fun x => by by_cases hx : x ∈ S <;> simp [hx]) f] with x hx
  unfold indicatorMulOp
  rw [hx]
  by_cases h : x ∈ S <;> simp [h]

lemma indicatorMulOp_adjoint {S : Set Vec3} (hS : MeasurableSet S) :
    (indicatorMulOp S hS).adjoint = indicatorMulOp S hS :=
  realWeightMulOp_adjoint (E := Vec3C) _ _

lemma indicatorMulOp_comp_self {S : Set Vec3} (hS : MeasurableSet S) :
    (indicatorMulOp S hS).comp (indicatorMulOp S hS) = indicatorMulOp S hS := by
  ext1 f
  apply Lp.ext
  filter_upwards [indicatorMulOp_coeFn_ae hS (indicatorMulOp S hS f), indicatorMulOp_coeFn_ae hS f] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1]
  by_cases hx : x ∈ S <;> simp [hx, h2]

lemma indicatorMulOp_add_compl {S : Set Vec3} (hS : MeasurableSet S) :
    indicatorMulOp S hS + indicatorMulOp Sᶜ hS.compl = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (indicatorMulOp S hS f) (indicatorMulOp Sᶜ hS.compl f),
    indicatorMulOp_coeFn_ae hS f, indicatorMulOp_coeFn_ae hS.compl f] with x hadd h1 h2
  rw [add_apply, hadd, Pi.add_apply, h1, h2, one_apply_eq_self]
  by_cases hx : x ∈ S <;> simp [hx]

/-- `L²` norm squared of an `Lp` function equals the integral of its pointwise squared norm. -/
lemma lp_norm_sq_eq_integral' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure Vec3} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x : Vec3, ‖(f : Vec3 → E) x‖ ^ 2 ∂μ := by
  have h1 : (‖f‖ ^ 2 : ℝ) = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x => ⟪(f : Vec3 → E) x, (f : Vec3 → E) x⟫_ℂ) μ := L2.integrable_inner f f
  have hre : (∫ x, ⟪(f : Vec3 → E) x, (f : Vec3 → E) x⟫_ℂ ∂μ).re =
      ∫ x, (⟪(f : Vec3 → E) x, (f : Vec3 → E) x⟫_ℂ).re ∂μ := by
    simpa only [Complex.reCLM_apply] using (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint).symm
  rw [hre]
  refine integral_congr_ae (Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) ((f : Vec3 → E) x))

/-- Standard basis vector `e_j` in `Vec3C = ℂ³`. -/
def stdBasisC (j : Fin 3) : Vec3C :=
  vecToComplex 3 (stdBasis j)

lemma norm_stdBasisC (j : Fin 3) : ‖stdBasisC j‖ = 1 := by
  unfold stdBasisC; rw [(vecToComplex 3).norm_map, norm_stdBasis]

lemma inner_stdBasisC_left (j : Fin 3) (v : Vec3C) : ⟪stdBasisC j, v⟫_ℂ = v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases j <;> simp [stdBasisC, stdBasis]

/-- **Hilbert–Schmidt trace formula for `Π' M_{w²} Π'` on `ℝ³`**:
for every measurable real weight `w ∈ L²(ℝ³; ℝ) ∩ L^∞(ℝ³; ℝ)` and every countable Hilbert basis `b`
of `L²(ℝ³; ℂ³)`, `Tr((Π' M_w)(Π' M_w)^*) = (π / 3) ∫ w²`. -/
theorem opTrace_bandProjR3_mul_weight_sq {w : Vec3 → ℝ} {M : ℝ}
    (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M) (hw_L2 : MemLp w 2 volume)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    let Mw := realWeightMulOp (E := Vec3C) hw_m hw_bd
    opTrace b ((bandProjR3.comp Mw).comp (bandProjR3.comp Mw).adjoint)
      = ENNReal.ofReal ((π / 3) * ∫ x : Vec3, w x ^ 2) := by
  intro Mw
  have hpi := pi_pos
  rw [← opTrace_adjoint_mul_self_eq b b (bandProjR3.comp Mw), opTrace_adjoint_comp_eq_tsum_norm_sq]
  -- Define the `L²(ℝ³; ℂ³)` test functions `φ_{k,j}(x) = (2π)^{-3/2} w(x) e^{i ⟪k, x⟫} P_⊥(k) e_j`.
  have hmem_phi : ∀ (k : Vec3) (j : Fin 3),
      MemLp (fun x : Vec3 => ((((2 * π) ^ (-(3 : ℝ) / 2) * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) • transverseProjC k (stdBasisC j)) 2 volume := by
    intro k j
    refine (hw_L2.norm.const_mul ((2 * π) ^ (-(3 : ℝ) / 2))).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (((Complex.continuous_ofReal.comp_aestronglyMeasurable (hw_m.const_mul _)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable).smul aestronglyMeasurable_const)
    · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
        show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
      have hP : ‖transverseProjC k (stdBasisC j)‖ ≤ 1 :=
        (norm_transverseProjC_le k _).trans_eq (norm_stdBasisC j)
      exact mul_le_of_le_one_right (by positivity) hP
  let phi : Vec3 → Fin 3 → Lp Vec3C 2 (volume : Measure Vec3) := fun k j => (hmem_phi k j).toLp _
  have hnorm_phi_sq : ∀ (k : Vec3) (j : Fin 3),
      ‖phi k j‖ ^ 2 = ((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC j)‖ ^ 2 * ∫ x : Vec3, w x ^ 2 := by
    intro k j
    rw [lp_norm_sq_eq_integral']
    have hpt : (fun x : Vec3 => ‖(phi k j : Vec3 → Vec3C) x‖ ^ 2) =ᵐ[volume]
        fun x => (((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC j)‖ ^ 2) * w x ^ 2 := by
      filter_upwards [(hmem_phi k j).coeFn_toLp] with x hx
      rw [hx, norm_smul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
        show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, mul_pow, sq_abs,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      norm_cast; ring
    rw [integral_congr_ae hpt, integral_const_mul]
  -- Key pointwise inner-product identity for any `f ∈ L²(ℝ³; ℂ³)`:
  have hwf_L1 : ∀ f : Lp Vec3C 2 (volume : Measure Vec3),
      Integrable (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) volume := fun f => by
    have hprod : Integrable (fun x : Vec3 => ‖w x‖ * ‖(f : Vec3 → Vec3C) x‖) volume :=
      hw_L2.norm.integrable_mul (Lp.memLp f).norm
    refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).smul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Complex.norm_real]
  have hinner_pt : ∀ (f : Lp Vec3C 2 (volume : Measure Vec3)) (k : Vec3) (j : Fin 3),
      ⟪phi k j, f⟫_ℂ =
        (transverseProjC k ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
          vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) k)) j := by
    intro f k j
    rw [L2.inner_def]
    have h1 : ∫ x : Vec3, ⟪(phi k j : Vec3 → Vec3C) x, (f : Vec3 → Vec3C) x⟫_ℂ =
        ∫ x : Vec3, ⟪transverseProjC k (stdBasisC j),
          ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
            (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((w x : ℂ) • (f : Vec3 → Vec3C) x)))⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [(hmem_phi k j).coeFn_toLp] with x hx
      rw [hx, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_mul]
      ring
    rw [h1]
    have hint_v : Integrable (fun x : Vec3 =>
        Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) • ((w x : ℂ) • (f : Vec3 → Vec3C) x)) volume := by
      refine (hwf_L1 f).norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul (hwf_L1 f).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, show -Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((-⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcomm := (innerSL ℂ (transverseProjC k (stdBasisC j))).integral_comp_comm
      (hint_v.smul ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)))
    simp only [innerSL_apply_apply, Pi.smul_apply] at hcomm
    rw [hcomm, integral_smul]
    have hvec_eq : (∫ a : Vec3, Complex.exp (-Complex.I * (⟪k, a⟫_ℝ : ℂ)) • ((w a : ℂ) • (f : Vec3 → Vec3C) a)) =
        vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (f : Vec3 → Vec3C) x) k := by
      ext r
      have hci := (vec3CProjCLM r).integral_comp_comm hint_v
      simpa [vec3CProjCLM, vec3PhysFourierInt, physFourierInt] using hci.symm
    rw [hvec_eq, ← inner_transverseProjC_self, inner_stdBasisC_left]
  -- Key identity: for every `f ∈ L²(ℝ³; ℂ³)`, `‖Π' (Mw f)‖² = ∫_{‖k‖ < π} ∑_j ‖⟪phi k j, f⟫‖² dk`.
  have hnorm_eq : ∀ f : Lp Vec3C 2 (volume : Measure Vec3),
      ENNReal.ofReal (‖bandProjR3 (Mw f)‖ ^ 2) =
        ∫⁻ k in Metric.ball (0 : Vec3) π, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, f⟫_ℂ‖ ^ 2) := by
    intro f
    have hwf_L2 := memLp_realWeight_mul hw_m hw_bd f
    have hMw_eq : Mw f = hwf_L2.toLp _ := rfl
    have hfhat := vec3PhysFourierₗᵢ_eq_int_ae (hwf_L1 f) hwf_L2
    rw [← hMw_eq] at hfhat
    have hint_ball : IntegrableOn (fun k : Vec3 => ∑ j : Fin 3, ‖⟪phi k j, f⟫_ℂ‖ ^ 2)
        (Metric.ball (0 : Vec3) π) volume := by
      have hint0 : IntegrableOn (fun k : Vec3 =>
            ‖transverseProjC k ((vec3PhysFourierₗᵢ (Mw f) : Vec3 → Vec3C) k)‖ ^ 2)
          (Metric.ball (0 : Vec3) π) volume := by
        refine (Lp.memLp (vec3PhysFourierₗᵢ (Mw f))).norm.integrable_sq.integrableOn.mono' ?_ ?_
        · exact ((measurable_transverseProjC.comp_aemeasurable
            (aemeasurable_id.prodMk (Lp.aestronglyMeasurable _).aemeasurable)).norm.pow_const 2).aestronglyMeasurable.restrict
        · exact Eventually.of_forall fun k => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_transverseProjC_le k _) 2
      refine hint0.congr ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      simp_rw [hinner_pt f k, ← hk, norm_sq_vecC]
    rw [norm_bandProjR3_sq (Mw f)]
    have heq_int : ∫ k in Metric.ball (0 : Vec3) π,
          ‖transverseProjC k ((vec3PhysFourierₗᵢ (Mw f) : Vec3 → Vec3C) k)‖ ^ 2
        = ∫ k in Metric.ball (0 : Vec3) π, ∑ j : Fin 3, ‖⟪phi k j, f⟫_ℂ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      simp_rw [hinner_pt f k, ← hk, norm_sq_vecC]
    rw [heq_int, ofReal_integral_eq_lintegral_ofReal hint_ball
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  -- Measurability of `k ↦ ENNReal.ofReal (∑_j ‖⟪phi k j, b n⟫‖²)` for Tonelli!
  have hmeas_term : ∀ n : ι, AEMeasurable (fun k : Vec3 =>
      ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, b n⟫_ℂ‖ ^ 2))
      (volume.restrict (Metric.ball (0 : Vec3) π)) := fun n => by
    have hcont_f : Continuous (vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (b n : Vec3 → Vec3C) x)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun i => ?_)
      exact Fourier.continuous_physFourierInt ((vec3CProjCLM i).integrable_comp (hwf_L1 (b n)))
    let F : Vec3 → Vec3C := fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
      vec3PhysFourierInt (fun x : Vec3 => (w x : ℂ) • (b n : Vec3 → Vec3C) x) k)
    have hcont_F : Continuous F := hcont_f.const_smul ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ))
    have hmeas_v : Measurable (fun k : Vec3 => ‖transverseProjC k (F k)‖ ^ 2) :=
      (measurable_transverseProjC.comp (measurable_id.prodMk hcont_F.measurable)).norm.pow_const 2
    have hpt : (fun k : Vec3 => ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, b n⟫_ℂ‖ ^ 2)) =
        fun k => ENNReal.ofReal (‖transverseProjC k (F k)‖ ^ 2) := by
      funext k; congr 1
      rw [norm_sq_vecC]
      exact Finset.sum_congr rfl fun j _ => by rw [hinner_pt (b n) k j]
    rw [hpt]
    exact hmeas_v.ennreal_ofReal.aemeasurable
  -- Swap `∑'_n` and `∫⁻_k` via Tonelli, then apply Parseval `∑'_n ‖⟪phi k j, b n⟫‖² = ‖phi k j‖²`!
  simp_rw [ContinuousLinearMap.comp_apply, hnorm_eq]
  rw [← lintegral_tsum hmeas_term]
  have hparseval : ∀ k : Vec3, k ≠ 0 →
      (∑' n : ι, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, b n⟫_ℂ‖ ^ 2)) =
        ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * 2 * ∫ x : Vec3, w x ^ 2) := by
    intro k hk
    have hsum_j : ∀ n : ι, ENNReal.ofReal (∑ j : Fin 3, ‖⟪phi k j, b n⟫_ℂ‖ ^ 2) =
        ∑ j : Fin 3, ENNReal.ofReal (‖⟪phi k j, b n⟫_ℂ‖ ^ 2) := fun n =>
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    simp_rw [hsum_j, Fin.sum_univ_three, ENNReal.tsum_add]
    have hpar_j : ∀ j : Fin 3, (∑' n : ι, ENNReal.ofReal (‖⟪phi k j, b n⟫_ℂ‖ ^ 2)) =
        ENNReal.ofReal (‖phi k j‖ ^ 2) := fun j => by
      rw [← parseval_ennreal b (phi k j)]
      exact tsum_congr fun n => by rw [norm_inner_symm]
    simp_rw [hpar_j, hnorm_phi_sq]
    rw [← ENNReal.ofReal_add (by have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)
        (by have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity),
      ← ENNReal.ofReal_add (by have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)
        (by have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)]
    congr 1
    have htr2 : ∑ j : Fin 3, ‖transverseProjC k (stdBasisC j)‖ ^ 2 = 2 := by
      have hk2 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
      have hcomp : ∀ j : Fin 3, ‖transverseProjC k (stdBasisC j)‖ ^ 2 = 1 - (k j) ^ 2 / ‖k‖ ^ 2 := by
        intro j
        have hsq : ((‖transverseProjC k (stdBasisC j)‖ ^ 2 : ℝ) : ℂ) =
            ⟪transverseProjC k (stdBasisC j), transverseProjC k (stdBasisC j)⟫_ℂ := by
          rw [Complex.ofReal_pow]; simp
        rw [← inner_transverseProjC_self, transverseProjC_idempotent, inner_stdBasisC_left] at hsq
        have hval : (transverseProjC k (stdBasisC j)) j = ((1 - (k j) ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ) := by
          unfold transverseProjC
          simp only [hk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdBasisC,
            vecToComplex_apply, stdBasis_apply]
          have hin : ⟪vecToComplex 3 k, vecToComplex 3 (stdBasis j)⟫_ℂ = (k j : ℂ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            fin_cases j <;> simp [stdBasis]
          rw [hin]; push_cast; ring
        rw [hval] at hsq
        exact Complex.ofReal_inj.1 hsq
      simp_rw [hcomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, ← norm_sq_vec, div_self hk2]
      norm_num
    rw [Fin.sum_univ_three] at htr2
    calc (((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC 0)‖ ^ 2 * ∫ x : Vec3, w x ^ 2) +
            (((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC 1)‖ ^ 2 * ∫ x : Vec3, w x ^ 2) +
            (((2 * π) ^ 3)⁻¹ * ‖transverseProjC k (stdBasisC 2)‖ ^ 2 * ∫ x : Vec3, w x ^ 2)
        = ((2 * π) ^ 3)⁻¹ * (‖transverseProjC k (stdBasisC 0)‖ ^ 2 +
            ‖transverseProjC k (stdBasisC 1)‖ ^ 2 + ‖transverseProjC k (stdBasisC 2)‖ ^ 2) *
            ∫ x : Vec3, w x ^ 2 := by ring
      _ = ((2 * π) ^ 3)⁻¹ * 2 * ∫ x : Vec3, w x ^ 2 := by rw [htr2]
  have hae_ne : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)), k ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  rw [lintegral_congr_ae (hae_ne.mono hparseval), setLIntegral_const, volume_ball_vec3 hpi.le,
    ← ENNReal.ofReal_mul (by
      have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)]
  congr 1
  field_simp [hpi.ne']; ring

/-! #### Scalar Band Projection `P = ℱ⁻¹ 1_{‖k‖ < π} ℱ` and Hilbert–Schmidt Trace `(π / 6) ∫ w²` -/

private lemma memLp_scalarMomBandProjR3 (g : Lp ℂ 2 (volume : Measure Vec3)) :
    MemLp (fun k : Vec3 => if ‖k‖ < π then (g : Vec3 → ℂ) k else 0) 2 volume := by
  have hm : AEStronglyMeasurable (fun k : Vec3 => if ‖k‖ < π then (g : Vec3 → ℂ) k else 0) volume := by
    have hopen : IsOpen {k : Vec3 | ‖k‖ < π} := isOpen_lt continuous_norm continuous_const
    exact ((Lp.aestronglyMeasurable g).indicator hopen.measurableSet).congr
      (Eventually.of_forall fun k => by simp [Set.indicator])
  refine (Lp.memLp g).norm.mono' hm (Eventually.of_forall fun k => ?_)
  split_ifs <;> simp

private def scalarMomBandProjR3LM :
    Lp ℂ 2 (volume : Measure Vec3) →ₗ[ℂ] Lp ℂ 2 (volume : Measure Vec3) where
  toFun := fun g => (memLp_scalarMomBandProjR3 g).toLp _
  map_add' := fun g h => by
    apply Lp.ext
    filter_upwards [(memLp_scalarMomBandProjR3 (g + h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_scalarMomBandProjR3 g).toLp _) ((memLp_scalarMomBandProjR3 h).toLp _),
      (memLp_scalarMomBandProjR3 g).coeFn_toLp, (memLp_scalarMomBandProjR3 h).coeFn_toLp,
      Lp.coeFn_add g h] with k h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
    split_ifs <;> simp
  map_smul' := fun c g => by
    apply Lp.ext
    filter_upwards [(memLp_scalarMomBandProjR3 (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_scalarMomBandProjR3 g).toLp _),
      (memLp_scalarMomBandProjR3 g).coeFn_toLp, Lp.coeFn_smul c g] with k h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
    split_ifs <;> simp

/-- Momentum-space scalar ball projection `1_{‖k‖ < π}` on `L²(ℝ³; ℂ)`. -/
def scalarMomBandProjR3 :
    Lp ℂ 2 (volume : Measure Vec3) →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) :=
  LinearMap.mkContinuous scalarMomBandProjR3LM 1 fun g => by
    change ‖(memLp_scalarMomBandProjR3 g).toLp _‖ ≤ 1 * ‖g‖
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne ?_
    rw [eLpNorm_congr_ae (memLp_scalarMomBandProjR3 g).coeFn_toLp]
    refine eLpNorm_mono_ae (memLp_scalarMomBandProjR3 g).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    split_ifs <;> simp

/-- Full-space scalar band projection `P = ℱ⁻¹ 1_{‖k‖ < π} ℱ` on `L²(ℝ³; ℂ)`. -/
def scalarBandProjR3 :
    Lp ℂ 2 (volume : Measure Vec3) →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) :=
  (physFourierₗᵢ 3).symm.toLinearIsometry.toContinuousLinearMap.comp
    (scalarMomBandProjR3.comp (physFourierₗᵢ 3).toLinearIsometry.toContinuousLinearMap)

lemma norm_scalarBandProjR3_sq (f : Lp ℂ 2 (volume : Measure Vec3)) :
    ‖scalarBandProjR3 f‖ ^ 2 =
      ∫ k in Metric.ball (0 : Vec3) π, ‖((physFourierₗᵢ 3 f : Lp ℂ 2 volume) : Vec3 → ℂ) k‖ ^ 2 := by
  have hnorm : ‖scalarBandProjR3 f‖ = ‖scalarMomBandProjR3 (physFourierₗᵢ 3 f)‖ :=
    (physFourierₗᵢ 3).symm.norm_map _
  rw [hnorm, lp_norm_sq_eq_integral']
  have hae : (fun k : Vec3 => ‖(scalarMomBandProjR3 (physFourierₗᵢ 3 f) : Vec3 → ℂ) k‖ ^ 2) =ᵐ[volume]
      (Metric.ball (0 : Vec3) π).indicator (fun k => ‖(physFourierₗᵢ 3 f : Vec3 → ℂ) k‖ ^ 2) := by
    filter_upwards [(memLp_scalarMomBandProjR3 (physFourierₗᵢ 3 f)).coeFn_toLp] with k hk
    change ‖((memLp_scalarMomBandProjR3 (physFourierₗᵢ 3 f)).toLp _ : Vec3 → ℂ) k‖ ^ 2 = _
    rw [hk]
    by_cases h : k ∈ Metric.ball (0 : Vec3) π
    · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
      simp [h, hlt]
    · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
      simp [h, hge]
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball]

/-- **Scalar Hilbert–Schmidt trace formula for `P M_{w²} P` on `ℝ³`**:
for every measurable real weight `w ∈ L²(ℝ³; ℝ) ∩ L^∞(ℝ³; ℝ)` and every countable Hilbert basis `b`
of `L²(ℝ³; ℂ)`, `∑'_n ‖P (M_w (b n))‖² = (π / 6) ∫ w²`. -/
theorem tsum_norm_scalarBandProjR3_mul_weight_sq {w : Vec3 → ℝ} {M : ℝ}
    (hw_m : AEStronglyMeasurable w volume) (hw_bd : ∀ x, |w x| ≤ M) (hw_L2 : MemLp w 2 volume)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure Vec3))) :
    let Mw := realWeightMulOp (E := ℂ) hw_m hw_bd
    ∑' n : ι, ENNReal.ofReal (‖scalarBandProjR3 (Mw (b n))‖ ^ 2)
      = ENNReal.ofReal ((π / 6) * ∫ x : Vec3, w x ^ 2) := by
  intro Mw
  have hpi := pi_pos
  have hmem_phi : ∀ k : Vec3,
      MemLp (fun x : Vec3 => (((2 * π) ^ (-(3 : ℝ) / 2) * w x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) 2 volume := fun k => by
    refine (hw_L2.norm.const_mul ((2 * π) ^ (-(3 : ℝ) / 2))).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hw_m.const_mul _)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
      show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  let phi : Vec3 → Lp ℂ 2 (volume : Measure Vec3) := fun k => (hmem_phi k).toLp _
  have hnorm_phi_sq : ∀ k : Vec3, ‖phi k‖ ^ 2 = ((2 * π) ^ 3)⁻¹ * ∫ x : Vec3, w x ^ 2 := fun k => by
    rw [lp_norm_sq_eq_integral']
    have hpt : (fun x : Vec3 => ‖(phi k : Vec3 → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x => ((2 * π) ^ 3)⁻¹ * w x ^ 2 := by
      filter_upwards [(hmem_phi k).coeFn_toLp] with x hx
      rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2)),
        show Complex.I * (⟪k, x⟫_ℝ : ℂ) = (⟪k, x⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, mul_pow, sq_abs,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      norm_cast
    rw [integral_congr_ae hpt, integral_const_mul]
  have hinner_pt : ∀ (f : Lp ℂ 2 (volume : Measure Vec3)) (k : Vec3),
      ⟪phi k, f⟫_ℂ = ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        physFourierInt (fun x : Vec3 => (w x : ℂ) * (f : Vec3 → ℂ) x) k) := fun f k => by
    rw [L2.inner_def]
    unfold physFourierInt
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hmem_phi k).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hnorm_eq : ∀ f : Lp ℂ 2 (volume : Measure Vec3),
      ENNReal.ofReal (‖scalarBandProjR3 (Mw f)‖ ^ 2) =
        ∫⁻ k in Metric.ball (0 : Vec3) π, ENNReal.ofReal (‖⟪phi k, f⟫_ℂ‖ ^ 2) := fun f => by
    have hwf_L1 : Integrable (fun x : Vec3 => (w x : ℂ) * (f : Vec3 → ℂ) x) volume := by
      have hprod : Integrable (fun x : Vec3 => ‖w x‖ * ‖(f : Vec3 → ℂ) x‖) volume :=
        hw_L2.norm.integrable_mul (Lp.memLp f).norm
      refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).mul
        (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => by rw [norm_mul, Complex.norm_real])
    have hwf_L2 : MemLp (fun x : Vec3 => (w x : ℂ) * (f : Vec3 → ℂ) x) 2 volume :=
      memLp_realWeight_mul hw_m hw_bd f
    have hMw_eq : Mw f = hwf_L2.toLp _ := rfl
    have hfhat := physFourierₗᵢ_eq_physFourierInt_ae hwf_L1 hwf_L2
    rw [← hMw_eq] at hfhat
    have hint_ball : IntegrableOn (fun k : Vec3 => ‖⟪phi k, f⟫_ℂ‖ ^ 2)
        (Metric.ball (0 : Vec3) π) volume := by
      refine (Lp.memLp (physFourierₗᵢ 3 (Mw f))).norm.integrable_sq.integrableOn.congr ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      rw [hinner_pt f k, hk]; norm_num
    rw [norm_scalarBandProjR3_sq (Mw f)]
    have heq_int : ∫ k in Metric.ball (0 : Vec3) π, ‖(physFourierₗᵢ 3 (Mw f) : Vec3 → ℂ) k‖ ^ 2
        = ∫ k in Metric.ball (0 : Vec3) π, ‖⟪phi k, f⟫_ℂ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfhat] with k hk
      rw [hinner_pt f k, hk]; norm_num
    rw [heq_int, ofReal_integral_eq_lintegral_ofReal hint_ball (Eventually.of_forall fun _ => sq_nonneg _)]
  have hmeas_term : ∀ n : ι, AEMeasurable (fun k : Vec3 => ENNReal.ofReal (‖⟪phi k, b n⟫_ℂ‖ ^ 2))
      (volume.restrict (Metric.ball (0 : Vec3) π)) := fun n => by
    have hwf_L1 : Integrable (fun x : Vec3 => (w x : ℂ) * (b n : Vec3 → ℂ) x) volume := by
      have hprod : Integrable (fun x : Vec3 => ‖w x‖ * ‖(b n : Vec3 → ℂ) x‖) volume :=
        hw_L2.norm.integrable_mul (Lp.memLp (b n)).norm
      refine hprod.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_m).mul
        (Lp.aestronglyMeasurable (b n))) (Eventually.of_forall fun x => by rw [norm_mul, Complex.norm_real])
    have hpt : (fun k : Vec3 => ENNReal.ofReal (‖⟪phi k, b n⟫_ℂ‖ ^ 2)) = fun k =>
        ENNReal.ofReal (‖((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          physFourierInt (fun x : Vec3 => (w x : ℂ) * (b n : Vec3 → ℂ) x) k)‖ ^ 2) := by
      funext k; rw [hinner_pt (b n) k]
    rw [hpt]
    exact ((continuous_const.mul (Fourier.continuous_physFourierInt hwf_L1)).norm.pow 2).measurable.ennreal_ofReal.aemeasurable
  simp_rw [hnorm_eq]
  rw [← lintegral_tsum hmeas_term]
  have hpar : ∀ k : Vec3, (∑' n : ι, ENNReal.ofReal (‖⟪phi k, b n⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (((2 * π) ^ 3)⁻¹ * ∫ x : Vec3, w x ^ 2) := fun k => by
    rw [← hnorm_phi_sq k, ← parseval_ennreal b (phi k)]
    exact tsum_congr fun n => by rw [norm_inner_symm]
  simp_rw [hpar]
  rw [setLIntegral_const, volume_ball_vec3 hpi.le,
    ← ENNReal.ofReal_mul (by
      have : 0 ≤ ∫ x : Vec3, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _; positivity)]
  congr 1
  field_simp [hpi.ne']; ring

/-! #### Inverse `L²` Physics Fourier Transform & Exact Integral Kernel for `Π' M_{1_Q}` -/

/-- Negation reflection `f ↦ (x ↦ f (-x))` on `L²(ℝ³; ℂ)` (unitary involution). -/
private lemma memLp_neg_vec3 (f : Lp ℂ 2 (volume : Measure Vec3)) :
    MemLp (fun x : Vec3 => (f : Vec3 → ℂ) (-x)) 2 volume := by
  have hmp : MeasurePreserving (fun x : Vec3 => -x) volume volume := Measure.measurePreserving_neg volume
  exact (Lp.memLp f).comp_measurePreserving hmp

/-- On `L¹ ∩ L²(ℝ³; ℂ)`, `(physFourierₗᵢ 3).symm` agrees a.e. with `(2π)^{-3/2} ∫ e^{i ⟪k, x⟫} g(k) dk`. -/
theorem physFourierₗᵢ_symm_eq_invInt_ae {g : Vec3 → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (((physFourierₗᵢ 3).symm (hg2.toLp g) : Lp ℂ 2 volume) : Vec3 → ℂ) =ᵐ[volume]
      fun x => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ k : Vec3, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k) := by
  have hmp : MeasurePreserving (fun x : Vec3 => -x) volume volume := Measure.measurePreserving_neg volume
  have hgneg1 : Integrable (fun k : Vec3 => g (-k)) volume := hg1.comp_neg
  have hgneg2 : MemLp (fun k : Vec3 => g (-k)) 2 volume := hg2.comp_measurePreserving hmp
  let u : Lp ℂ 2 (volume : Measure Vec3) := physFourierₗᵢ 3 (hgneg2.toLp _)
  have hu_ae : (u : Vec3 → ℂ) =ᵐ[volume] fun x => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ k : Vec3, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k) := by
    refine (physFourierₗᵢ_eq_physFourierInt_ae hgneg1 hgneg2).trans (Eventually.of_forall fun x => ?_)
    have hsub : physFourierInt (fun k : Vec3 => g (-k)) x =
        ∫ k : Vec3, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k := by
      unfold physFourierInt
      rw [← integral_neg_eq_self (fun k : Vec3 => Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * g (-k)) volume]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [neg_neg, inner_neg_right, real_inner_comm]; push_cast; ring_nf
    dsimp only
    rw [hsub]; norm_num
  -- Prove `u = (physFourierₗᵢ 3).symm (hg2.toLp g)` by showing `⟪u, f⟫ = ⟪hg2.toLp g, physFourierₗᵢ 3 f⟫`
  -- for every `f ∈ L¹ ∩ L²`, then approximating any `f ∈ L²` by `1_{B(0, n)} f`!
  suffices heq : u = (physFourierₗᵢ 3).symm (hg2.toLp g) by rwa [← heq]
  have hL1L2 : ∀ f : Lp ℂ 2 (volume : Measure Vec3), Integrable (f : Vec3 → ℂ) volume →
      ⟪u, f⟫_ℂ = ⟪(physFourierₗᵢ 3).symm (hg2.toLp g), f⟫_ℂ := by
    intro f hf1
    rw [← inner_physFourierₗᵢ (d := 3) ((physFourierₗᵢ 3).symm (hg2.toLp g)) f,
      (physFourierₗᵢ 3).apply_symm_apply]
    have hf2 : MemLp (f : Vec3 → ℂ) 2 volume := Lp.memLp f
    have hfhat : (physFourierₗᵢ 3 f : Vec3 → ℂ) =ᵐ[volume]
        fun k => ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * physFourierInt (f : Vec3 → ℂ) k) := by
      have h := physFourierₗᵢ_eq_physFourierInt_ae hf1 hf2
      have hto : hf2.toLp (f : Vec3 → ℂ) = f := Lp.toLp_coeFn f hf2
      rw [hto] at h
      exact h.trans (Eventually.of_forall fun k => by norm_num)
    rw [L2.inner_def, L2.inner_def]
    have hL : ∫ x : Vec3, ⟪(u : Vec3 → ℂ) x, (f : Vec3 → ℂ) x⟫_ℂ =
        ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ x : Vec3, ∫ k : Vec3, starRingEnd ℂ (g k) *
            Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (f : Vec3 → ℂ) x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hu_ae.mono fun x hx => ?_)
      dsimp only at hx ⊢
      rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← integral_conj,
        ← mul_assoc, mul_comm ((f : Vec3 → ℂ) x) _, mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hR : ∫ k : Vec3, ⟪(hg2.toLp g : Vec3 → ℂ) k, (physFourierₗᵢ 3 f : Vec3 → ℂ) k⟫_ℂ =
        ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ k : Vec3, ∫ x : Vec3, starRingEnd ℂ (g k) *
            Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (f : Vec3 → ℂ) x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp, hfhat] with k hk1 hk2
      rw [hk1, hk2, RCLike.inner_apply]
      unfold physFourierInt
      rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hL, hR]
    congr 1
    have hprod_int : Integrable (fun p : Vec3 × Vec3 =>
        starRingEnd ℂ (g p.2) * Complex.exp (-Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) * (f : Vec3 → ℂ) p.1)
        (volume.prod volume) := by
      have hmaj : Integrable (fun p : Vec3 × Vec3 => ‖(f : Vec3 → ℂ) p.1‖ * ‖g p.2‖) (volume.prod volume) :=
        hf1.norm.mul_prod hg1.norm
      have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
          starRingEnd ℂ (g p.2) * Complex.exp (-Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) * (f : Vec3 → ℂ) p.1)
          (volume.prod volume) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable (hg1.aestronglyMeasurable.comp_snd)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_inner (𝕜 := ℝ)).comp (continuous_snd.prodMk continuous_fst))))).aestronglyMeasurable).mul
          (hf1.aestronglyMeasurable.comp_fst)
      refine hmaj.mono' hm (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj,
        show -Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ) = ((-⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
    exact integral_integral_swap hprod_int
  apply ext_inner_right ℂ
  intro f
  let fn : ℕ → Lp ℂ 2 (volume : Measure Vec3) := fun n =>
    ((Lp.memLp f).indicator (measurableSet_ball (x := (0 : Vec3)) (ε := (n : ℝ))).nullMeasurableSet).toLp _
  have hfn_L1 : ∀ n : ℕ, Integrable (fn n : Vec3 → ℂ) volume := fun n => by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) (n : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h1 : IntegrableOn (f : Vec3 → ℂ) (Metric.ball (0 : Vec3) (n : ℝ)) volume :=
      memLp_one_iff_integrable.mp (((Lp.memLp f).restrict _).mono_exponent one_le_two)
    exact ((integrable_indicator_iff measurableSet_ball).2 h1).congr
      ((Lp.memLp f).indicator measurableSet_ball.nullMeasurableSet).coeFn_toLp.symm
  have hfn_tendsto : Tendsto fn atTop (nhds f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n : ℕ => ‖fn n - f‖ ^ 2) atTop (nhds 0) := by
      have hrew : ∀ n : ℕ, ‖fn n - f‖ ^ 2 =
          ∫ x : Vec3, (Metric.ball (0 : Vec3) (n : ℝ))ᶜ.indicator (fun x => ‖(f : Vec3 → ℂ) x‖ ^ 2) x := fun n => by
        rw [lp_norm_sq_eq_integral']
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (fn n) f,
          ((Lp.memLp f).indicator (measurableSet_ball (x := (0 : Vec3)) (ε := (n : ℝ))).nullMeasurableSet).coeFn_toLp] with x hsub hcoe
        rw [hsub, Pi.sub_apply, hcoe]
        by_cases hx : x ∈ Metric.ball (0 : Vec3) (n : ℝ)
        · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (show x ∉ (Metric.ball (0 : Vec3) (n : ℝ))ᶜ from not_not.2 hx)]
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (Metric.ball (0 : Vec3) (n : ℝ))ᶜ from hx)]
      simp_rw [hrew]
      have h0 : ∫ _x : Vec3, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖(f : Vec3 → ℂ) x‖ ^ 2)
        (fun n => ((Lp.aestronglyMeasurable f).norm.pow 2).indicator measurableSet_ball.compl)
        (Lp.memLp f).norm.integrable_sq
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ (Metric.ball (0 : Vec3) (n : ℝ))ᶜ
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx])
        (Eventually.of_forall fun x => ?_)
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor ‖x‖ + 1) fun n hn => ?_
      have hmem : x ∈ Metric.ball (0 : Vec3) (n : ℝ) := by
        simp only [Metric.mem_ball, dist_zero_right]
        have hlt : ‖x‖ < (Nat.floor ‖x‖ + 1 : ℝ) := Nat.lt_floor_add_one ‖x‖
        have hle : ((Nat.floor ‖x‖ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at hle; linarith
      simp [Set.indicator_of_notMem (show x ∉ (Metric.ball (0 : Vec3) (n : ℝ))ᶜ from not_not.2 hmem)]
    have hsqrt := hsq.sqrt
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have hL_lim : Tendsto (fun n => ⟪u, fn n⟫_ℂ) atTop (nhds ⟪u, f⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hfn_tendsto
  have hR_lim : Tendsto (fun n => ⟪(physFourierₗᵢ 3).symm (hg2.toLp g), fn n⟫_ℂ) atTop
      (nhds ⟪(physFourierₗᵢ 3).symm (hg2.toLp g), f⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hfn_tendsto
  exact tendsto_nhds_unique hL_lim (hR_lim.congr fun n => (hL1L2 (fn n) (hfn_L1 n)).symm)

/-- Exact integral-kernel representation of `Π' (1_S f)` for any finite-measure measurable `S ⊆ ℝ³`:
for a.e. `x ∈ ℝ³` and every `i : Fin 3`,
`(Π' (1_S f) x)_i = ∫ y in S, ∑ j, K_{ij}(x - y) f_j(y) dy`. -/
theorem bandProjR3_indicator_eq_kernel {S : Set Vec3} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    (f : Lp Vec3C 2 (volume : Measure Vec3)) :
    ((bandProjR3 (indicatorMulOp S hS f) : Lp Vec3C 2 volume) : Vec3 → Vec3C) =ᵐ[volume]
      fun x => WithLp.toLp 2 fun i : Fin 3 =>
        ∫ y in S, ∑ j : Fin 3, transverseKernelInt (x - y) i j * (f : Vec3 → Vec3C) y j := by
  have hf_L1 : Integrable (fun y : Vec3 => S.indicator (f : Vec3 → Vec3C) y) volume := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
    have h1 : IntegrableOn (f : Vec3 → Vec3C) S volume :=
      memLp_one_iff_integrable.mp (((Lp.memLp f).restrict S).mono_exponent one_le_two)
    exact (integrable_indicator_iff hS).2 h1
  have hf_L2 : MemLp (fun y : Vec3 => S.indicator (f : Vec3 → Vec3C) y) 2 volume :=
    (Lp.memLp f).indicator hS.nullMeasurableSet
  have hSf_eq : indicatorMulOp S hS f = hf_L2.toLp _ := by
    apply Lp.ext
    exact (indicatorMulOp_coeFn_ae hS f).trans hf_L2.coeFn_toLp.symm
  have hfhat := vec3PhysFourierₗᵢ_eq_int_ae hf_L1 hf_L2
  rw [← hSf_eq] at hfhat
  -- Coordinatewise Fourier multiplier `g_i(k) = 1_{‖k‖ < π} (P_⊥(k) f̂(k))_i` is in `L¹ ∩ L²`:
  let g : Fin 3 → Vec3 → ℂ := fun i k =>
    if ‖k‖ < π then
      (transverseProjC k ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
        vec3PhysFourierInt (fun y : Vec3 => S.indicator (f : Vec3 → Vec3C) y) k)) i
    else 0
  have hg_L2 : ∀ i : Fin 3, MemLp (g i) 2 volume := fun i => by
    refine ((vec3CProjCLM i).comp_memLp' (Lp.memLp (momBandProjR3 (vec3PhysFourierₗᵢ (indicatorMulOp S hS f))))).ae_eq ?_
    filter_upwards [momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ (indicatorMulOp S hS f)), hfhat] with k h1 h2
    simp only [Function.comp_apply, vec3CProjCLM, h1, h2, g]
    split_ifs <;> rfl
  have hg_L1 : ∀ i : Fin 3, Integrable (g i) volume := fun i => by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) π)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h1 : IntegrableOn (g i) (Metric.ball (0 : Vec3) π) volume :=
      memLp_one_iff_integrable.mp (((hg_L2 i).restrict _).mono_exponent one_le_two)
    refine ((integrable_indicator_iff measurableSet_ball).2 h1).congr (Eventually.of_forall fun k => ?_)
    by_cases h : k ∈ Metric.ball (0 : Vec3) π
    · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
      simp [g, hlt]
    · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
      simp [g, hge]
  have hcoord_eq : ∀ i : Fin 3,
      ((vec3CProjCLM i).compLp (momBandProjR3 (vec3PhysFourierₗᵢ (indicatorMulOp S hS f))) : Lp ℂ 2 volume) =
        (hg_L2 i).toLp (g i) := fun i => by
    apply Lp.ext
    filter_upwards [(vec3CProjCLM i).coeFn_compLp _,
      momBandProjR3_coeFn_ae (vec3PhysFourierₗᵢ (indicatorMulOp S hS f)), hfhat, (hg_L2 i).coeFn_toLp] with k h1 h2 h3 h4
    rw [h1, h4]
    simp only [vec3CProjCLM, h2, h3, g]
    split_ifs <;> rfl
  -- Compute inverse Fourier transform coordinatewise via `physFourierₗᵢ_symm_eq_invInt_ae` + Fubini!
  have hinv_coord : ∀ i : Fin 3,
      (((physFourierₗᵢ 3).symm ((vec3CProjCLM i).compLp
          (momBandProjR3 (vec3PhysFourierₗᵢ (indicatorMulOp S hS f)))) : Lp ℂ 2 volume) : Vec3 → ℂ)
        =ᵐ[volume] fun x => ∫ y in S, ∑ j : Fin 3, transverseKernelInt (x - y) i j * (f : Vec3 → Vec3C) y j := fun i => by
    rw [hcoord_eq i]
    refine (physFourierₗᵢ_symm_eq_invInt_ae (hg_L1 i) (hg_L2 i)).trans (Eventually.of_forall fun x => ?_)
    dsimp only
    have hpow : ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) =
        (((2 * π) ^ 3 : ℂ)⁻¹) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      push_cast; norm_cast
    have hproj_mat : ∀ (k : Vec3) (v : Vec3C), k ≠ 0 →
        (transverseProjC k v) i = ∑ j : Fin 3, (Fourier.transverseProjMat k i j : ℂ) * v j := fun k v hk => by
      unfold transverseProjC Fourier.transverseProjMat
      simp only [hk, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        vecToComplex_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin 3, (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) * v j = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hin : ⟪vecToComplex 3 k, v⟫_ℂ = ∑ j : Fin 3, (k j : ℂ) * v j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [h1, hin, Finset.sum_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hae_k : (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g i k) =ᵐ[volume]
        (Metric.ball (0 : Vec3) π).indicator fun k =>
          ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ y in S, ∑ j : Fin 3,
              (Fourier.transverseProjMat k i j : ℂ) *
                Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) * (f : Vec3 → Vec3C) y j) := by
      have hae0 : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae0] with k hk
      by_cases hmem : k ∈ Metric.ball (0 : Vec3) π
      · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hmem
        simp only [Set.indicator_of_mem hmem, g, hlt, ↓reduceIte, transverseProjC_smul, PiLp.smul_apply,
          smul_eq_mul, hproj_mat k _ hk]
        rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc]
        congr 1
        have hint_j : ∀ j : Fin 3, IntegrableOn (fun y : Vec3 =>
            (Fourier.transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) *
              (f : Vec3 → Vec3C) y j) S volume := fun j => by
          have hfS : IntegrableOn (f : Vec3 → Vec3C) S volume := (integrable_indicator_iff hS).1 hf_L1
          have hfj : IntegrableOn (fun y : Vec3 => (f : Vec3 → Vec3C) y j) S volume :=
            (vec3CProjCLM j).integrable_comp hfS
          refine hfj.norm.const_mul 1 |>.mono'
            ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner (continuous_const.sub continuous_id)))))).aestronglyMeasurable.mul
              hfj.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (⟪k, x - y⟫_ℝ : ℂ) = (⟪k, x - y⟫_ℝ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
          have hP1 : |Fourier.transverseProjMat k i j| ≤ 1 := by
            unfold Fourier.transverseProjMat
            simp only [hk, ↓reduceIte]
            have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
            have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
            have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
              rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
              nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
            by_cases hij : i = j
            · subst hij
              have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
              have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
                rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
                nlinarith [sq_abs (k i), abs_nonneg (k i)]
              simp only [↓reduceIte, ← sq]
              rw [abs_of_nonneg (by linarith)]; linarith
            · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
                abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
              exact hprod_le
          exact mul_le_of_le_one_left (norm_nonneg _) hP1
        rw [integral_finsetSum _ fun j _ => hint_j j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) *
            ((Fourier.transverseProjMat k i j : ℂ) *
              physFourierInt (fun y : Vec3 => S.indicator (f : Vec3 → Vec3C) y j) k) = _
        unfold physFourierInt
        have hind_j : (fun y : Vec3 => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
            S.indicator (f : Vec3 → Vec3C) y j) =
            S.indicator (fun y => Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (f : Vec3 → Vec3C) y j) := by
          funext y; by_cases hy : y ∈ S <;> simp [hy]
        rw [hind_j, integral_indicator hS, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg]
        have harg : -(Complex.I * (⟪k, y⟫_ℝ : ℂ)) = -Complex.I * (⟪k, y⟫_ℝ : ℂ) := by ring
        rw [harg]; ring
      · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hmem
        simp [g, hge]
    rw [integral_congr_ae hae_k, integral_indicator measurableSet_ball, integral_const_mul,
      ← mul_assoc, hpow]
    -- Apply Fubini between `k ∈ B(0, π)` and `y ∈ S`!
    have hprod_int : Integrable (fun p : Vec3 × Vec3 =>
        ∑ j : Fin 3, (Fourier.transverseProjMat p.1 i j : ℂ) *
          Complex.exp (Complex.I * (⟪p.1, x - p.2⟫_ℝ : ℂ)) * (f : Vec3 → Vec3C) p.2 j)
        ((volume.restrict (Metric.ball (0 : Vec3) π)).prod (volume.restrict S)) := by
      have hfS : IntegrableOn (f : Vec3 → Vec3C) S volume := (integrable_indicator_iff hS).1 hf_L1
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have hfj : IntegrableOn (fun y : Vec3 => (f : Vec3 → Vec3C) y j) S volume :=
        (vec3CProjCLM j).integrable_comp hfS
      have hmaj : Integrable (fun p : Vec3 × Vec3 => (1 : ℝ) * ‖(f : Vec3 → Vec3C) p.2 j‖)
          ((volume.restrict (Metric.ball (0 : Vec3) π)).prod (volume.restrict S)) :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).mul_prod hfj.norm
      have hmP : Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := by
        unfold Fourier.transverseProjMat
        exact Measurable.ite (measurableSet_singleton 0) measurable_const
          (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
      have hm : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
          (Fourier.transverseProjMat p.1 i j : ℂ) *
            Complex.exp (Complex.I * (⟪p.1, x - p.2⟫_ℝ : ℂ)) * (f : Vec3 → Vec3C) p.2 j)
          ((volume.restrict (Metric.ball (0 : Vec3) π)).prod (volume.restrict S)) :=
        (((Complex.continuous_ofReal.measurable.comp hmP).aestronglyMeasurable.comp_fst).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_inner (𝕜 := ℝ)).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))))).aestronglyMeasurable).mul
          (hfj.aestronglyMeasurable.comp_snd)
      refine hmaj.mono' hm (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (⟪p.1, x - p.2⟫_ℝ : ℂ) = (⟪p.1, x - p.2⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
      have hP1 : |Fourier.transverseProjMat p.1 i j| ≤ 1 := by
        by_cases hk : p.1 = 0
        · simp [Fourier.transverseProjMat, hk]
        · unfold Fourier.transverseProjMat
          simp only [hk, ↓reduceIte]
          have hki : |p.1 i| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 i
          have hkj : |p.1 j| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 j
          have hprod_le : |p.1 i * p.1 j| / ‖p.1‖ ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
            nlinarith [abs_nonneg (p.1 i), abs_nonneg (p.1 j)]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, ← sq]
            have hnn : 0 ≤ (p.1 i) ^ 2 / ‖p.1‖ ^ 2 := by positivity
            have hle1 : (p.1 i) ^ 2 / ‖p.1‖ ^ 2 ≤ 1 := by
              rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
              nlinarith [sq_abs (p.1 i), abs_nonneg (p.1 i)]
            rw [abs_of_nonneg (by linarith)]; linarith
          · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
              abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
            exact hprod_le
      exact mul_le_of_le_one_left (norm_nonneg _) hP1
    rw [integral_integral_swap hprod_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hint_k : ∀ j : Fin 3, IntegrableOn (fun k : Vec3 =>
        (Fourier.transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, x - y⟫_ℝ : ℂ)) *
          (f : Vec3 → Vec3C) y j) (Metric.ball (0 : Vec3) π) volume := fun j => by
      have hmP : Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := by
        unfold Fourier.transverseProjMat
        exact Measurable.ite (measurableSet_singleton 0) measurable_const
          (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
      refine (integrableOn_const (C := ‖(f : Vec3 → Vec3C) y j‖) (hs := measure_ball_lt_top.ne)).mono'
        (((Complex.continuous_ofReal.measurable.comp hmP).aestronglyMeasurable.mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).aestronglyMeasurable).mul aestronglyMeasurable_const)
        (Eventually.of_forall fun k => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (⟪k, x - y⟫_ℝ : ℂ) = (⟪k, x - y⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hk : k = 0
      · simp [Fourier.transverseProjMat, hk]
      · have hP1 : |Fourier.transverseProjMat k i j| ≤ 1 := by
          unfold Fourier.transverseProjMat; simp only [hk, ↓reduceIte]
          have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
          have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
          have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
            nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, ← sq]
            have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
            have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
              rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
              nlinarith [sq_abs (k i), abs_nonneg (k i)]
            rw [abs_of_nonneg (by linarith)]; linarith
          · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
              abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
            exact hprod_le
        exact mul_le_of_le_one_left (norm_nonneg _) hP1
    dsimp only
    rw [integral_finsetSum _ fun j _ => hint_k j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, ← mul_assoc]
    rfl
  -- Reassemble the 3 coordinates of `bandProjR3 (indicatorMulOp S hS f)`!
  have hcoord_proj : ∀ i : Fin 3,
      ((vec3CProjCLM i).compLp (bandProjR3 (indicatorMulOp S hS f)) : Lp ℂ 2 volume) =
        (physFourierₗᵢ 3).symm ((vec3CProjCLM i).compLp
          (momBandProjR3 (vec3PhysFourierₗᵢ (indicatorMulOp S hS f)))) := fun i => by
    have h1 := lpVec3CEquiv.apply_symm_apply ((WithLp.equiv 2 _).symm fun j =>
      (physFourierₗᵢ 3).symm ((vec3CProjCLM j).compLp
        (momBandProjR3 (vec3PhysFourierₗᵢ (indicatorMulOp S hS f)))))
    exact congrArg (fun z : WithLp 2 (Fin 3 → Lp ℂ 2 volume) => z.ofLp i) h1
  have hae_c : ∀ i : Fin 3,
      (fun x : Vec3 => ((bandProjR3 (indicatorMulOp S hS f) : Vec3 → Vec3C) x) i) =ᵐ[volume]
        fun x => ∫ y in S, ∑ j : Fin 3, transverseKernelInt (x - y) i j * (f : Vec3 → Vec3C) y j := fun i => by
    filter_upwards [(vec3CProjCLM i).coeFn_compLp (bandProjR3 (indicatorMulOp S hS f)),
      hinv_coord i] with x hx1 hx2
    rw [← hcoord_proj i] at hx2
    exact hx1.symm.trans hx2
  filter_upwards [hae_c 0, hae_c 1, hae_c 2] with x h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Symmetry & reality of `transverseKernelInt`: `star (K(z)_{ij}) = K(z)_{ij}` and `K(z)_{ji} = K(z)_{ij}`. -/
lemma transverseKernelInt_real (z : Vec3) (i j : Fin 3) :
    starRingEnd ℂ (transverseKernelInt z i j) = transverseKernelInt z i j := by
  by_cases hz : z = 0
  · subst hz; rw [transverseKernelInt_zero]; simp
  · rw [transverseKernelInt_eq_closedForm hz i j, Complex.conj_ofReal]

lemma transverseKernelInt_symm (z : Vec3) (i j : Fin 3) :
    transverseKernelInt z j i = transverseKernelInt z i j := by
  by_cases hz : z = 0
  · subst hz; rw [transverseKernelInt_zero, transverseKernelInt_zero]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [transverseKernelInt_eq_closedForm hz j i, transverseKernelInt_eq_closedForm hz i j]
    congr 1
    by_cases h : i = j
    · subst h; ring
    · simp only [h, Ne.symm h, ↓reduceIte]; ring

lemma transverseKernelInt_neg (z : Vec3) (i j : Fin 3) :
    transverseKernelInt (-z) i j = transverseKernelInt z i j := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.2 hz
    rw [transverseKernelInt_eq_closedForm hnz i j, transverseKernelInt_eq_closedForm hz i j]
    simp [norm_neg, PiLp.neg_apply]

/-- Continuous dependence of `transverseKernelInt z i j` on `z : Vec3`. -/
lemma continuous_transverseKernelInt (i j : Fin 3) :
    Continuous (fun z : Vec3 => transverseKernelInt z i j) := by
  unfold transverseKernelInt
  refine continuous_const.mul ?_
  have hmeas : ∀ z : Vec3, AEStronglyMeasurable (fun k : Vec3 =>
      (Fourier.transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))
      (volume.restrict (Metric.ball (0 : Vec3) π)) := fun z => by
    have hmP : Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := by
      unfold Fourier.transverseProjMat
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
    exact (Complex.continuous_ofReal.measurable.comp hmP).aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable
  refine continuous_of_dominated hmeas (bound := fun _ => (1 : ℝ))
    (fun z => Eventually.of_forall fun k => ?_)
    (integrableOn_const (hs := measure_ball_lt_top.ne))
    (Eventually.of_forall fun k =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (⟪k, z⟫_ℝ : ℂ) = (⟪k, z⟫_ℝ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hk : k = 0
  · simp [Fourier.transverseProjMat, hk]
  · unfold Fourier.transverseProjMat; simp only [hk, ↓reduceIte]
    have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
    have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
      nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]
      have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
      have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
        nlinarith [sq_abs (k i), abs_nonneg (k i)]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
        abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
      exact hprod_le

/-- Hilbert–Schmidt squared norm of `K(z)`: `‖K(z)‖_HS² = ∑_{i,j} ‖K_{ij}(z)‖²`. -/
def transverseKernelHSSq (z : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2

lemma transverseKernelHSSq_nonneg (z : Vec3) : 0 ≤ transverseKernelHSSq z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_transverseKernelHSSq : Continuous transverseKernelHSSq :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_transverseKernelInt i j).norm.pow 2

lemma transverseKernelHSSq_le (z : Vec3) :
    transverseKernelHSSq z ≤ 9 * (1 + ‖z‖)⁻¹ ^ 4 := by
  have h := transverseKernel_hs_le_three z
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  unfold transverseKernelHSSq at *
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  calc ∑ i : Fin 3, ∑ j : Fin 3, ‖transverseKernelInt z i j‖ ^ 2
      ≤ (3 * (1 + ‖z‖)⁻¹ ^ 2) ^ 2 := hsq
    _ = 9 * (1 + ‖z‖)⁻¹ ^ 4 := by ring

/-- **Hilbert–Schmidt norm of `1_A Π' 1_S`**: for any measurable `A ⊆ ℝ³` and finite-measure
measurable `S ⊆ ℝ³`, `‖1_A Π' 1_S‖_{HS}² = ∫_{x ∈ A} ∫_{y ∈ S} ‖K(x - y)‖_{HS}² dy dx`. -/
theorem tsum_norm_indicator_bandProjR3_indicator_sq
    {A S : Set Vec3} (hA : MeasurableSet A) (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    ∑' n : ι, ENNReal.ofReal (‖indicatorMulOp A hA (bandProjR3 (indicatorMulOp S hS (b n)))‖ ^ 2)
      = ∫⁻ x in A, ∫⁻ y in S, ENNReal.ofReal (transverseKernelHSSq (x - y)) := by
  -- For each `x : Vec3` and `i : Fin 3`, define the `L²(ℝ³; ℂ³)` test function `ψ_{x,i}(y) = 1_S(y) K(x - y)_{i, ·}`.
  have hmem_psi : ∀ (x : Vec3) (i : Fin 3),
      MemLp (fun y : Vec3 => S.indicator (fun y => WithLp.toLp 2 fun j : Fin 3 => transverseKernelInt (x - y) i j) y)
        2 volume := fun x i => by
    have hcont : Continuous (fun y : Vec3 => WithLp.toLp 2 fun j : Fin 3 => transverseKernelInt (x - y) i j) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp (continuous_pi fun j =>
        (continuous_transverseKernelInt i j).comp (continuous_const.sub continuous_id))
    have hbd : ∀ y : Vec3, ‖WithLp.toLp 2 fun j : Fin 3 => transverseKernelInt (x - y) i j‖ ≤ 3 := fun y => by
      have hsq : ‖WithLp.toLp 2 fun j : Fin 3 => transverseKernelInt (x - y) i j‖ ^ 2 ≤ 9 := by
        rw [norm_sq_vecC]
        calc ∑ j : Fin 3, ‖transverseKernelInt (x - y) i j‖ ^ 2
            ≤ transverseKernelHSSq (x - y) :=
              Finset.single_le_sum (f := fun r => ∑ j : Fin 3, ‖transverseKernelInt (x - y) r j‖ ^ 2)
                (fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ 9 * (1 + ‖x - y‖)⁻¹ ^ 4 := transverseKernelHSSq_le (x - y)
          _ ≤ 9 * 1 ^ 4 := by
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) (by norm_num)
              exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg (x - y)])
          _ = 9 := by norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 fun j : Fin 3 => transverseKernelInt (x - y) i j)]
    have hconst : MemLp (S.indicator fun _ : Vec3 => (3 : ℝ)) 2 volume := by
      rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
      have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
      exact memLp_const (3 : ℝ)
    refine hconst.mono' (hcont.aestronglyMeasurable.indicator hS) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy]
      exact (hbd y).trans_eq (by norm_num)
    · simp [hy]
  let psi : Vec3 → Fin 3 → Lp Vec3C 2 (volume : Measure Vec3) := fun x i => (hmem_psi x i).toLp _
  have hnorm_psi_sq : ∀ (x : Vec3) (i : Fin 3),
      ENNReal.ofReal (‖psi x i‖ ^ 2) =
        ∫⁻ y in S, ENNReal.ofReal (∑ j : Fin 3, ‖transverseKernelInt (x - y) i j‖ ^ 2) := fun x i => by
    rw [lp_norm_sq_eq_integral']
    have hae : (fun y : Vec3 => ‖(psi x i : Vec3 → Vec3C) y‖ ^ 2) =ᵐ[volume]
        S.indicator (fun y => ∑ j : Fin 3, ‖transverseKernelInt (x - y) i j‖ ^ 2) := by
      filter_upwards [(hmem_psi x i).coeFn_toLp] with y hy
      rw [hy]
      by_cases h : y ∈ S
      · simp [Set.indicator_of_mem h, norm_sq_vecC]
      · simp [Set.indicator_of_notMem h]
    have hint : IntegrableOn (fun y : Vec3 => ∑ j : Fin 3, ‖transverseKernelInt (x - y) i j‖ ^ 2) S volume := by
      have h1 : Integrable (fun y : Vec3 => ‖(psi x i : Vec3 → Vec3C) y‖ ^ 2) volume :=
        (Lp.memLp (psi x i)).norm.integrable_sq
      exact (integrable_indicator_iff hS).1 (h1.congr hae)
    rw [integral_congr_ae hae, integral_indicator hS,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hinner_eq : ∀ (f : Lp Vec3C 2 (volume : Measure Vec3)) (x : Vec3) (i : Fin 3),
      ⟪psi x i, f⟫_ℂ = ∫ y in S, ∑ j : Fin 3, transverseKernelInt (x - y) i j * (f : Vec3 → Vec3C) y j := by
    intro f x i
    rw [L2.inner_def]
    have hae : (fun y : Vec3 => ⟪(psi x i : Vec3 → Vec3C) y, (f : Vec3 → Vec3C) y⟫_ℂ) =ᵐ[volume]
        S.indicator (fun y => ∑ j : Fin 3, transverseKernelInt (x - y) i j * (f : Vec3 → Vec3C) y j) := by
      filter_upwards [(hmem_psi x i).coeFn_toLp] with y hy
      rw [hy]
      by_cases h : y ∈ S
      · simp only [Set.indicator_of_mem h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [transverseKernelInt_real, mul_comm]
      · simp [Set.indicator_of_notMem h]
    rw [integral_congr_ae hae, integral_indicator hS]
  have hnorm_f : ∀ f : Lp Vec3C 2 (volume : Measure Vec3),
      ENNReal.ofReal (‖indicatorMulOp A hA (bandProjR3 (indicatorMulOp S hS f))‖ ^ 2) =
        ∫⁻ x in A, ENNReal.ofReal (∑ i : Fin 3, ‖⟪psi x i, f⟫_ℂ‖ ^ 2) := fun f => by
    rw [lp_norm_sq_eq_integral']
    have hae : (fun x : Vec3 => ‖(indicatorMulOp A hA (bandProjR3 (indicatorMulOp S hS f)) : Vec3 → Vec3C) x‖ ^ 2)
        =ᵐ[volume] A.indicator (fun x => ∑ i : Fin 3, ‖⟪psi x i, f⟫_ℂ‖ ^ 2) := by
      filter_upwards [indicatorMulOp_coeFn_ae hA (bandProjR3 (indicatorMulOp S hS f)),
        bandProjR3_indicator_eq_kernel hS hS_fin f] with x h1 h2
      rw [h1]
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, h2, norm_sq_vecC]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hinner_eq f x i]
      · simp [Set.indicator_of_notMem hx]
    have hint : IntegrableOn (fun x : Vec3 => ∑ i : Fin 3, ‖⟪psi x i, f⟫_ℂ‖ ^ 2) A volume :=
      (integrable_indicator_iff hA).1 ((Lp.memLp _).norm.integrable_sq.congr hae)
    rw [integral_congr_ae hae, integral_indicator hA,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hmeas_n : ∀ n : ι, AEMeasurable (fun x : Vec3 => ENNReal.ofReal (∑ i : Fin 3, ‖⟪psi x i, b n⟫_ℂ‖ ^ 2))
      (volume.restrict A) := fun n => by
    have hae : (fun x : Vec3 => ∑ i : Fin 3, ‖⟪psi x i, b n⟫_ℂ‖ ^ 2) =ᵐ[volume.restrict A]
        fun x => ‖(bandProjR3 (indicatorMulOp S hS (b n)) : Vec3 → Vec3C) x‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (bandProjR3_indicator_eq_kernel hS hS_fin (b n))] with x hx
      rw [hx, norm_sq_vecC]
      refine Finset.sum_congr rfl fun i _ => by rw [hinner_eq (b n) x i]
    exact (((Lp.aestronglyMeasurable _).norm.pow 2).restrict.congr hae.symm).aemeasurable.ennreal_ofReal
  simp_rw [hnorm_f]
  rw [← lintegral_tsum hmeas_n]
  refine lintegral_congr fun x => ?_
  have hsum_i : ∀ n : ι, ENNReal.ofReal (∑ i : Fin 3, ‖⟪psi x i, b n⟫_ℂ‖ ^ 2) =
      ∑ i : Fin 3, ENNReal.ofReal (‖⟪psi x i, b n⟫_ℂ‖ ^ 2) := fun n =>
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp_rw [hsum_i, Fin.sum_univ_three, ENNReal.tsum_add]
  have hpar_i : ∀ i : Fin 3, (∑' n : ι, ENNReal.ofReal (‖⟪psi x i, b n⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (‖psi x i‖ ^ 2) := fun i => by
    rw [← parseval_ennreal b (psi x i)]
    exact tsum_congr fun n => by rw [norm_inner_symm]
  simp_rw [hpar_i, hnorm_psi_sq]
  have hm_row : ∀ i : Fin 3, Measurable (fun y : Vec3 =>
      ENNReal.ofReal (∑ j : Fin 3, ‖transverseKernelInt (x - y) i j‖ ^ 2)) := fun i =>
    (continuous_finsetSum _ fun j _ =>
      ((continuous_transverseKernelInt i j).comp (continuous_const.sub continuous_id)).norm.pow 2).measurable.ennreal_ofReal
  have hm01 : Measurable (fun y : Vec3 =>
      ENNReal.ofReal (∑ j : Fin 3, ‖transverseKernelInt (x - y) 0 j‖ ^ 2) +
        ENNReal.ofReal (∑ j : Fin 3, ‖transverseKernelInt (x - y) 1 j‖ ^ 2)) :=
    (hm_row 0).add (hm_row 1)
  rw [← lintegral_add_left (hm_row 0), ← lintegral_add_left hm01]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  unfold transverseKernelHSSq
  conv_rhs => rw [Fin.sum_univ_three]

end HilbertSchmidtTraces

/-! ### Section 2: Lemma 6.6 (`lem:gram`) — Parts (a), (b), (c) on `ℝ³` and `𝕋_L` -/

section Lemma6_6

/-- Reusable 1D radial tail integrability `9 (1 + r)⁻² ∈ L¹((δ, ∞))` for `δ ≥ 0`. -/
private lemma integrableOn_one_add_inv_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun r : ℝ => (9 : ℝ) * (1 + r)⁻¹ ^ 2) (Ioi δ) volume := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Ioi (1 + δ)) volume :=
    integrableOn_Ioi_rpow_of_lt (show -(2 : ℝ) < -1 by norm_num) (by linarith)
  have h2 : Integrable ((Ioi (1 + δ)).indicator fun u : ℝ => u ^ (-(2 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 h1
  have h3 := (h2.comp_add_right (1 : ℝ)).const_mul (9 : ℝ)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine h3.congr (Eventually.of_forall fun r => ?_)
  by_cases hr : δ < r
  · have h1r : 0 < 1 + r := by linarith
    have hr' : r + 1 ∈ Ioi (1 + δ) := by simp only [mem_Ioi]; linarith
    simp only [Set.indicator_of_mem hr', Set.indicator_of_mem (show r ∈ Ioi δ from hr)]
    rw [add_comm r 1, Real.rpow_neg h1r.le, inv_pow]; norm_cast
  · have hr' : r + 1 ∉ Ioi (1 + δ) := by simp only [mem_Ioi]; linarith
    simp only [Set.indicator_of_notMem hr', Set.indicator_of_notMem (show r ∉ Ioi δ from hr), mul_zero]

/-- Reusable radial integrability `r² · 9 (1 + r)⁻⁴ ∈ L¹((0, ∞))` and `9 (1 + ‖z‖)⁻⁴ ∈ L¹(ℝ³)`. -/
private lemma integrableOn_rad_nine_inv_pow_four :
    IntegrableOn (fun r : ℝ => r ^ 2 * ((9 : ℝ) * (1 + r)⁻¹ ^ 4)) (Ioi 0) volume := by
  refine (integrableOn_one_add_inv_sq le_rfl).mono'
    ((continuous_pow 2).measurable.mul (measurable_const.mul
      ((measurable_const.add measurable_id).inv.pow_const 4))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [mem_Ioi] at hr
  rw [Real.norm_of_nonneg (by positivity)]
  have h1r : 0 < 1 + r := by linarith
  have hr_le : r ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
  calc r ^ 2 * (9 * (1 + r)⁻¹ ^ 4) = 9 * (r ^ 2 * (1 + r)⁻¹ ^ 4) := by ring
    _ ≤ 9 * ((1 + r) ^ 2 * (1 + r)⁻¹ ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le (by positivity)) (by norm_num)
    _ = 9 * (1 + r)⁻¹ ^ 2 := by field_simp [h1r.ne']

private lemma integrable_nine_inv_pow_four :
    Integrable (fun z : Vec3 => (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4) volume := by
  have hf_rad : Integrable (fun r : ℝ => r ^ (Module.finrank ℝ Vec3 - 1) • ((9 : ℝ) * (1 + r)⁻¹ ^ 4))
      (volume.restrict (Ioi 0)) := by
    rw [finrank_euclideanSpace_fin]
    exact integrableOn_rad_nine_inv_pow_four
  exact (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure Vec3))
    (f := fun r => (9 : ℝ) * (1 + r)⁻¹ ^ 4)).2 hf_rad

/-- 3D product integral on `openOriginCube s = (0, s)³` for real coordinate functions. -/
private lemma setIntegral_openOriginCube_prod_real {s : ℝ} (hs : 0 ≤ s) (g : Fin 3 → ℝ → ℝ) :
    ∫ x in openOriginCube s, ∏ i : Fin 3, g i (x i) = ∏ i : Fin 3, ∫ t in (0 : ℝ)..s, g i t := by
  have heq : ∫ x in openOriginCube s, ∏ i : Fin 3, g i (x i) =
      ∫ y in Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s), ∏ i : Fin 3, g i (y i) := by
    have hpre : openOriginCube s = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s) := openBox_eq_preimage_pi _ _
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) =
      fun y => ∏ i : Fin 3, (Ioo (0 : ℝ) s).indicator (g i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]

/-- 3D product integral on `openOriginCube s = (0, s)³` for complex coordinate functions. -/
private lemma setIntegral_openOriginCube_prod_complex {s : ℝ} (hs : 0 ≤ s) (g : Fin 3 → ℝ → ℂ) :
    ∫ x in openOriginCube s, ∏ i : Fin 3, g i (x i) = ∏ i : Fin 3, ∫ t in (0 : ℝ)..s, g i t := by
  have heq : ∫ x in openOriginCube s, ∏ i : Fin 3, g i (x i) =
      ∫ y in Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s), ∏ i : Fin 3, g i (y i) := by
    have hpre : openOriginCube s = (vecMeasurableEquivPi 3) ⁻¹'
        Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s) := openBox_eq_preimage_pi _ _
    rw [hpre]
    exact (measurePreserving_vecMeasurableEquivPi 3).setIntegral_preimage_emb
      (vecMeasurableEquivPi 3).measurableEmbedding (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) _
  rw [heq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)).indicator
        (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i)) =
      fun y => ∏ i : Fin 3, (Ioo (0 : ℝ) s).indicator (g i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) s)
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, not_forall] at hy
      rcases hy with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]

/-- Exact equality between `Fourier.transverseProjMat` and `PaperI.transverseProjMat`. -/
private lemma fourier_transverseProjMat_eq (k : Vec3) (i j : Fin 3) :
    Fourier.transverseProjMat k i j = transverseProjMat k i j := by
  by_cases hk : k = 0
  · subst hk; simp [Fourier.transverseProjMat, transverseProjMat]
  · simp [Fourier.transverseProjMat, transverseProjMat, hk, Matrix.one_apply]

/-- Hilbert–Schmidt squared norm of `transverseProjMat k` is `2` for `k ≠ 0`. -/
private lemma transverseProjMat_hs_sq {k : Vec3} (hk : k ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, (transverseProjMat k i j) ^ 2 = 2 := by
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, (transverseProjMat k i j) ^ 2 = (transverseProjMat k).trace := by
    have hidem := transverseProjMat_mul_self k
    conv_rhs => rw [← hidem]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq, transverseProjMat_symm k j i]
  rw [hsum, transverseProjMat_trace hk]

/-- Nonnegativity of `Tr(P_⊥(k) P_⊥(k')) = ∑_{i,j} P_⊥(k)_{ij} P_⊥(k')_{ij}`. -/
private lemma transverseProjMat_trace_prod_nonneg (k k' : Vec3) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, transverseProjMat k i j * transverseProjMat k' i j := by
  have htr1 : ∑ i : Fin 3, ∑ j : Fin 3, transverseProjMat k i j * transverseProjMat k' i j =
      (transverseProjMat k * transverseProjMat k').trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [transverseProjMat_symm k' j i]
  have htr2 : ∑ i : Fin 3, ∑ j : Fin 3, ((transverseProjMat k * transverseProjMat k') i j) ^ 2 =
      ((transverseProjMat k * transverseProjMat k') * (transverseProjMat k * transverseProjMat k')ᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  have heq : ∑ i : Fin 3, ∑ j : Fin 3, transverseProjMat k i j * transverseProjMat k' i j =
      ∑ i : Fin 3, ∑ j : Fin 3, ((transverseProjMat k * transverseProjMat k') i j) ^ 2 := by
    rw [htr1, htr2, Matrix.conjTranspose_mul, (transverseProjMat_isHermitian k).eq,
      (transverseProjMat_isHermitian k').eq, Matrix.mul_assoc, ← Matrix.mul_assoc (transverseProjMat k'),
      transverseProjMat_mul_self k', ← Matrix.mul_assoc (transverseProjMat k),
      Matrix.trace_mul_cycle (transverseProjMat k) (transverseProjMat k') (transverseProjMat k),
      transverseProjMat_mul_self k]
  rw [heq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Any continuous function on `ℝ³` is integrable on any open cube `openCube c s`. -/
private lemma integrableOn_openCube_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec3 → E} (hf : Continuous f) (c : Vec3) (s : ℝ) :
    IntegrableOn f (openCube c s) volume :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_closedBox (fun i => c i - s / 2) (fun i => c i + s / 2))).mono_set
    (openBox_subset_closedBox _ _)

/-- Cube operator `B_Q = Π' 1_Q Π'` on `L²(ℝ³; ℂ³)` for an open cube `Q = openCube c s`. -/
def cubeBandOpR3 (c : Vec3) (s : ℝ) :
    Lp Vec3C 2 (volume : Measure Vec3) →L[ℂ] Lp Vec3C 2 (volume : Measure Vec3) :=
  bandProjR3.comp ((indicatorMulOp (openCube c s) (measurableSet_openCube c s)).comp bandProjR3)

/-- Boundary leakage `L_Q = ∫_Q ∫_{Q^c} ‖K(x - y)‖_{HS}² dx dy` on `ℝ³` (Lemma 6.6). -/
def cubeLeakageR3 (c : Vec3) (s : ℝ) : ℝ :=
  ∫ y in openCube c s, ∫ x in (openCube c s)ᶜ, transverseKernelHSSq (x - y)

/-- **Lemma 6.6(c) (`lem:gram`(c))**:
for every cube `Q = openCube c s` (`s > 0`) in `ℝ³`,
`L_Q ≤ 216 π s² log(1 + s / 2) ≤ 72 π C_K² s² log(1 + s / 2)` (with `C_K = 3`). -/
theorem paperI_lemma_6_6_c (c : Vec3) {s : ℝ} (hs : 0 < s) :
    cubeLeakageR3 c s ≤ 216 * π * s ^ 2 * Real.log (1 + s / 2) ∧
    216 * π * s ^ 2 * Real.log (1 + s / 2) ≤ 72 * π * (3 : ℝ) ^ 2 * s ^ 2 * Real.log (1 + s / 2) := by
  have hpi := pi_pos
  have hlog_nn : 0 ≤ Real.log (1 + s / 2) := Real.log_nonneg (by linarith)
  suffices hmain : cubeLeakageR3 c s ≤ 216 * π * s ^ 2 * Real.log (1 + s / 2) by
    refine ⟨hmain, ?_⟩
    have hfac : 72 * π * (3 : ℝ) ^ 2 * s ^ 2 * Real.log (1 + s / 2) =
        3 * (216 * π * s ^ 2 * Real.log (1 + s / 2)) := by ring
    rw [hfac]
    have hnn : 0 ≤ 216 * π * s ^ 2 * Real.log (1 + s / 2) := by positivity
    linarith
  -- Radial tail integral bound: `∫_{‖z‖ ≥ δ} 9 (1 + ‖z‖)⁻⁴ dz ≤ 36 π / (1 + δ)` for `δ ≥ 0`.
  have htail : ∀ {δ : ℝ}, 0 ≤ δ →
      IntegrableOn (fun z : Vec3 => (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4) {z : Vec3 | δ ≤ ‖z‖} volume ∧
      ∫ z in {z : Vec3 | δ ≤ ‖z‖}, (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4 ≤ 36 * π / (1 + δ) := by
    intro δ hδ
    have hrad_int := integrableOn_rad_nine_inv_pow_four
    have hfull_int : Integrable (fun z : Vec3 => if δ ≤ ‖z‖ then (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4 else 0) volume := by
      have hf_rad : Integrable (fun r : ℝ => r ^ (Module.finrank ℝ Vec3 - 1) •
          (if δ ≤ r then (9 : ℝ) * (1 + r)⁻¹ ^ 4 else 0)) (volume.restrict (Ioi 0)) := by
        rw [finrank_euclideanSpace_fin]
        simp only [Nat.reduceSub, smul_eq_mul]
        refine hrad_int.mono'
          ((continuous_pow 2).measurable.mul (Measurable.ite (measurableSet_le measurable_const measurable_id)
            (measurable_const.mul ((measurable_const.add measurable_id).inv.pow_const 4)) measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun r => ?_)
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [mul_zero, norm_zero]; positivity
      exact (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure Vec3))
        (f := fun r => if δ ≤ r then (9 : ℝ) * (1 + r)⁻¹ ^ 4 else 0)).2 hf_rad
    have hset_m : MeasurableSet {z : Vec3 | δ ≤ ‖z‖} := measurableSet_le measurable_const continuous_norm.measurable
    have hint_on : IntegrableOn (fun z : Vec3 => (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4) {z : Vec3 | δ ≤ ‖z‖} volume := by
      rw [← integrable_indicator_iff hset_m]
      exact hfull_int.congr (Eventually.of_forall fun z => by by_cases h : δ ≤ ‖z‖ <;> simp [Set.indicator, h])
    refine ⟨hint_on, ?_⟩
    rw [← integral_indicator hset_m]
    have hrew : {z : Vec3 | δ ≤ ‖z‖}.indicator (fun z : Vec3 => (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4) =
        fun z => if δ ≤ ‖z‖ then (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4 else 0 := by
      funext z; by_cases h : δ ≤ ‖z‖ <;> simp [Set.indicator, h]
    rw [hrew, MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Vec3))
      (f := fun r => if δ ≤ r then (9 : ℝ) * (1 + r)⁻¹ ^ 4 else 0), finrank_euclideanSpace_fin]
    have hvol1 : (volume : Measure Vec3).real (Metric.ball (0 : Vec3) 1) = 4 * π / 3 := by
      rw [Measure.real, volume_ball_vec3 zero_le_one, one_pow, mul_one, ENNReal.toReal_ofReal (by positivity)]
    rw [hvol1]
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
    have hdom_tail := integrableOn_one_add_inv_sq hδ
    have hval_tail : ∫ r in Ioi δ, (9 : ℝ) * (1 + r)⁻¹ ^ 2 = 9 / (1 + δ) := by
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := fun r : ℝ => -(9 : ℝ) * (1 + r)⁻¹)
        (f' := fun r : ℝ => (9 : ℝ) * (1 + r)⁻¹ ^ 2) (a := δ) (m := 0)
        (fun r hr => by
          simp only [mem_Ici] at hr
          have h1r : 1 + r ≠ 0 := by linarith
          have hd : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-(0 + 1) / (1 + r) ^ 2) r :=
            ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id' r)).inv h1r
          refine (hd.const_mul (-9 : ℝ)).congr_deriv ?_
          field_simp [h1r]; ring)
        hdom_tail
        (by
          have h1 : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
            tendsto_atTop_add_const_left atTop 1 tendsto_id
          simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (-9 : ℝ))
      rw [hftc]; ring
    have hrad_le : ∫ r in Ioi (0 : ℝ), r ^ 2 * (if δ ≤ r then (9 : ℝ) * (1 + r)⁻¹ ^ 4 else 0) ≤
        9 / (1 + δ) := by
      have hsub : Ioi δ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hδ
      have hind_eq : (fun r : ℝ => r ^ 2 * (if δ ≤ r then (9 : ℝ) * (1 + r)⁻¹ ^ 4 else 0)) =ᵐ[volume.restrict (Ioi 0)]
          (Ioi δ).indicator (fun r => r ^ 2 * ((9 : ℝ) * (1 + r)⁻¹ ^ 4)) := by
        have hne : ∀ᵐ r : ℝ ∂volume, r ≠ δ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hne] with r hr
        by_cases h : δ < r
        · simp [Set.indicator_of_mem (show r ∈ Ioi δ from h), h.le]
        · push Not at h
          have hlt : ¬ δ ≤ r := not_le.2 (lt_of_le_of_ne h hr)
          simp [Set.indicator_of_notMem (show r ∉ Ioi δ by simp [not_lt.2 h]), hlt]
      rw [integral_congr_ae hind_eq, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 hsub, ← hval_tail]
      refine setIntegral_mono_on (hrad_int.mono_set hsub) hdom_tail measurableSet_Ioi fun r hr => ?_
      simp only [mem_Ioi] at hr
      have hr0 : 0 < r := lt_of_le_of_lt hδ hr
      have h1r : 0 < 1 + r := by linarith
      have hr_le : r ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ hr0.le (by linarith) 2
      calc r ^ 2 * (9 * (1 + r)⁻¹ ^ 4) = 9 * (r ^ 2 * (1 + r)⁻¹ ^ 4) := by ring
        _ ≤ 9 * ((1 + r) ^ 2 * (1 + r)⁻¹ ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le (by positivity)) (by norm_num)
        _ = 9 * (1 + r)⁻¹ ^ 2 := by field_simp [h1r.ne']
    calc ((3 : ℕ) : ℝ) * ((4 * π / 3) * ∫ r in Ioi (0 : ℝ), r ^ 2 * (if δ ≤ r then (9 : ℝ) * (1 + r)⁻¹ ^ 4 else 0))
        ≤ ((3 : ℕ) : ℝ) * ((4 * π / 3) * (9 / (1 + δ))) := by
          gcongr
      _ = 36 * π / (1 + δ) := by norm_num; ring
  -- Shift `openCube c s` to `openOriginCube s = (0, s)³` via `y ↦ y + a₀`!
  let a₀ : Vec3 := WithLp.toLp 2 fun i => c i - s / 2
  have hshift_eq : cubeLeakageR3 c s =
      ∫ y in openOriginCube s, ∫ x in (openOriginCube s)ᶜ, transverseKernelHSSq (x - y) := by
    unfold cubeLeakageR3
    have hcube_eq : openCube c s = (fun u : Vec3 => u + a₀) '' openOriginCube s := by
      ext y; simp only [openCube, openCubeD, openOriginCube, openOriginCubeD, openBox, mem_image,
        mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨y - a₀, fun i => ?_, sub_add_cancel y a₀⟩
        have hi := hy i
        simp only [PiLp.sub_apply, a₀, mem_Ioo] at hi ⊢
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · rintro ⟨u, hu, rfl⟩ i
        have hi := hu i
        simp only [PiLp.add_apply, a₀, mem_Ioo] at hi ⊢
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hpre_y : (fun u : Vec3 => u + a₀) ⁻¹' openCube c s = openOriginCube s := by
      rw [hcube_eq]; exact Set.preimage_image_eq _ (add_left_injective a₀)
    have hpre_compl : (fun u : Vec3 => u + a₀) ⁻¹' (openCube c s)ᶜ = (openOriginCube s)ᶜ := by
      rw [Set.preimage_compl, hpre_y]
    have hmp := measurePreserving_add_right (volume : Measure Vec3) a₀
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a₀), hpre_y]
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y _ => ?_
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a₀), hpre_compl]
    refine setIntegral_congr_fun (measurableSet_openBox _ _).compl fun x _ => ?_
    congr 1; abel
  rw [hshift_eq]
  -- Pointwise inner integral bound on `y ∈ (0, s)³`:
  let δ : Vec3 → ℝ := fun y => min (min (y 0) (s - y 0)) (min (min (y 1) (s - y 1)) (min (y 2) (s - y 2)))
  have hinner_le : ∀ y ∈ openOriginCube s,
      ∫ x in (openOriginCube s)ᶜ, transverseKernelHSSq (x - y) ≤
        36 * π * ∑ i : Fin 3, (1 + min (y i) (s - y i))⁻¹ := by
    intro y hy
    have hδ_pos : 0 < δ y := by
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
      simp only [δ, lt_min_iff]; exact ⟨⟨h0.1, by linarith [h0.2]⟩, ⟨h1.1, by linarith [h1.2]⟩,
        ⟨h2.1, by linarith [h2.2]⟩⟩
    have hsub : (openOriginCube s)ᶜ ⊆ {x : Vec3 | δ y ≤ ‖x - y‖} := by
      intro x hx
      simp only [mem_ofPred_eq]
      by_contra hlt; push Not at hlt
      apply hx
      intro i
      have hcoord : |x i - y i| < δ y :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i) hlt
      have hδ_i : δ y ≤ min (y i) (s - y i) := by
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      have h1 := le_trans hδ_i (min_le_left _ _)
      have h2 := le_trans hδ_i (min_le_right _ _)
      rw [abs_lt] at hcoord
      exact ⟨by linarith, by linarith⟩
    have hshift_x : ∫ x in {x : Vec3 | δ y ≤ ‖x - y‖}, (9 : ℝ) * (1 + ‖x - y‖)⁻¹ ^ 4 =
        ∫ z in {z : Vec3 | δ y ≤ ‖z‖}, (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4 := by
      have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
      exact hmp.setIntegral_preimage_emb (measurableEmbedding_subRight y)
        (fun z : Vec3 => (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4) {z : Vec3 | δ y ≤ ‖z‖}
    obtain ⟨htail_int, htail_le⟩ := htail hδ_pos.le
    have hmaj_x : IntegrableOn (fun x : Vec3 => (9 : ℝ) * (1 + ‖x - y‖)⁻¹ ^ 4) {x : Vec3 | δ y ≤ ‖x - y‖} volume :=
      (integrable_nine_inv_pow_four.comp_sub_right y).integrableOn
    have hker_int : IntegrableOn (fun x : Vec3 => transverseKernelHSSq (x - y)) (openOriginCube s)ᶜ volume := by
      refine (hmaj_x.mono_set hsub).mono'
        (continuous_transverseKernelHSSq.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (transverseKernelHSSq_nonneg _)]
      exact transverseKernelHSSq_le (x - y)
    have hinv_le : (1 + δ y)⁻¹ ≤ ∑ i : Fin 3, (1 + min (y i) (s - y i))⁻¹ := by
      have hnn : ∀ i : Fin 3, 0 ≤ (1 + min (y i) (s - y i))⁻¹ := fun i => by
        have hi := hy i
        have : 0 ≤ min (y i) (s - y i) := le_min hi.1.le (by linarith [hi.2])
        positivity
      rw [Fin.sum_univ_three]
      rcases min_cases (min (y 0) (s - y 0)) (min (min (y 1) (s - y 1)) (min (y 2) (s - y 2))) with ⟨h, _⟩ | ⟨h, _⟩
      · simp only [δ, h]; linarith [hnn 1, hnn 2]
      · rcases min_cases (min (y 1) (s - y 1)) (min (y 2) (s - y 2)) with ⟨h', _⟩ | ⟨h', _⟩
        · simp only [δ, h, h']; linarith [hnn 0, hnn 2]
        · simp only [δ, h, h']; linarith [hnn 0, hnn 1]
    calc ∫ x in (openOriginCube s)ᶜ, transverseKernelHSSq (x - y)
        ≤ ∫ x in (openOriginCube s)ᶜ, (9 : ℝ) * (1 + ‖x - y‖)⁻¹ ^ 4 :=
          setIntegral_mono_on hker_int (hmaj_x.mono_set hsub) (measurableSet_openBox _ _).compl
            fun x _ => transverseKernelHSSq_le (x - y)
      _ ≤ ∫ x in {x : Vec3 | δ y ≤ ‖x - y‖}, (9 : ℝ) * (1 + ‖x - y‖)⁻¹ ^ 4 :=
          setIntegral_mono_set hmaj_x (Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
      _ = ∫ z in {z : Vec3 | δ y ≤ ‖z‖}, (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4 := hshift_x
      _ ≤ 36 * π / (1 + δ y) := htail_le
      _ = 36 * π * (1 + δ y)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 36 * π * ∑ i : Fin 3, (1 + min (y i) (s - y i))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  -- Integrate the separable RHS over `y ∈ (0, s)³`: each coordinate gives `2 s² log(1 + s / 2)`!
  have hcoord_int : ∀ i : Fin 3,
      IntegrableOn (fun y : Vec3 => (1 + min (y i) (s - y i))⁻¹) (openOriginCube s) volume := fun i => by
    have hcont : ContinuousOn (fun y : Vec3 => (1 + min (y i) (s - y i))⁻¹)
        (closedBox (fun _ => 0) (fun _ => s)) := by
      refine ContinuousOn.inv₀ (continuousOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.min
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).continuousOn) fun y hy => ?_
      have hi := hy i
      have : 0 ≤ min (y i) (s - y i) := le_min hi.1 (by linarith [hi.2])
      linarith
    exact (hcont.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  have hrhs_int : IntegrableOn (fun y : Vec3 => 36 * π * ∑ i : Fin 3, (1 + min (y i) (s - y i))⁻¹)
      (openOriginCube s) volume :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ => hcoord_int i) _
  have hlhs_int : IntegrableOn (fun y : Vec3 => ∫ x in (openOriginCube s)ᶜ, transverseKernelHSSq (x - y))
      (openOriginCube s) volume := by
    have hm_unc : StronglyMeasurable (Function.uncurry fun y x : Vec3 => transverseKernelHSSq (x - y)) :=
      (continuous_transverseKernelHSSq.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
    have hm : Measurable (fun y : Vec3 => ∫ x in (openOriginCube s)ᶜ, transverseKernelHSSq (x - y)) :=
      hm_unc.integral_prod_right.measurable
    refine hrhs_int.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => transverseKernelHSSq_nonneg _)]
    exact hinner_le y hy
  have h1d : ∫ t in (0 : ℝ)..s, (1 + min t (s - t))⁻¹ = 2 * Real.log (1 + s / 2) := by
    have hcont : ContinuousOn (fun t : ℝ => (1 + min t (s - t))⁻¹) (Icc 0 s) := by
      refine ContinuousOn.inv₀ (continuousOn_const.add
        (continuous_id.min (continuous_const.sub continuous_id)).continuousOn) fun t ht => ?_
      have : 0 ≤ min t (s - t) := le_min ht.1 (by linarith [ht.2])
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Icc_subset_Icc_right (by linarith : s / 2 ≤ s))).intervalIntegrable_of_Icc (by linarith))
      ((hcont.mono (Icc_subset_Icc_left (by linarith : 0 ≤ s / 2))).intervalIntegrable_of_Icc (by linarith))]
    have hleft : ∫ t in (0 : ℝ)..(s / 2), (1 + min t (s - t))⁻¹ = Real.log (1 + s / 2) := by
      have hcongr : ∫ t in (0 : ℝ)..(s / 2), (1 + min t (s - t))⁻¹ = ∫ t in (0 : ℝ)..(s / 2), (1 + t)⁻¹ :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ s / 2)] at ht
          rw [min_eq_left (by linarith [ht.2])]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Real.log (1 + t)) (f' := fun t : ℝ => (1 + t)⁻¹)
        (fun t ht => by
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ s / 2)] at ht
          have h1t : 1 + t ≠ 0 := by linarith [ht.1]
          simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).log h1t)
        (((continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
          change 1 + t ≠ 0; linarith [ht.1]).intervalIntegrable_of_Icc (by linarith))
      rw [hftc, add_zero, Real.log_one, sub_zero]
    have hright : ∫ t in (s / 2)..s, (1 + min t (s - t))⁻¹ = Real.log (1 + s / 2) := by
      have hcongr : ∫ t in (s / 2)..s, (1 + min t (s - t))⁻¹ = ∫ t in (s / 2)..s, (1 + (s - t))⁻¹ :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (by linarith : s / 2 ≤ s)] at ht
          rw [min_eq_right (by linarith [ht.1])]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Real.log (1 + (s - t))) (f' := fun t : ℝ => (1 + (s - t))⁻¹)
        (fun t ht => by
          rw [uIcc_of_le (by linarith : s / 2 ≤ s)] at ht
          have h1t : 1 + (s - t) ≠ 0 := by linarith [ht.2]
          have hd : HasDerivAt (fun y : ℝ => Real.log (1 + (s - y))) ((0 + (0 - 1)) / (1 + (s - t))) t :=
            ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_const t s).sub (hasDerivAt_id' t))).log h1t
          refine hd.neg.congr_deriv ?_; ring)
        (((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).inv₀ fun t ht => by
          change 1 + (s - t) ≠ 0; linarith [ht.2]).intervalIntegrable_of_Icc (by linarith))
      rw [hftc, sub_self, add_zero, Real.log_one, neg_zero, zero_sub, neg_neg,
        show s - s / 2 = s / 2 by ring]
    rw [hleft, hright]; ring
  have hcoord_cube : ∀ i : Fin 3,
      ∫ y in openOriginCube s, (1 + min (y i) (s - y i))⁻¹ = 2 * s ^ 2 * Real.log (1 + s / 2) := fun i => by
    let g : Fin 3 → ℝ → ℝ := fun j t => if j = i then (1 + min t (s - t))⁻¹ else 1
    have hprod : (fun y : Vec3 => (1 + min (y i) (s - y i))⁻¹) = fun y => ∏ j : Fin 3, g j (y j) := by
      funext y; simp [g, Finset.prod_ite_eq']
    rw [hprod, setIntegral_openOriginCube_prod_real hs.le g]
    have h1 : ∫ t in (0 : ℝ)..s, (1 : ℝ) = s := by simp
    fin_cases i <;> simp [g, Fin.prod_univ_three, h1, h1d] <;> ring
  calc ∫ y in openOriginCube s, ∫ x in (openOriginCube s)ᶜ, transverseKernelHSSq (x - y)
      ≤ ∫ y in openOriginCube s, 36 * π * ∑ i : Fin 3, (1 + min (y i) (s - y i))⁻¹ :=
        setIntegral_mono_on hlhs_int hrhs_int (measurableSet_openBox _ _) hinner_le
    _ = 36 * π * ∑ i : Fin 3, ∫ y in openOriginCube s, (1 + min (y i) (s - y i))⁻¹ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hcoord_int i]
    _ = 36 * π * (3 * (2 * s ^ 2 * Real.log (1 + s / 2))) := by
        simp_rw [hcoord_cube, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    _ = 216 * π * s ^ 2 * Real.log (1 + s / 2) := by ring

/-- Abstract projection trace identity: for orthogonal projections `P`, `Q`, `Qc = 1 - Q` on a
Hilbert space `H` with `Tr(P Q P) < ∞`, `Tr(B - B²) = ∑_n ‖Qc P Q (b n)‖²` where `B = P Q P`. -/
private lemma opTrace_sub_sq_eq_compl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (b : HilbertBasis ι ℂ H)
    (P Q Qc : H →L[ℂ] H)
    (hPadj : P.adjoint = P) (hPid : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    (hQadj : Q.adjoint = Q) (hQid : Q.comp Q = Q)
    (hQsum : Q + Qc = 1) (hQorth : ∀ v : H, ⟪Qc v, Q v⟫_ℂ = 0)
    (htr_ne_top : opTrace b (P.comp (Q.comp P)) ≠ ⊤) :
    let B := P.comp (Q.comp P)
    opTrace b (B - B.comp B) = ∑' n : ι, ENNReal.ofReal (‖Qc (P (Q (b n)))‖ ^ 2) := by
  intro B
  have hBadj : B.adjoint = B := by
    simp only [B, ContinuousLinearMap.adjoint_comp, hPadj, hQadj, ContinuousLinearMap.comp_assoc]
  have hBQ_eq : B = (P.comp Q).comp (P.comp Q).adjoint := by
    ext1 v
    simp only [B, ContinuousLinearMap.adjoint_comp, hPadj, hQadj, ContinuousLinearMap.comp_apply]
    have hidem := congrArg (fun T => T (P v)) hQid
    simpa only [ContinuousLinearMap.comp_apply] using congrArg P hidem.symm
  have hre_B : ∀ i : ι, (⟪b i, B (b i)⟫_ℂ).re = ‖Q (P (b i))‖ ^ 2 := fun i => by
    have h1 : ⟪b i, B (b i)⟫_ℂ = ⟪Q (P (b i)), Q (P (b i))⟫_ℂ := by
      simp only [B, ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left P, hPadj]
      have h2 := ContinuousLinearMap.adjoint_inner_right Q (P (b i)) (Q (P (b i)))
      rw [hQadj] at h2
      rw [← h2]
      have hidem := congrArg (fun T => T (P (b i))) hQid
      simp only [ContinuousLinearMap.comp_apply] at hidem
      rw [hidem]
    rw [h1]
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (Q (P (b i)))
  have hre_B2 : ∀ i : ι, (⟪b i, (B.comp B) (b i)⟫_ℂ).re = ‖B (b i)‖ ^ 2 := fun i => by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left B, hBadj]
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (B (b i))
  have hB_pos : ∀ i : ι, 0 ≤ (⟪b i, (B - B.comp B) (b i)⟫_ℂ).re := fun i => by
    have hle : ‖B (b i)‖ ≤ ‖Q (P (b i))‖ := by
      simp only [B, ContinuousLinearMap.comp_apply]
      calc ‖P (Q (P (b i)))‖ ≤ ‖P‖ * ‖Q (P (b i))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖Q (P (b i))‖ := mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)
        _ = ‖Q (P (b i))‖ := one_mul _
    rw [sub_apply, inner_sub_right, Complex.sub_re, hre_B i, hre_B2 i]
    nlinarith [norm_nonneg (B (b i)), norm_nonneg (Q (P (b i)))]
  have hadd_trace : opTrace b (B - B.comp B) + opTrace b (B.comp B) = opTrace b B := by
    unfold opTrace
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun i => ?_
    have h2 : 0 ≤ (⟪b i, (B.comp B) (b i)⟫_ℂ).re := by rw [hre_B2 i]; positivity
    rw [← ENNReal.ofReal_add (hB_pos i) h2]
    congr 1
    rw [sub_apply, inner_sub_right, Complex.sub_re, sub_add_cancel]
  have hB2_eq : opTrace b (B.comp B) = ∑' n : ι, ENNReal.ofReal (‖Q (P (Q (b n)))‖ ^ 2) := by
    let S : H →L[ℂ] H := Q.comp P
    have hSS1 : S.adjoint.comp S = B := by
      ext1 v
      simp only [S, B, ContinuousLinearMap.adjoint_comp, hPadj, hQadj, ContinuousLinearMap.comp_apply]
      have hidem := congrArg (fun T => T (P v)) hQid
      simp only [ContinuousLinearMap.comp_apply] at hidem
      rw [hidem]
    have hSS2 : S.comp S.adjoint = Q.comp (P.comp Q) := by
      ext1 v
      simp only [S, ContinuousLinearMap.adjoint_comp, hPadj, hQadj, ContinuousLinearMap.comp_apply]
      have hidem := congrArg (fun T => T (Q v)) hPid
      simp only [ContinuousLinearMap.comp_apply] at hidem
      rw [hidem]
    rw [← hSS1, opTrace_sq_adjoint_mul_self_eq b b S, hSS2]
    have hadj : (Q.comp (P.comp Q)).adjoint = Q.comp (P.comp Q) := by
      simp only [ContinuousLinearMap.adjoint_comp, hPadj, hQadj, ContinuousLinearMap.comp_assoc]
    have hrew : (Q.comp (P.comp Q)).comp (Q.comp (P.comp Q)) =
        (Q.comp (P.comp Q)).adjoint.comp (Q.comp (P.comp Q)) := by rw [hadj]
    rw [hrew]
    exact opTrace_adjoint_comp_eq_tsum_norm_sq b (Q.comp (P.comp Q))
  have hpyth : (∑' n : ι, ENNReal.ofReal (‖Qc (P (Q (b n)))‖ ^ 2)) +
      (∑' n : ι, ENNReal.ofReal (‖Q (P (Q (b n)))‖ ^ 2)) = opTrace b B := by
    rw [hBQ_eq, ← opTrace_adjoint_mul_self_eq b b (P.comp Q),
      opTrace_adjoint_comp_eq_tsum_norm_sq, ← ENNReal.tsum_add]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    let v := P (Q (b n))
    have hsum : Q v + Qc v = v := by
      have h := congrArg (fun T => T v) hQsum
      simpa only [add_apply, one_apply_eq_self] using h
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Qc v) (Q v) (hQorth v)
    rw [add_comm (Qc v) (Q v), hsum] at hadd
    simp only [← sq, ContinuousLinearMap.comp_apply] at hadd ⊢
    linarith
  have hB2_ne_top : opTrace b (B.comp B) ≠ ⊤ := by
    have hle : opTrace b (B.comp B) ≤ opTrace b B :=
      le_self_add.trans_eq (by rw [add_comm]; exact hadd_trace)
    exact ne_top_of_le_ne_top htr_ne_top hle
  rw [← hB2_eq] at hpyth
  exact (ENNReal.add_left_inj hB2_ne_top).1 (hadd_trace.trans hpyth.symm)

/-- **Lemma 6.6(a) (`lem:gram`(a)) on `ℝ³`**:
for every cube `Q = openCube c s` (`s > 0`) and every countable Hilbert basis `b` of `L²(ℝ³; ℂ³)`:
1. `Tr(B_Q) = (π / 3) s³`,
2. `Tr(B_Q - B_Q²) = ‖1_{Q^c} Π' 1_Q‖_{HS}² = ENNReal.ofReal (cubeLeakageR3 c s)`. -/
theorem paperI_lemma_6_6_a (c : Vec3) {s : ℝ} (hs : 0 < s)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp Vec3C 2 (volume : Measure Vec3))) :
    opTrace b (cubeBandOpR3 c s) = ENNReal.ofReal ((π / 3) * s ^ 3) ∧
    opTrace b (cubeBandOpR3 c s - (cubeBandOpR3 c s).comp (cubeBandOpR3 c s))
      = ∑' n : ι, ENNReal.ofReal
          (‖indicatorMulOp (openCube c s)ᶜ (measurableSet_openCube c s).compl
              (bandProjR3 (indicatorMulOp (openCube c s) (measurableSet_openCube c s) (b n)))‖ ^ 2) ∧
    opTrace b (cubeBandOpR3 c s - (cubeBandOpR3 c s).comp (cubeBandOpR3 c s))
      = ENNReal.ofReal (cubeLeakageR3 c s) := by
  let Q := openCube c s
  have hQm : MeasurableSet Q := measurableSet_openCube c s
  have hQfin : volume Q < ⊤ := volume_openCube_lt_top c s
  let P_Q := indicatorMulOp Q hQm
  let P_Qc := indicatorMulOp Qᶜ hQm.compl
  -- Part 1: `Tr(B_Q) = (π / 3) s³` from `opTrace_bandProjR3_mul_weight_sq` with `w = 1_Q`!
  have hw_m : AEStronglyMeasurable (Q.indicator fun _ : Vec3 => (1 : ℝ)) volume :=
    aestronglyMeasurable_const.indicator hQm
  have hw_bd : ∀ x : Vec3, |Q.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Q <;> simp [hx]
  have hw_L2 : MemLp (Q.indicator fun _ : Vec3 => (1 : ℝ)) 2 volume := by
    rw [memLp_indicator_iff_restrict hQm.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQfin⟩
    exact memLp_const (1 : ℝ)
  have hBQ_eq : cubeBandOpR3 c s = (bandProjR3.comp P_Q).comp (bandProjR3.comp P_Q).adjoint := by
    ext1 f
    simp only [cubeBandOpR3, P_Q, ContinuousLinearMap.adjoint_comp, bandProjR3_adjoint,
      indicatorMulOp_adjoint, ContinuousLinearMap.comp_apply]
    have hPP := congrArg (fun T => T (bandProjR3 f)) (indicatorMulOp_comp_self hQm)
    simpa only [ContinuousLinearMap.comp_apply] using congrArg bandProjR3 hPP.symm
  have htrBQ : opTrace b (cubeBandOpR3 c s) = ENNReal.ofReal ((π / 3) * s ^ 3) := by
    rw [hBQ_eq]
    have h1 := opTrace_bandProjR3_mul_weight_sq hw_m hw_bd hw_L2 b
    have hsq : ∫ x : Vec3, (Q.indicator (fun _ => (1 : ℝ)) x) ^ 2 = s ^ 3 := by
      have hrew : (fun x : Vec3 => (Q.indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          Q.indicator (fun _ => (1 : ℝ)) := by funext x; by_cases hx : x ∈ Q <;> simp [hx]
      rw [hrew, integral_indicator hQm, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, volume_openCube c hs.le, ENNReal.toReal_ofReal (pow_nonneg hs.le 3)]
    rwa [hsq] at h1
  -- Part 2: `Tr(B_Q - B_Q²) = ‖1_{Q^c} Π' 1_Q‖_{HS}²` via `opTrace_sub_sq_eq_compl`!
  have hPi1 : ‖bandProjR3‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; change ‖vec3PhysFourierₗᵢ.symm (momBandProjR3 (vec3PhysFourierₗᵢ v))‖ ≤ ‖v‖
      rw [vec3PhysFourierₗᵢ.symm.norm_map]
      have hnm : ‖momBandProjR3‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h1 := (ContinuousLinearMap.le_opNorm momBandProjR3 (vec3PhysFourierₗᵢ v)).trans
        (mul_le_mul_of_nonneg_right hnm (norm_nonneg _))
      rwa [one_mul, vec3PhysFourierₗᵢ.norm_map] at h1
  have hpart2 : opTrace b (cubeBandOpR3 c s - (cubeBandOpR3 c s).comp (cubeBandOpR3 c s)) =
      ∑' n : ι, ENNReal.ofReal (‖P_Qc (bandProjR3 (P_Q (b n)))‖ ^ 2) :=
    opTrace_sub_sq_eq_compl b bandProjR3 P_Q P_Qc bandProjR3_adjoint bandProjR3_comp_self hPi1
      (indicatorMulOp_adjoint hQm) (indicatorMulOp_comp_self hQm) (indicatorMulOp_add_compl hQm)
      (fun v => by
        rw [L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [indicatorMulOp_coeFn_ae hQm.compl v, indicatorMulOp_coeFn_ae hQm v] with x h1 h2
        rw [h1, h2]; by_cases hx : x ∈ Q <;> simp [hx])
      (by rw [show bandProjR3.comp (P_Q.comp bandProjR3) = cubeBandOpR3 c s from rfl, htrBQ]; exact ENNReal.ofReal_ne_top)
  -- Part 3: equate `∑'_n ‖P_Qc Π' P_Q (b n)‖²` to `ENNReal.ofReal (cubeLeakageR3 c s)` via Tonelli!
  have hpart3 : (∑' n : ι, ENNReal.ofReal (‖P_Qc (bandProjR3 (P_Q (b n)))‖ ^ 2)) =
      ENNReal.ofReal (cubeLeakageR3 c s) := by
    rw [tsum_norm_indicator_bandProjR3_indicator_sq hQm.compl hQm hQfin b]
    have hm_prod : AEMeasurable (fun p : Vec3 × Vec3 => ENNReal.ofReal (transverseKernelHSSq (p.1 - p.2)))
        ((volume.restrict Qᶜ).prod (volume.restrict Q)) :=
      (continuous_transverseKernelHSSq.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap hm_prod]
    have hfull := integrable_nine_inv_pow_four
    have hinner_fin : ∀ y ∈ Q,
        IntegrableOn (fun x : Vec3 => transverseKernelHSSq (x - y)) Qᶜ volume ∧
        ∫⁻ x in Qᶜ, ENNReal.ofReal (transverseKernelHSSq (x - y)) =
          ENNReal.ofReal (∫ x in Qᶜ, transverseKernelHSSq (x - y)) := fun y _ => by
      have hint : IntegrableOn (fun x : Vec3 => transverseKernelHSSq (x - y)) Qᶜ volume := by
        refine (hfull.comp_sub_right y).integrableOn.mono'
          (continuous_transverseKernelHSSq.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (transverseKernelHSSq_nonneg _)]; exact transverseKernelHSSq_le (x - y))
      exact ⟨hint, (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ => transverseKernelHSSq_nonneg _)).symm⟩
    have houter_eq : ∫⁻ y in Q, ∫⁻ x in Qᶜ, ENNReal.ofReal (transverseKernelHSSq (x - y)) =
        ∫⁻ y in Q, ENNReal.ofReal (∫ x in Qᶜ, transverseKernelHSSq (x - y)) :=
      setLIntegral_congr_fun hQm fun y hy => (hinner_fin y hy).2
    rw [houter_eq]
    have houter_int : IntegrableOn (fun y : Vec3 => ∫ x in Qᶜ, transverseKernelHSSq (x - y)) Q volume := by
      have hm_unc : StronglyMeasurable (Function.uncurry fun y x : Vec3 => transverseKernelHSSq (x - y)) :=
        (continuous_transverseKernelHSSq.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
      have hm : Measurable (fun y : Vec3 => ∫ x in Qᶜ, transverseKernelHSSq (x - y)) :=
        hm_unc.integral_prod_right.measurable
      refine (integrableOn_const (C := ∫ z : Vec3, (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4) (hs := hQfin.ne)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hQm] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => transverseKernelHSSq_nonneg _)]
      calc ∫ x in Qᶜ, transverseKernelHSSq (x - y)
          ≤ ∫ x in Qᶜ, (9 : ℝ) * (1 + ‖x - y‖)⁻¹ ^ 4 :=
            setIntegral_mono_on (hinner_fin y hy).1 (hfull.comp_sub_right y).integrableOn hQm.compl
              fun x _ => transverseKernelHSSq_le (x - y)
        _ ≤ ∫ x : Vec3, (9 : ℝ) * (1 + ‖x - y‖)⁻¹ ^ 4 :=
            setIntegral_le_integral (hfull.comp_sub_right y) (Eventually.of_forall fun _ => by positivity)
        _ = ∫ z : Vec3, (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4 :=
            (measurePreserving_sub_right (volume : Measure Vec3) y).integral_comp
              (measurableEmbedding_subRight y) (fun z : Vec3 => (9 : ℝ) * (1 + ‖z‖)⁻¹ ^ 4)
    exact (ofReal_integral_eq_lintegral_ofReal houter_int
      (Eventually.of_forall fun _ => integral_nonneg fun _ => transverseKernelHSSq_nonneg _)).symm
  exact ⟨htrBQ, hpart2, hpart2.trans hpart3⟩

/-! #### Gram Matrices & Lemma 6.6(b) on `ℝ³` and `𝕋_L` -/

/-- Block mode index set `(Fin 3 → Fin s) × Fin 3` (`3 s³` polarized sinc modes inside a cube of side `s`). -/
abbrev BlockModeIdx (s : ℕ) := (Fin 3 → Fin s) × Fin 3

/-- Center `a₀ + (s / 2, s / 2, s / 2)` of the cube `a₀ + (0, s)³`. -/
def blockCenter (a₀ : Vec3) (s : ℕ) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 => a₀ i + (s : ℝ) / 2

/-- Open cube `a₀ + (0, s)³` of integer side `s` with corner `a₀`. -/
def blockCube (a₀ : Vec3) (s : ℕ) : Set Vec3 :=
  openCube (blockCenter a₀ s) (s : ℝ)

lemma mem_blockCube_iff (a₀ : Vec3) (s : ℕ) (x : Vec3) :
    x ∈ blockCube a₀ s ↔ ∀ i : Fin 3, a₀ i < x i ∧ x i < a₀ i + (s : ℝ) := by
  simp only [blockCube, openCube, openCubeD, openBox, blockCenter, mem_ofPred_eq, WithLp.ofLp_toLp]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Sinc lattice point `a₀ + m + (1/2, 1/2, 1/2) ∈ blockCube a₀ s` for `m : Fin 3 → Fin s`. -/
def blockSincPt (a₀ : Vec3) {s : ℕ} (m : Fin 3 → Fin s) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 => a₀ i + (m i : ℝ) + 1 / 2

/-- Unit-cube indicator Fourier transform `χ̂₁(κ) = ∏_r sinc(κ_r / 2)` (`∈ [0, 1]` for `|κ_r| ≤ 2π`). -/
def unitCubeFourier (κ : Vec3) : ℝ :=
  ∏ r : Fin 3, Real.sinc (κ r / 2)

lemma unitCubeFourier_mem_Icc {k k' : Vec3} (hk : ‖k‖ < π) (hk' : ‖k'‖ < π) :
    0 ≤ unitCubeFourier (k - k') ∧ unitCubeFourier (k - k') ≤ 1 := by
  have hcoord : ∀ r : Fin 3, 0 ≤ Real.sinc ((k - k') r / 2) ∧ Real.sinc ((k - k') r / 2) ≤ 1 := fun r => by
    have hkr : |k r| < π := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k r) hk
    have hkr' : |k' r| < π := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k' r) hk'
    have habs : |(k - k') r / 2| < π := by
      rw [PiLp.sub_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (k r) (k' r)]
    set t : ℝ := (k - k') r / 2
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero ht]
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · have hpos' : 0 < -t := by linarith
        have hlt' : -t < π := by rw [abs_of_neg hneg] at habs; exact habs
        have hrew : Real.sin t / t = Real.sin (-t) / (-t) := by rw [Real.sin_neg]; field_simp [ht]
        rw [hrew]
        exact ⟨div_nonneg (Real.sin_pos_of_pos_of_lt_pi hpos' hlt').le hpos'.le,
          (div_le_one hpos').2 (Real.sin_le hpos'.le)⟩
      · have hlt' : t < π := by rw [abs_of_pos hpos] at habs; exact habs
        exact ⟨div_nonneg (Real.sin_pos_of_pos_of_lt_pi hpos hlt').le hpos.le,
          (div_le_one hpos).2 (Real.sin_le hpos.le)⟩
  unfold unitCubeFourier
  rw [Fin.prod_univ_three]
  have h01 : Real.sinc ((k - k') 0 / 2) * Real.sinc ((k - k') 1 / 2) ≤ 1 := by
    nlinarith [(hcoord 0).1, (hcoord 0).2, (hcoord 1).1, (hcoord 1).2]
  exact ⟨mul_nonneg (mul_nonneg (hcoord 0).1 (hcoord 1).1) (hcoord 2).1,
    by nlinarith [mul_nonneg (hcoord 0).1 (hcoord 1).1, h01, (hcoord 2).1, (hcoord 2).2]⟩

/-- Exact cube Fourier transform factorization:
`∫_{x ∈ blockCube a₀ s} exp(i ⟪κ, x⟫) dx = (∑_{m ∈ (Fin s)³} exp(i ⟪κ, blockSincPt a₀ m⟫)) * χ̂₁(κ)`. -/
lemma setIntegral_blockCube_cexp (a₀ : Vec3) (s : ℕ) (κ : Vec3) :
    ∫ x in blockCube a₀ s, Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) =
      (∑ m : Fin 3 → Fin s, Complex.exp (Complex.I * (⟪κ, blockSincPt a₀ m⟫_ℝ : ℂ))) *
        (unitCubeFourier κ : ℂ) := by
  -- 1D integral on `(a, a + s)` splits into `s` unit intervals `(a + m, a + m + 1)`:
  have h1d_unit : ∀ (c₀ θ : ℝ),
      ∫ t in (c₀ - 1 / 2)..(c₀ + 1 / 2), Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ * c₀ : ℝ) : ℂ)) * (Real.sinc (θ / 2) : ℂ) := by
    intro c₀ θ
    by_cases hθ : θ = 0
    · subst hθ
      simp only [zero_mul, zero_div, Complex.ofReal_zero, Real.sinc_zero,
        Complex.ofReal_one, mul_one, intervalIntegral.integral_const, Complex.real_smul]
      have : c₀ + 1 / 2 - (c₀ - 1 / 2) = 1 := by ring
      rw [this]; simp
    · let F : ℝ → ℂ := fun t => (Complex.I * (θ : ℂ))⁻¹ * Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))
      have hIθ : Complex.I * (θ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hθ)
      have hderiv : ∀ t ∈ uIcc (c₀ - 1 / 2) (c₀ + 1 / 2),
          HasDerivAt F (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))) t := fun t _ => by
        have harg : (fun u : ℝ => Complex.I * ((θ * u : ℝ) : ℂ)) = fun u : ℝ => (Complex.I * (θ : ℂ)) * (u : ℂ) := by
          funext u; push_cast; ring
        have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((θ * u : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) t := by
          rw [harg]
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (θ : ℂ))
        have h1 := hlin.cexp.const_mul (Complex.I * (θ : ℂ))⁻¹
        refine h1.congr_deriv ?_
        rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hIθ, one_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
      dsimp only [F]
      rw [← mul_sub, Real.sinc_of_ne_zero (div_ne_zero hθ two_ne_zero)]
      have hfac1 : Complex.exp (Complex.I * ((θ * (c₀ + 1 / 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((θ * c₀ : ℝ) : ℂ)) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hfac2 : Complex.exp (Complex.I * ((θ * (c₀ - 1 / 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((θ * c₀ : ℝ) : ℂ)) * Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfac1, hfac2, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.2 hθ]; ring
  have h1d_sum : ∀ (a θ : ℝ) (n : ℕ),
      ∫ t in a..(a + (n : ℝ)), Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) =
        (∑ m : Fin n, Complex.exp (Complex.I * ((θ * (a + (m : ℝ) + 1 / 2) : ℝ) : ℂ))) *
          (Real.sinc (θ / 2) : ℂ) := by
    intro a θ n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) a (a + (n : ℝ)))
        (hcont.intervalIntegrable (μ := volume) (a + (n : ℝ)) (a + ((n + 1 : ℕ) : ℝ)))).symm
      rw [hsplit, ih]
      have hlast : ∫ t in (a + (n : ℝ))..(a + ((n + 1 : ℕ) : ℝ)),
            Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((θ * (a + (n : ℝ) + 1 / 2) : ℝ) : ℂ)) * (Real.sinc (θ / 2) : ℂ) := by
        have h1 := h1d_unit (a + (n : ℝ) + 1 / 2) θ
        have ha1 : a + (n : ℝ) + 1 / 2 - 1 / 2 = a + (n : ℝ) := by ring
        have ha2 : a + (n : ℝ) + 1 / 2 + 1 / 2 = a + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rwa [ha1, ha2] at h1
      rw [hlast, ← add_mul, Fin.sum_univ_castSucc]
      rfl
  -- Transport `blockCube a₀ s` to `openOriginCube s` via `x ↦ x + a₀`, then apply product Fubini!
  have hshift : ∫ x in blockCube a₀ s, Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * (⟪κ, a₀⟫_ℝ : ℂ)) *
        ∫ u in openOriginCube (s : ℝ), ∏ r : Fin 3, Complex.exp (Complex.I * ((κ r * u r : ℝ) : ℂ)) := by
    have hpre : (fun u : Vec3 => u + a₀) ⁻¹' blockCube a₀ s = openOriginCube (s : ℝ) := by
      ext u; simp only [mem_preimage, mem_blockCube_iff, openOriginCube, openOriginCubeD, openBox,
        mem_ofPred_eq, PiLp.add_apply]
      refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    have hmp := measurePreserving_add_right (volume : Measure Vec3) a₀
    have hch := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a₀)
      (fun x : Vec3 => Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ))) (blockCube a₀ s)
    rw [hpre] at hch
    rw [← hch, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_openBox _ _) fun u _ => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [inner_add_right, PiLp.inner_apply, Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [hshift, setIntegral_openOriginCube_prod_complex (Nat.cast_nonneg s)
    (fun r t => Complex.exp (Complex.I * ((κ r * t : ℝ) : ℂ)))]
  simp_rw [show ∀ r : Fin 3, ∫ t in (0 : ℝ)..(s : ℝ), Complex.exp (Complex.I * ((κ r * t : ℝ) : ℂ)) =
    (∑ m : Fin s, Complex.exp (Complex.I * ((κ r * ((m : ℝ) + 1 / 2) : ℝ) : ℂ))) * (Real.sinc (κ r / 2) : ℂ) from
    fun r => by simpa only [zero_add] using h1d_sum 0 (κ r) s]
  rw [Finset.prod_mul_distrib, ← mul_assoc, Fintype.prod_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [blockSincPt, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
    push_cast; ring
  · unfold unitCubeFourier; rw [Complex.ofReal_prod]

/-- **Lemma 6.6(b) on `ℝ³` (`gramTraceR3`)**:
with `gramTraceR3 a₀ s := ∑_{m ∈ (Fin s)³} ∫_{x ∈ blockCube a₀ s} ‖K(x - blockSincPt a₀ m)‖_{HS}² dx`,
we have `0 ≤ (π / 3) s³ - gramTraceR3 a₀ s ≤ cubeLeakageR3 (blockCenter a₀ s) s`. -/
def gramTraceR3 (a₀ : Vec3) (s : ℕ) : ℝ :=
  ∑ m : Fin 3 → Fin s, ∫ x in blockCube a₀ s, transverseKernelHSSq (x - blockSincPt a₀ m)

/-- Exact Plancherel integral of `‖K(z)‖_{HS}²` over `ℝ³`: `∫_{ℝ³} ‖K(z)‖_{HS}² dz = π / 3`. -/
theorem integral_transverseKernelHSSq :
    ∫ z : Vec3, transverseKernelHSSq z = π / 3 := by
  have hpi := pi_pos
  have hcoord : ∀ i j : Fin 3,
      Integrable (fun z : Vec3 => ‖transverseKernelInt z i j‖ ^ 2) volume ∧
      ∫ z : Vec3, ‖transverseKernelInt z i j‖ ^ 2 =
        ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π, (Fourier.transverseProjMat k i j) ^ 2 := by
    intro i j
    let g : Vec3 → ℂ := fun k =>
      if ‖k‖ < π then ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (Fourier.transverseProjMat k i j : ℂ)) else 0
    have hmP : Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := by
      unfold Fourier.transverseProjMat
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
    have hP_bd : ∀ k : Vec3, |Fourier.transverseProjMat k i j| ≤ 1 := fun k => by
      by_cases hk : k = 0
      · simp [Fourier.transverseProjMat, hk]
      · unfold Fourier.transverseProjMat; simp only [hk, ↓reduceIte]
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
          nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, ← sq]
          have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
          have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
            nlinarith [sq_abs (k i), abs_nonneg (k i)]
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
            abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
          exact hprod_le
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hmP)) measurable_const
    have hg_L2 : MemLp g 2 volume := by
      have hbd : MemLp ((Metric.ball (0 : Vec3) π).indicator fun _ => (2 * π) ^ (-(3 : ℝ) / 2)) 2 volume := by
        rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
        have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) π)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact memLp_const _
      refine hbd.mono' hg_meas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
      by_cases hk : k ∈ Metric.ball (0 : Vec3) π
      · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
        simp only [Set.indicator_of_mem hk, g, hlt, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2))]
        exact mul_le_of_le_one_right (by positivity) (hP_bd k)
      · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
        simp [g, hge]
    have hg_L1 : Integrable g volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) π)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have h1 : IntegrableOn g (Metric.ball (0 : Vec3) π) volume :=
        memLp_one_iff_integrable.mp ((hg_L2.restrict _).mono_exponent one_le_two)
      refine ((integrable_indicator_iff measurableSet_ball).2 h1).congr (Eventually.of_forall fun k => ?_)
      by_cases hk : k ∈ Metric.ball (0 : Vec3) π
      · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
        simp [g, hlt]
      · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
        simp [g, hge]
    have hinv := physFourierₗᵢ_symm_eq_invInt_ae hg_L1 hg_L2
    have hinv_eq : (((physFourierₗᵢ 3).symm (hg_L2.toLp g) : Lp ℂ 2 volume) : Vec3 → ℂ) =ᵐ[volume]
        fun z => transverseKernelInt z i j := by
      refine hinv.trans (Eventually.of_forall fun z => ?_)
      dsimp only
      have hrew : (fun k : Vec3 => Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)) * g k) =
          (Metric.ball (0 : Vec3) π).indicator fun k =>
            ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
              ((Fourier.transverseProjMat k i j : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ)))) := by
        funext k
        by_cases hk : k ∈ Metric.ball (0 : Vec3) π
        · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
          simp only [Set.indicator_of_mem hk, g, hlt, ↓reduceIte]; ring
        · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using hk
          simp [g, hge]
      rw [hrew, integral_indicator measurableSet_ball, integral_const_mul, ← mul_assoc]
      have hpow : ((((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (((2 * π) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) =
          (((2 * π) ^ 3 : ℂ)⁻¹) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
          show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
        push_cast; norm_cast
      rw [hpow]; rfl
    have hnorm_eq : ‖(physFourierₗᵢ 3).symm (hg_L2.toLp g)‖ ^ 2 = ‖hg_L2.toLp g‖ ^ 2 := by
      rw [(physFourierₗᵢ 3).symm.norm_map]
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral'] at hnorm_eq
    have hL : Integrable (fun z : Vec3 => ‖transverseKernelInt z i j‖ ^ 2) volume :=
      (Lp.memLp ((physFourierₗᵢ 3).symm (hg_L2.toLp g))).norm.integrable_sq.congr
        (hinv_eq.mono fun z hz => by dsimp only at hz ⊢; rw [hz])
    refine ⟨hL, ?_⟩
    have hL_eq : ∫ z : Vec3, ‖transverseKernelInt z i j‖ ^ 2 =
        ∫ z : Vec3, ‖(((physFourierₗᵢ 3).symm (hg_L2.toLp g) : Lp ℂ 2 volume) : Vec3 → ℂ) z‖ ^ 2 :=
      integral_congr_ae (hinv_eq.symm.mono fun z hz => by dsimp only at hz ⊢; rw [hz])
    have hR_eq : ∫ k : Vec3, ‖(hg_L2.toLp g : Vec3 → ℂ) k‖ ^ 2 =
        ((2 * π) ^ 3)⁻¹ * ∫ k in Metric.ball (0 : Vec3) π, (Fourier.transverseProjMat k i j) ^ 2 := by
      have hae : (fun k : Vec3 => ‖(hg_L2.toLp g : Vec3 → ℂ) k‖ ^ 2) =ᵐ[volume]
          (Metric.ball (0 : Vec3) π).indicator fun k => ((2 * π) ^ 3)⁻¹ * (Fourier.transverseProjMat k i j) ^ 2 := by
        filter_upwards [hg_L2.coeFn_toLp] with k hk
        rw [hk]
        by_cases h : k ∈ Metric.ball (0 : Vec3) π
        · have hlt : ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
          simp only [Set.indicator_of_mem h, g, hlt, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, abs_of_pos (by positivity : 0 < (2 * π) ^ (-(3 : ℝ) / 2))]
          have hpow : ((2 * π) ^ (-(3 : ℝ) / 2)) ^ 2 = ((2 * π) ^ 3)⁻¹ := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
              show -(3 : ℝ) / 2 * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
            norm_cast
          rw [hpow]; ring
        · have hge : ¬ ‖k‖ < π := by simpa [Metric.mem_ball, dist_zero_right] using h
          simp [g, hge]
      rw [integral_congr_ae hae, integral_indicator measurableSet_ball, integral_const_mul]
    rw [hL_eq, hnorm_eq, hR_eq]
  unfold transverseKernelHSSq
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => (hcoord i j).1]
  simp_rw [integral_finsetSum Finset.univ fun j _ => (hcoord _ j).1, (hcoord _ _).2,
    ← Finset.mul_sum]
  have hint_P : ∀ i j : Fin 3,
      IntegrableOn (fun k : Vec3 => (Fourier.transverseProjMat k i j) ^ 2) (Metric.ball (0 : Vec3) π) volume := fun i j => by
    have hmP : Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := by
      unfold Fourier.transverseProjMat
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
      (hmP.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hk : k = 0
    · simp [Fourier.transverseProjMat, hk]
    · have h1 : |Fourier.transverseProjMat k i j| ≤ 1 := by
        unfold Fourier.transverseProjMat; simp only [hk, ↓reduceIte]
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
          nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, ← sq]
          have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
          have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
            nlinarith [sq_abs (k i), abs_nonneg (k i)]
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
            abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
          exact hprod_le
      nlinarith [sq_abs (Fourier.transverseProjMat k i j), abs_nonneg (Fourier.transverseProjMat k i j)]
  simp_rw [← integral_finsetSum Finset.univ fun j _ => hint_P _ j]
  rw [← integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_P i j]
  have hae2 : ∀ᵐ k ∂(volume.restrict (Metric.ball (0 : Vec3) π)),
      ∑ i : Fin 3, ∑ j : Fin 3, (Fourier.transverseProjMat k i j) ^ 2 = (2 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ k : Vec3 ∂volume, k ≠ 0)] with k hk
    simp_rw [fourier_transverseProjMat_eq]
    exact transverseProjMat_hs_sq hk
  rw [integral_congr_ae hae2, setIntegral_const, smul_eq_mul, Measure.real, volume_ball_vec3 hpi.le,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [hpi.ne']; ring

/-- **Lemma 6.6(b) on `ℝ³` (`lem:gram`(b))**:
`0 ≤ (π / 3) s³ - gramTraceR3 a₀ s ≤ cubeLeakageR3 (blockCenter a₀ s) s`. -/
theorem paperI_lemma_6_6_b_R3 (a₀ : Vec3) (s : ℕ) :
    0 ≤ (π / 3) * (s : ℝ) ^ 3 - gramTraceR3 a₀ s ∧
    (π / 3) * (s : ℝ) ^ 3 - gramTraceR3 a₀ s ≤ cubeLeakageR3 (blockCenter a₀ s) s := by
  have hpi := pi_pos
  let Q := blockCube a₀ s
  have hQm : MeasurableSet Q := measurableSet_openCube _ _
  have hQfin : volume Q < ⊤ := volume_openCube_lt_top _ _
  have hK_int : Integrable transverseKernelHSSq volume :=
    integrable_nine_inv_pow_four.mono' continuous_transverseKernelHSSq.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (transverseKernelHSSq_nonneg z)]; exact transverseKernelHSSq_le z)
  -- Upper bound `gramTraceR3 a₀ s ≤ (π / 3) s³`:
  have hupper : gramTraceR3 a₀ s ≤ (π / 3) * (s : ℝ) ^ 3 := by
    unfold gramTraceR3
    calc ∑ m : Fin 3 → Fin s, ∫ x in Q, transverseKernelHSSq (x - blockSincPt a₀ m)
        ≤ ∑ m : Fin 3 → Fin s, ∫ x : Vec3, transverseKernelHSSq (x - blockSincPt a₀ m) :=
          Finset.sum_le_sum fun m _ =>
            setIntegral_le_integral (hK_int.comp_sub_right _) (Eventually.of_forall fun _ => transverseKernelHSSq_nonneg _)
      _ = ∑ _m : Fin 3 → Fin s, (π / 3) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_sub_right_eq_self, integral_transverseKernelHSSq]
      _ = (π / 3) * (s : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]; ring
  -- Lower bound `(π / 3) s³ - cubeLeakageR3 ≤ gramTraceR3`:
  -- First note `(π / 3) s³ - cubeLeakageR3 = ∫_{y ∈ Q} ∫_{x ∈ Q} ‖K(x - y)‖_{HS}² dx dy`.
  have hsplit_leak : (π / 3) * (s : ℝ) ^ 3 - cubeLeakageR3 (blockCenter a₀ s) s =
      ∫ y in Q, ∫ x in Q, transverseKernelHSSq (x - y) := by
    have hadd : ∀ y : Vec3,
        (∫ x in Q, transverseKernelHSSq (x - y)) + (∫ x in Qᶜ, transverseKernelHSSq (x - y)) = π / 3 := fun y => by
      rw [integral_add_compl hQm (hK_int.comp_sub_right y), integral_sub_right_eq_self,
        integral_transverseKernelHSSq]
    have hm_unc : StronglyMeasurable (Function.uncurry fun y x : Vec3 => transverseKernelHSSq (x - y)) :=
      (continuous_transverseKernelHSSq.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
    have h1_int : IntegrableOn (fun y : Vec3 => ∫ x in Q, transverseKernelHSSq (x - y)) Q volume := by
      refine (integrableOn_const (C := π / 3) (hs := hQfin.ne)).mono'
        hm_unc.integral_prod_right.measurable.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => transverseKernelHSSq_nonneg _)]
      calc ∫ x in Q, transverseKernelHSSq (x - y)
          ≤ ∫ x : Vec3, transverseKernelHSSq (x - y) :=
            setIntegral_le_integral (hK_int.comp_sub_right y) (Eventually.of_forall fun _ => transverseKernelHSSq_nonneg _)
        _ = π / 3 := by rw [integral_sub_right_eq_self, integral_transverseKernelHSSq]
    have h2_int : IntegrableOn (fun y : Vec3 => ∫ x in Qᶜ, transverseKernelHSSq (x - y)) Q volume := by
      refine (integrableOn_const (C := π / 3) (hs := hQfin.ne)).mono'
        hm_unc.integral_prod_right.measurable.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => transverseKernelHSSq_nonneg _)]
      calc ∫ x in Qᶜ, transverseKernelHSSq (x - y)
          ≤ ∫ x : Vec3, transverseKernelHSSq (x - y) :=
            setIntegral_le_integral (hK_int.comp_sub_right y) (Eventually.of_forall fun _ => transverseKernelHSSq_nonneg _)
        _ = π / 3 := by rw [integral_sub_right_eq_self, integral_transverseKernelHSSq]
    have hsum_int : (∫ y in Q, ∫ x in Q, transverseKernelHSSq (x - y)) +
        (∫ y in Q, ∫ x in Qᶜ, transverseKernelHSSq (x - y)) = (π / 3) * (s : ℝ) ^ 3 := by
      rw [← integral_add h1_int h2_int]
      simp_rw [hadd]
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      change (volume (openCube (blockCenter a₀ s) (s : ℝ))).toReal * (π / 3) = _
      rw [volume_openCube _ (Nat.cast_nonneg s),
        ENNReal.toReal_ofReal (pow_nonneg (Nat.cast_nonneg s) 3), mul_comm]
    unfold cubeLeakageR3
    change (π / 3) * (s : ℝ) ^ 3 - ∫ y in Q, ∫ x in Qᶜ, transverseKernelHSSq (x - y) = _
    linarith
  -- Express `transverseKernelHSSq z` as the double ball integral `(2π)⁻⁶ ∫∫ Tr(P_k P_{k'}) e^{i ⟪k - k', z⟫} dk dk'`!
  have hK_fourier : ∀ z : Vec3,
      ((transverseKernelHSSq z : ℝ) : ℂ) =
        (((2 * π) ^ 6 : ℂ)⁻¹) *
          ∫ k in Metric.ball (0 : Vec3) π, ∫ k' in Metric.ball (0 : Vec3) π,
            ((∑ i : Fin 3, ∑ j : Fin 3, Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪k - k', z⟫_ℝ : ℂ)) := by
    intro z
    have hP_bd : ∀ (k : Vec3) (i j : Fin 3), |Fourier.transverseProjMat k i j| ≤ 1 := fun k i j => by
      by_cases hk : k = 0
      · simp [Fourier.transverseProjMat, hk]
      · unfold Fourier.transverseProjMat; simp only [hk, ↓reduceIte]
        have hki : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
        have hkj : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
        have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
          nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, ← sq]
          have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
          have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
            nlinarith [sq_abs (k i), abs_nonneg (k i)]
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
            abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
          exact hprod_le
    have hmP : ∀ i j : Fin 3, Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := fun i j => by
      unfold Fourier.transverseProjMat
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
    have hentry : ∀ i j : Fin 3,
        ((‖transverseKernelInt z i j‖ ^ 2 : ℝ) : ℂ) =
          (((2 * π) ^ 6 : ℂ)⁻¹) *
            ∫ k in Metric.ball (0 : Vec3) π, ∫ k' in Metric.ball (0 : Vec3) π,
              ((Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j : ℝ) : ℂ) *
                Complex.exp (Complex.I * (⟪k - k', z⟫_ℝ : ℂ)) := fun i j => by
      have hsq : ((‖transverseKernelInt z i j‖ ^ 2 : ℝ) : ℂ) =
          transverseKernelInt z i j * starRingEnd ℂ (transverseKernelInt z i j) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq]
      unfold transverseKernelInt
      rw [map_mul, ← integral_conj, map_inv₀, map_pow, map_mul, map_ofNat, Complex.conj_ofReal]
      have hpow6 : (((2 * π) ^ 3 : ℂ)⁻¹) * (((2 * π) ^ 3 : ℂ)⁻¹) = (((2 * π) ^ 6 : ℂ)⁻¹) := by
        rw [← mul_inv, ← pow_add]
      rw [mul_mul_mul_comm, hpow6]
      congr 1
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun k' => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_sub_left, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
      push_cast; ring_nf
    have hint_kk : ∀ (i j : Fin 3) (k : Vec3),
        IntegrableOn (fun k' : Vec3 => ((Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k - k', z⟫_ℝ : ℂ))) (Metric.ball (0 : Vec3) π) volume := fun i j k => by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        (((Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hmP i j))).aestronglyMeasurable).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_id).inner continuous_const)))).aestronglyMeasurable)
        (Eventually.of_forall fun k' => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        show Complex.I * (⟪k - k', z⟫_ℝ : ℂ) = (⟪k - k', z⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      nlinarith [abs_nonneg (Fourier.transverseProjMat k i j), abs_nonneg (Fourier.transverseProjMat k' i j),
        hP_bd k i j, hP_bd k' i j]
    have hint_k : ∀ i j : Fin 3,
        IntegrableOn (fun k : Vec3 => ∫ k' in Metric.ball (0 : Vec3) π,
          ((Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪k - k', z⟫_ℝ : ℂ))) (Metric.ball (0 : Vec3) π) volume := fun i j => by
      have hm_unc : StronglyMeasurable (Function.uncurry fun k k' : Vec3 =>
          ((Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪k - k', z⟫_ℝ : ℂ))) :=
        (((Complex.continuous_ofReal.measurable.comp (((hmP i j).comp measurable_fst).mul
          ((hmP i j).comp measurable_snd))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.sub continuous_snd).inner continuous_const)))).measurable)).stronglyMeasurable
      have hm : Measurable (fun k : Vec3 => ∫ k' in Metric.ball (0 : Vec3) π,
          ((Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪k - k', z⟫_ℝ : ℂ))) :=
        hm_unc.integral_prod_right.measurable
      refine (integrableOn_const (C := volume.real (Metric.ball (0 : Vec3) π)) (hs := measure_ball_lt_top.ne)).mono'
        hm.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
      calc ‖∫ k' in Metric.ball (0 : Vec3) π, _‖
          ≤ ∫ k' in Metric.ball (0 : Vec3) π, (1 : ℝ) := by
            refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hint_kk i j k).norm
              (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun k' _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              show Complex.I * (⟪k - k', z⟫_ℝ : ℂ) = (⟪k - k', z⟫_ℝ : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            nlinarith [abs_nonneg (Fourier.transverseProjMat k i j), abs_nonneg (Fourier.transverseProjMat k' i j),
              hP_bd k i j, hP_bd k' i j]
        _ = volume.real (Metric.ball (0 : Vec3) π) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    unfold transverseKernelHSSq
    simp_rw [Complex.ofReal_sum, hentry, ← Finset.mul_sum]
    congr 1
    simp_rw [← integral_finsetSum Finset.univ fun j _ => hint_k _ j]
    rw [← integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_k i j]
    refine setIntegral_congr_fun measurableSet_ball fun k _ => ?_
    simp_rw [← integral_finsetSum Finset.univ fun j _ => hint_kk _ j k]
    rw [← integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_kk i j k]
    refine setIntegral_congr_fun measurableSet_ball fun k' _ => ?_
    simp only [Finset.sum_mul]
  -- Now compare `gramTraceR3` and `∫_Q ∫_Q ‖K(x - y)‖_{HS}²` via Fubini & `setIntegral_blockCube_cexp`!
  let trP : Vec3 → Vec3 → ℝ := fun k k' =>
    ∑ i : Fin 3, ∑ j : Fin 3, Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j
  have htrP_nn : ∀ k k' : Vec3, 0 ≤ trP k k' := fun k k' => by
    simp only [trP, fourier_transverseProjMat_eq]
    exact transverseProjMat_trace_prod_nonneg k k'
  let DQ : Vec3 → ℂ := fun κ => ∑ m : Fin 3 → Fin s, Complex.exp (Complex.I * (⟪κ, blockSincPt a₀ m⟫_ℝ : ℂ))
  have htrP_bd : ∀ k k' : Vec3, |trP k k'| ≤ 9 := fun k k' => by
    have hP_bd : ∀ (v : Vec3) (i j : Fin 3), |Fourier.transverseProjMat v i j| ≤ 1 := fun v i j => by
      by_cases hv : v = 0
      · simp [Fourier.transverseProjMat, hv]
      · unfold Fourier.transverseProjMat; simp only [hv, ↓reduceIte]
        have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        have h2 : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        have hprod_le : |v i * v j| / ‖v‖ ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (norm_pos_iff.2 hv) 2), abs_mul]
          nlinarith [abs_nonneg (v i), abs_nonneg (v j)]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, ← sq]
          have hnn : 0 ≤ (v i) ^ 2 / ‖v‖ ^ 2 := by positivity
          have hle1 : (v i) ^ 2 / ‖v‖ ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos (norm_pos_iff.2 hv) 2)]
            nlinarith [sq_abs (v i), abs_nonneg (v i)]
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
            abs_of_pos (pow_pos (norm_pos_iff.2 hv) 2)]
          exact hprod_le
    calc |trP k k'| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |Fourier.transverseProjMat k i j * Fourier.transverseProjMat k' i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; nlinarith [abs_nonneg (Fourier.transverseProjMat k i j),
              abs_nonneg (Fourier.transverseProjMat k' i j), hP_bd k i j, hP_bd k' i j]
      _ = 9 := by norm_num
  have hm_trP : Measurable (fun p : Vec3 × Vec3 => trP p.1 p.2) := by
    have hmP : ∀ i j : Fin 3, Measurable (fun k : Vec3 => Fourier.transverseProjMat k i j) := fun i j => by
      unfold Fourier.transverseProjMat
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).div (continuous_norm.pow 2).measurable))
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hmP i j).comp measurable_fst).mul ((hmP i j).comp measurable_snd)
  have hgram_fourier : ((gramTraceR3 a₀ s : ℝ) : ℂ) =
      (((2 * π) ^ 6 : ℂ)⁻¹) *
        ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
          ((trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * unitCubeFourier (p.1 - p.2) : ℝ) : ℂ) := by
    unfold gramTraceR3
    rw [Complex.ofReal_sum]
    have hterm : ∀ m : Fin 3 → Fin s,
        ((∫ x in Q, transverseKernelHSSq (x - blockSincPt a₀ m) : ℝ) : ℂ) =
          (((2 * π) ^ 6 : ℂ)⁻¹) *
            ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
              ((trP p.1 p.2 : ℂ) *
                (DQ (p.1 - p.2) * (unitCubeFourier (p.1 - p.2) : ℂ)) *
                Complex.exp (-Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ))) := fun m => by
      have hcont_m : Continuous (fun x : Vec3 => transverseKernelHSSq (x - blockSincPt a₀ m)) :=
        continuous_transverseKernelHSSq.comp (continuous_id.sub continuous_const)
      have hcomm := (Complex.ofRealCLM.integral_comp_comm
        (integrableOn_openCube_of_continuous hcont_m (blockCenter a₀ s) (s : ℝ))).symm
      simp only [Complex.ofRealCLM_apply] at hcomm
      change ((∫ x in openCube (blockCenter a₀ s) (s : ℝ), transverseKernelHSSq (x - blockSincPt a₀ m) : ℝ) : ℂ) = _
      rw [hcomm]
      simp_rw [hK_fourier]
      rw [integral_const_mul]
      congr 1
      -- Combine `(k, k')` into product integral and swap with `x ∈ Q`!
      have hprod_int : Integrable (fun q : Vec3 × (Vec3 × Vec3) =>
          (trP q.2.1 q.2.2 : ℂ) * Complex.exp (Complex.I * (⟪q.2.1 - q.2.2, q.1 - blockSincPt a₀ m⟫_ℝ : ℂ)))
          ((volume.restrict Q).prod (volume.restrict (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π))) := by
        have hfinB : volume (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
        refine (integrableOn_const (C := (9 : ℝ)) (hs := hQfin.ne)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := hfinB.ne)) |>.mono'
          (((Complex.continuous_ofReal.measurable.comp (hm_trP.comp measurable_snd)).aestronglyMeasurable).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_inner (𝕜 := ℝ)).comp
                (((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).prodMk
                  (continuous_fst.sub continuous_const)))))).aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (⟪q.2.1 - q.2.2, q.1 - blockSincPt a₀ m⟫_ℝ : ℂ) =
            (⟪q.2.1 - q.2.2, q.1 - blockSincPt a₀ m⟫_ℝ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
        exact htrP_bd q.2.1 q.2.2
      have hrewrite_x : ∀ x : Vec3,
          (∫ k in Metric.ball (0 : Vec3) π, ∫ k' in Metric.ball (0 : Vec3) π,
            (trP k k' : ℂ) * Complex.exp (Complex.I * (⟪k - k', x - blockSincPt a₀ m⟫_ℝ : ℂ))) =
          ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
            (trP p.1 p.2 : ℂ) * Complex.exp (Complex.I * (⟪p.1 - p.2, x - blockSincPt a₀ m⟫_ℝ : ℂ)) := fun x => by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        refine (integral_prod (fun p : Vec3 × Vec3 =>
          (trP p.1 p.2 : ℂ) * Complex.exp (Complex.I * (⟪p.1 - p.2, x - blockSincPt a₀ m⟫_ℝ : ℂ))) ?_).symm
        refine (integrableOn_const (C := (9 : ℝ)) (hs := measure_ball_lt_top.ne)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)) |>.mono'
          (((Complex.continuous_ofReal.measurable.comp hm_trP).aestronglyMeasurable).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_fst.sub continuous_snd).inner continuous_const)))).aestronglyMeasurable)
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (⟪p.1 - p.2, x - blockSincPt a₀ m⟫_ℝ : ℂ) =
            (⟪p.1 - p.2, x - blockSincPt a₀ m⟫_ℝ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
        exact htrP_bd p.1 p.2
      change ∫ x in Q, ∫ k in Metric.ball (0 : Vec3) π, ∫ k' in Metric.ball (0 : Vec3) π,
          (trP k k' : ℂ) * Complex.exp (Complex.I * (⟪k - k', x - blockSincPt a₀ m⟫_ℝ : ℂ)) = _
      simp_rw [hrewrite_x]
      rw [integral_integral_swap hprod_int]
      refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun p _ => ?_
      have hfactor : (fun x : Vec3 => (trP p.1 p.2 : ℂ) *
            Complex.exp (Complex.I * (⟪p.1 - p.2, x - blockSincPt a₀ m⟫_ℝ : ℂ))) =
          fun x => ((trP p.1 p.2 : ℂ) * Complex.exp (-Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ))) *
            Complex.exp (Complex.I * (⟪p.1 - p.2, x⟫_ℝ : ℂ)) := by
        funext x
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg]
        have harg : -(Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ)) =
            -Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ) := by ring
        rw [harg]; ring
      rw [hfactor, integral_const_mul, setIntegral_blockCube_cexp a₀ s (p.1 - p.2)]
      dsimp only [DQ]; ring
    change ∑ m : Fin 3 → Fin s, ((∫ x in Q, transverseKernelHSSq (x - blockSincPt a₀ m) : ℝ) : ℂ) = _
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hint_m : ∀ m : Fin 3 → Fin s,
        IntegrableOn (fun p : Vec3 × Vec3 => (trP p.1 p.2 : ℂ) *
          (DQ (p.1 - p.2) * (unitCubeFourier (p.1 - p.2) : ℂ)) *
          Complex.exp (-Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ)))
          (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) volume := fun m => by
      have hfinB : volume (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
      have hDQ_cont : Continuous DQ :=
        continuous_finsetSum _ fun n _ => Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
      have hchi_cont : Continuous unitCubeFourier :=
        continuous_finsetProd _ fun r _ => Real.continuous_sinc.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous).div_const 2)
      have hbd_DQ : ∀ κ : Vec3, ‖DQ κ‖ ≤ (s : ℝ) ^ 3 := fun κ => by
        calc ‖DQ κ‖ ≤ ∑ n : Fin 3 → Fin s, ‖Complex.exp (Complex.I * (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ))‖ :=
              norm_sum_le _ _
          _ = ∑ _n : Fin 3 → Fin s, (1 : ℝ) := Finset.sum_congr rfl fun n _ => by
              rw [show Complex.I * (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ) =
                (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
          _ = (s : ℝ) ^ 3 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
                Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
      refine (integrableOn_const (C := 9 * (s : ℝ) ^ 3) (hs := hfinB.ne)).mono'
        ((((Complex.continuous_ofReal.measurable.comp hm_trP).aestronglyMeasurable.mul
          (((hDQ_cont.comp (continuous_fst.sub continuous_snd)).mul
            (Complex.continuous_ofReal.comp (hchi_cont.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_fst.sub continuous_snd).inner continuous_const)))).aestronglyMeasurable))
        ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with p hp
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs,
        show -Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ) =
          ((-⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hchi_b := unitCubeFourier_mem_Icc
        (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)
        (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
      rw [abs_of_nonneg hchi_b.1]
      calc |trP p.1 p.2| * (‖DQ (p.1 - p.2)‖ * unitCubeFourier (p.1 - p.2))
          ≤ 9 * ((s : ℝ) ^ 3 * 1) :=
            mul_le_mul (htrP_bd p.1 p.2) (mul_le_mul (hbd_DQ _) hchi_b.2 hchi_b.1 (by positivity))
              (mul_nonneg (norm_nonneg _) hchi_b.1) (by norm_num)
        _ = 9 * (s : ℝ) ^ 3 := by ring
    rw [← integral_finsetSum Finset.univ fun m _ => hint_m m]
    refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun p _ => ?_
    rw [← Finset.mul_sum]
    have hconj_DQ : ∑ m : Fin 3 → Fin s, Complex.exp (-Complex.I * (⟪p.1 - p.2, blockSincPt a₀ m⟫_ℝ : ℂ)) =
        starRingEnd ℂ (DQ (p.1 - p.2)) := by
      dsimp only [DQ]; rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj_DQ]
    have hmul_conj : DQ (p.1 - p.2) * starRingEnd ℂ (DQ (p.1 - p.2)) = ((‖DQ (p.1 - p.2)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    calc (trP p.1 p.2 : ℂ) * (DQ (p.1 - p.2) * (unitCubeFourier (p.1 - p.2) : ℂ)) *
            starRingEnd ℂ (DQ (p.1 - p.2))
        = (trP p.1 p.2 : ℂ) * (DQ (p.1 - p.2) * starRingEnd ℂ (DQ (p.1 - p.2))) *
            (unitCubeFourier (p.1 - p.2) : ℂ) := by ring
      _ = (trP p.1 p.2 : ℂ) * (‖DQ (p.1 - p.2)‖ : ℂ) ^ 2 * (unitCubeFourier (p.1 - p.2) : ℂ) := by
          rw [hmul_conj]; push_cast; rfl
  -- Analogously, `∫_{y ∈ Q} ∫_{x ∈ Q} ‖K(x - y)‖_{HS}²` has `(unitCubeFourier (p.1 - p.2))²`!
  have hQQ_fourier : ((∫ y in Q, ∫ x in Q, transverseKernelHSSq (x - y) : ℝ) : ℂ) =
      (((2 * π) ^ 6 : ℂ)⁻¹) *
        ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
          ((trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * (unitCubeFourier (p.1 - p.2)) ^ 2 : ℝ) : ℂ) := by
    have hinner_int : ∀ y : Vec3, IntegrableOn (fun x : Vec3 => transverseKernelHSSq (x - y)) Q volume := fun y =>
      ((continuous_transverseKernelHSSq.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
    have houter_int : IntegrableOn (fun y : Vec3 => ∫ x in Q, transverseKernelHSSq (x - y)) Q volume := by
      have hm_unc : StronglyMeasurable (Function.uncurry fun y x : Vec3 => transverseKernelHSSq (x - y)) :=
        (continuous_transverseKernelHSSq.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
      refine (integrableOn_const (C := π / 3) (hs := hQfin.ne)).mono'
        hm_unc.integral_prod_right.measurable.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => transverseKernelHSSq_nonneg _)]
      exact (setIntegral_le_integral (hK_int.comp_sub_right y)
        (Eventually.of_forall fun _ => transverseKernelHSSq_nonneg _)).trans_eq
        (by rw [integral_sub_right_eq_self, integral_transverseKernelHSSq])
    have hcomm_out := (Complex.ofRealCLM.integral_comp_comm houter_int).symm
    simp only [Complex.ofRealCLM_apply] at hcomm_out
    rw [hcomm_out]
    have hinner_C : ∀ y : Vec3,
        ((∫ x in Q, transverseKernelHSSq (x - y) : ℝ) : ℂ) =
          (((2 * π) ^ 6 : ℂ)⁻¹) *
            ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
              ((trP p.1 p.2 : ℂ) * (DQ (p.1 - p.2) * (unitCubeFourier (p.1 - p.2) : ℂ)) *
                Complex.exp (-Complex.I * (⟪p.1 - p.2, y⟫_ℝ : ℂ))) := fun y => by
      have hcomm_in := (Complex.ofRealCLM.integral_comp_comm (hinner_int y)).symm
      simp only [Complex.ofRealCLM_apply] at hcomm_in
      rw [hcomm_in]
      simp_rw [hK_fourier]
      rw [integral_const_mul]
      congr 1
      have hfinB : volume (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
      have hprod_int : Integrable (fun q : Vec3 × (Vec3 × Vec3) =>
          (trP q.2.1 q.2.2 : ℂ) * Complex.exp (Complex.I * (⟪q.2.1 - q.2.2, q.1 - y⟫_ℝ : ℂ)))
          ((volume.restrict Q).prod (volume.restrict (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π))) := by
        refine (integrableOn_const (C := (9 : ℝ)) (hs := hQfin.ne)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := hfinB.ne)) |>.mono'
          (((Complex.continuous_ofReal.measurable.comp (hm_trP.comp measurable_snd)).aestronglyMeasurable).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_inner (𝕜 := ℝ)).comp
                (((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).prodMk
                  (continuous_fst.sub continuous_const)))))).aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (⟪q.2.1 - q.2.2, q.1 - y⟫_ℝ : ℂ) =
            (⟪q.2.1 - q.2.2, q.1 - y⟫_ℝ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
        exact htrP_bd q.2.1 q.2.2
      have hrewrite_x : ∀ x : Vec3,
          (∫ k in Metric.ball (0 : Vec3) π, ∫ k' in Metric.ball (0 : Vec3) π,
            (trP k k' : ℂ) * Complex.exp (Complex.I * (⟪k - k', x - y⟫_ℝ : ℂ))) =
          ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
            (trP p.1 p.2 : ℂ) * Complex.exp (Complex.I * (⟪p.1 - p.2, x - y⟫_ℝ : ℂ)) := fun x => by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        refine (integral_prod (fun p : Vec3 × Vec3 =>
          (trP p.1 p.2 : ℂ) * Complex.exp (Complex.I * (⟪p.1 - p.2, x - y⟫_ℝ : ℂ))) ?_).symm
        refine (integrableOn_const (C := (9 : ℝ)) (hs := measure_ball_lt_top.ne)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)) |>.mono'
          (((Complex.continuous_ofReal.measurable.comp hm_trP).aestronglyMeasurable).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_fst.sub continuous_snd).inner continuous_const)))).aestronglyMeasurable)
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (⟪p.1 - p.2, x - y⟫_ℝ : ℂ) =
            (⟪p.1 - p.2, x - y⟫_ℝ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
        exact htrP_bd p.1 p.2
      change ∫ x in Q, ∫ k in Metric.ball (0 : Vec3) π, ∫ k' in Metric.ball (0 : Vec3) π,
          (trP k k' : ℂ) * Complex.exp (Complex.I * (⟪k - k', x - y⟫_ℝ : ℂ)) = _
      simp_rw [hrewrite_x]
      rw [integral_integral_swap hprod_int]
      refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun p _ => ?_
      have hfactor : (fun x : Vec3 => (trP p.1 p.2 : ℂ) *
            Complex.exp (Complex.I * (⟪p.1 - p.2, x - y⟫_ℝ : ℂ))) =
          fun x => ((trP p.1 p.2 : ℂ) * Complex.exp (-Complex.I * (⟪p.1 - p.2, y⟫_ℝ : ℂ))) *
            Complex.exp (Complex.I * (⟪p.1 - p.2, x⟫_ℝ : ℂ)) := by
        funext x
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
          ← Complex.exp_neg]
        have harg : -(Complex.I * (⟪p.1 - p.2, y⟫_ℝ : ℂ)) = -Complex.I * (⟪p.1 - p.2, y⟫_ℝ : ℂ) := by ring
        rw [harg]; ring
      rw [hfactor, integral_const_mul, setIntegral_blockCube_cexp a₀ s (p.1 - p.2)]
      dsimp only [DQ]; ring
    simp_rw [hinner_C]
    rw [integral_const_mul]
    congr 1
    have hfinB : volume (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    have hDQ_cont : Continuous DQ :=
      continuous_finsetSum _ fun n _ => Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
    have hchi_cont : Continuous unitCubeFourier :=
      continuous_finsetProd _ fun r _ => Real.continuous_sinc.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous).div_const 2)
    have hbd_DQ : ∀ κ : Vec3, ‖DQ κ‖ ≤ (s : ℝ) ^ 3 := fun κ => by
      calc ‖DQ κ‖ ≤ ∑ n : Fin 3 → Fin s, ‖Complex.exp (Complex.I * (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _n : Fin 3 → Fin s, (1 : ℝ) := Finset.sum_congr rfl fun n _ => by
            rw [show Complex.I * (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ) =
              (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
        _ = (s : ℝ) ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hprod_y : Integrable (fun q : Vec3 × (Vec3 × Vec3) =>
        (trP q.2.1 q.2.2 : ℂ) * (DQ (q.2.1 - q.2.2) * (unitCubeFourier (q.2.1 - q.2.2) : ℂ)) *
          Complex.exp (-Complex.I * (⟪q.2.1 - q.2.2, q.1⟫_ℝ : ℂ)))
        ((volume.restrict Q).prod (volume.restrict (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π))) := by
      have hmaj : Integrable (fun _ : Vec3 × (Vec3 × Vec3) => (1 : ℝ) * (9 * (s : ℝ) ^ 3))
          ((volume.prod volume).restrict (Q ×ˢ (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π))) := by
        rw [← Measure.prod_restrict]
        exact (integrableOn_const (C := (1 : ℝ)) (hs := hQfin.ne)).mul_prod
          (integrableOn_const (C := 9 * (s : ℝ) ^ 3) (hs := hfinB.ne))
      rw [Measure.prod_restrict]
      refine hmaj.mono'
        ((((Complex.continuous_ofReal.measurable.comp (hm_trP.comp measurable_snd)).aestronglyMeasurable.mul
          (((hDQ_cont.comp ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).mul
            (Complex.continuous_ofReal.comp (hchi_cont.comp ((continuous_fst.comp continuous_snd).sub
              (continuous_snd.comp continuous_snd))))).aestronglyMeasurable)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_inner (𝕜 := ℝ)).comp
              (((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).prodMk
                continuous_fst))))).aestronglyMeasurable))
        ?_
      filter_upwards [ae_restrict_mem (hQm.prod (measurableSet_ball.prod measurableSet_ball))] with q hq
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs,
        show -Complex.I * (⟪q.2.1 - q.2.2, q.1⟫_ℝ : ℂ) =
          ((-⟪q.2.1 - q.2.2, q.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
      have hchi_b := unitCubeFourier_mem_Icc
        (by simpa [Metric.mem_ball, dist_zero_right] using hq.2.1)
        (by simpa [Metric.mem_ball, dist_zero_right] using hq.2.2)
      rw [abs_of_nonneg hchi_b.1]
      calc |trP q.2.1 q.2.2| * (‖DQ (q.2.1 - q.2.2)‖ * unitCubeFourier (q.2.1 - q.2.2))
          ≤ 9 * ((s : ℝ) ^ 3 * 1) :=
            mul_le_mul (htrP_bd _ _) (mul_le_mul (hbd_DQ _) hchi_b.2 hchi_b.1 (by positivity))
              (mul_nonneg (norm_nonneg _) hchi_b.1) (by norm_num)
        _ = 9 * (s : ℝ) ^ 3 := by ring
    rw [integral_integral_swap hprod_y]
    refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun p _ => ?_
    rw [integral_const_mul]
    have hconj_F : ∫ y in Q, Complex.exp (-Complex.I * (⟪p.1 - p.2, y⟫_ℝ : ℂ)) =
        starRingEnd ℂ (DQ (p.1 - p.2)) * (unitCubeFourier (p.1 - p.2) : ℂ) := by
      have h1 := congrArg (starRingEnd ℂ) (setIntegral_blockCube_cexp a₀ s (p.1 - p.2))
      rw [← integral_conj, map_mul, Complex.conj_ofReal] at h1
      rw [← h1]
      refine setIntegral_congr_fun hQm fun y _ => ?_
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj_F]
    have hmul_conj : DQ (p.1 - p.2) * starRingEnd ℂ (DQ (p.1 - p.2)) = ((‖DQ (p.1 - p.2)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    calc (trP p.1 p.2 : ℂ) * (DQ (p.1 - p.2) * (unitCubeFourier (p.1 - p.2) : ℂ)) *
            (starRingEnd ℂ (DQ (p.1 - p.2)) * (unitCubeFourier (p.1 - p.2) : ℂ))
        = (trP p.1 p.2 : ℂ) * (DQ (p.1 - p.2) * starRingEnd ℂ (DQ (p.1 - p.2))) *
            (unitCubeFourier (p.1 - p.2) : ℂ) ^ 2 := by ring
      _ = (trP p.1 p.2 : ℂ) * (‖DQ (p.1 - p.2)‖ : ℂ) ^ 2 * (unitCubeFourier (p.1 - p.2) : ℂ) ^ 2 := by
          rw [hmul_conj]; push_cast; rfl
  -- Compare real parts!
  have hfinB : volume (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hDQ_cont : Continuous DQ :=
    continuous_finsetSum _ fun n _ => Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hchi_cont : Continuous unitCubeFourier :=
    continuous_finsetProd _ fun r _ => Real.continuous_sinc.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous).div_const 2)
  have hbd_DQ : ∀ κ : Vec3, ‖DQ κ‖ ≤ (s : ℝ) ^ 3 := fun κ => by
    calc ‖DQ κ‖ ≤ ∑ n : Fin 3 → Fin s, ‖Complex.exp (Complex.I * (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _n : Fin 3 → Fin s, (1 : ℝ) := Finset.sum_congr rfl fun n _ => by
          rw [show Complex.I * (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ) =
            (⟪κ, blockSincPt a₀ n⟫_ℝ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      _ = (s : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hint_g1 : IntegrableOn (fun p : Vec3 × Vec3 =>
      trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * unitCubeFourier (p.1 - p.2))
      (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) volume := by
    refine (integrableOn_const (C := 9 * ((s : ℝ) ^ 3) ^ 2) (hs := hfinB.ne)).mono'
      (((hm_trP.aestronglyMeasurable.mul ((hDQ_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2).aestronglyMeasurable).mul
        (hchi_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with p hp
    have hchi_b := unitCubeFourier_mem_Icc
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (htrP_nn _ _) (sq_nonneg _)) hchi_b.1)]
    have htr_le : trP p.1 p.2 ≤ 9 := (le_abs_self _).trans (htrP_bd _ _)
    have hdq_sq : ‖DQ (p.1 - p.2)‖ ^ 2 ≤ ((s : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd_DQ _) 2
    calc trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * unitCubeFourier (p.1 - p.2)
        ≤ 9 * ((s : ℝ) ^ 3) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul htr_le hdq_sq (sq_nonneg _) (by norm_num)) hchi_b.2 hchi_b.1 (by positivity)
      _ = 9 * ((s : ℝ) ^ 3) ^ 2 := mul_one _
  have hint_g2 : IntegrableOn (fun p : Vec3 × Vec3 =>
      trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * (unitCubeFourier (p.1 - p.2)) ^ 2)
      (Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π) volume := by
    refine (integrableOn_const (C := 9 * ((s : ℝ) ^ 3) ^ 2) (hs := hfinB.ne)).mono'
      (((hm_trP.aestronglyMeasurable.mul ((hDQ_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2).aestronglyMeasurable).mul
        ((hchi_cont.comp (continuous_fst.sub continuous_snd)).pow 2).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with p hp
    have hchi_b := unitCubeFourier_mem_Icc
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (htrP_nn _ _) (sq_nonneg _)) (sq_nonneg _))]
    have htr_le : trP p.1 p.2 ≤ 9 := (le_abs_self _).trans (htrP_bd _ _)
    have hdq_sq : ‖DQ (p.1 - p.2)‖ ^ 2 ≤ ((s : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd_DQ _) 2
    have hchi_sq : unitCubeFourier (p.1 - p.2) ^ 2 ≤ 1 := by nlinarith
    calc trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * unitCubeFourier (p.1 - p.2) ^ 2
        ≤ 9 * ((s : ℝ) ^ 3) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul htr_le hdq_sq (sq_nonneg _) (by norm_num)) hchi_sq (sq_nonneg _) (by positivity)
      _ = 9 * ((s : ℝ) ^ 3) ^ 2 := mul_one _
  have hgram_real : gramTraceR3 a₀ s =
      ((2 * π) ^ 6)⁻¹ * ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
        trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * unitCubeFourier (p.1 - p.2) := by
    have hc1 := Complex.ofRealCLM.integral_comp_comm hint_g1
    simp only [Complex.ofRealCLM_apply] at hc1
    rw [hc1] at hgram_fourier
    have h := congrArg Complex.re hgram_fourier
    have hfac : (((2 * π) ^ 6 : ℂ)⁻¹) = ((((2 * π) ^ 6)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hfac, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h
    exact h
  have hQQ_real : ∫ y in Q, ∫ x in Q, transverseKernelHSSq (x - y) =
      ((2 * π) ^ 6)⁻¹ * ∫ p in Metric.ball (0 : Vec3) π ×ˢ Metric.ball (0 : Vec3) π,
        trP p.1 p.2 * ‖DQ (p.1 - p.2)‖ ^ 2 * (unitCubeFourier (p.1 - p.2)) ^ 2 := by
    have hc2 := Complex.ofRealCLM.integral_comp_comm hint_g2
    simp only [Complex.ofRealCLM_apply] at hc2
    rw [hc2] at hQQ_fourier
    have h := congrArg Complex.re hQQ_fourier
    have hfac : (((2 * π) ^ 6 : ℂ)⁻¹) = ((((2 * π) ^ 6)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hfac, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h
    exact h
  have hlower : ∫ y in Q, ∫ x in Q, transverseKernelHSSq (x - y) ≤ gramTraceR3 a₀ s := by
    rw [hQQ_real, hgram_real]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_g2 hint_g1
      (measurableSet_ball.prod measurableSet_ball) fun p hp => ?_) (by positivity)
    have hchi_b := unitCubeFourier_mem_Icc
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
    have hsq_le : unitCubeFourier (p.1 - p.2) ^ 2 ≤ unitCubeFourier (p.1 - p.2) := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (htrP_nn _ _) (sq_nonneg _))
  exact ⟨by linarith, by linarith⟩

/-! #### Torus Transverse Kernel `K_L(z)` and Lemma 6.6(b) on `𝕋_L` -/

/-- Torus transverse projection kernel `K_L(z)_{ij} = L⁻³ ∑_{m ∈ torusBallModes L} P_⊥(κ_m)_{ij} e^{i ⟪κ_m, z⟫}`. -/
def torusTransverseKernel (L : ℕ) (z : Vec3) (i j : Fin 3) : ℂ :=
  ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
    ∑ m ∈ torusBallModes L,
      ((transverseProjMat (torusLatticeWaveVec L m) i j : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, z⟫_ℝ : ℂ))

lemma torusTransverseKernel_real (L : ℕ) (z : Vec3) (i j : Fin 3) :
    starRingEnd ℂ (torusTransverseKernel L z i j) = torusTransverseKernel L z i j := by
  unfold torusTransverseKernel
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_bij (fun m _ => -m) (fun m hm => neg_mem_torusBallModes hm)
    (fun a _ b _ h => neg_injective h)
    (fun m hm => ⟨-m, neg_mem_torusBallModes hm, neg_neg m⟩) fun m _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    torusLatticeWaveVec_neg, transverseProjMat_neg, inner_neg_left, Complex.ofReal_neg]
  congr 2; ring

lemma torusTransverseKernel_symm (L : ℕ) (z : Vec3) (i j : Fin 3) :
    torusTransverseKernel L z j i = torusTransverseKernel L z i j := by
  unfold torusTransverseKernel
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [transverseProjMat_symm]

lemma continuous_torusTransverseKernel (L : ℕ) (i j : Fin 3) :
    Continuous (fun z : Vec3 => torusTransverseKernel L z i j) := by
  unfold torusTransverseKernel
  refine continuous_const.mul (continuous_finsetSum _ fun m _ => continuous_const.mul ?_)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id)))

/-- Hilbert–Schmidt squared norm of `K_L(z)`: `‖K_L(z)‖_{HS}² = ∑_{i,j} ‖K_L(z)_{ij}‖²`. -/
def torusTransverseKernelHSSq (L : ℕ) (z : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖torusTransverseKernel L z i j‖ ^ 2

/-- Uniform pointwise bound on `K_L(z)` for all `L ≥ 4`: `‖K_L(z)_{ij}‖ ≤ π / 2`. -/
lemma norm_torusTransverseKernel_le {L : ℕ} (hL4 : 4 ≤ L) (z : Vec3) (i j : Fin 3) :
    ‖torusTransverseKernel L z i j‖ ≤ π / 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hcard : ((L : ℝ) ^ 3)⁻¹ * ((torusBallModes L).card : ℝ) ≤ π / 2 := by
    have h := (rhoMTorus_lt_pi hL4).le
    unfold rhoMTorus torusBallModeCount at h
    have hdiv : 2 * ((torusBallModes L).card : ℝ) / (L : ℝ) ^ 3 =
        2 * (((L : ℝ) ^ 3)⁻¹ * ((torusBallModes L).card : ℝ)) := by ring
    linarith
  unfold torusTransverseKernel
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ m ∈ torusBallModes L, ((transverseProjMat (torusLatticeWaveVec L m) i j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, z⟫_ℝ : ℂ))‖ ≤ ((torusBallModes L).card : ℝ) := by
    calc ‖∑ m ∈ torusBallModes L, _‖
        ≤ ∑ m ∈ torusBallModes L, ‖((transverseProjMat (torusLatticeWaveVec L m) i j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, z⟫_ℝ : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ torusBallModes L, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (⟪torusLatticeWaveVec L m, z⟫_ℝ : ℂ) =
              (⟪torusLatticeWaveVec L m, z⟫_ℝ : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          set k := torusLatticeWaveVec L m
          by_cases hk : k = 0
          · simp [transverseProjMat, hk]
          · unfold transverseProjMat; simp only [hk, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
            have h1 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
            have h2 : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
            have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
              rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
              nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte, ← sq]
              have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
              have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
                rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
                nlinarith [sq_abs (k i), abs_nonneg (k i)]
              rw [abs_of_nonneg (by linarith)]; linarith
            · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
                abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
              exact hprod_le
      _ = ((torusBallModes L).card : ℝ) := by simp
  calc ((L : ℝ) ^ 3)⁻¹ * ‖∑ m ∈ torusBallModes L, _‖
      ≤ ((L : ℝ) ^ 3)⁻¹ * ((torusBallModes L).card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ π / 2 := hcard

/-- Exact link between `FiniteModeModel.torusPhysField` and `torusTransverseKernel`:
for any `q : SincIdx L → ℝ`, `(B_q)_i(x) = ∑_{m, b} q(m, b) * K_L(x - (siteVec m + τ))_{i b}`. -/
theorem torusPhysField_eq_sum_kernel {L : ℕ} (hL : Odd L) (τ : Vec3) (q : SincIdx L → ℝ)
    (x : Vec3) (i : Fin 3) :
    torusPhysField L τ q x i =
      ∑ m : Fin 3 → Fin L, ∑ b : Fin 3,
        (q (m, b) : ℂ) * torusTransverseKernel L (x - (siteVec m + τ)) i b := by
  have hLpos : 0 < L := by rcases hL with ⟨M, rfl⟩; positivity
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hpowL : (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
      ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hLr,
      show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hLr.le]
    norm_cast
  unfold torusPhysField sincToModeVec torusTransverseKernel
  simp_rw [Matrix.mulVec, dotProduct, torusFieldDFT, torusPlaneWave, torusDFTMatrix, Fintype.sum_prod_type]
  -- Collapse the `a = b` sum inside `sincToModeVec`!
  have hinner : ∀ (k : cubicModes L) (a : Fin 3),
      (∑ m : Fin 3 → Fin L, ∑ b : Fin 3,
        (if a = b then (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ)) else 0) * (q (m, b) : ℂ))
      = ∑ m : Fin 3 → Fin L,
          (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ)) * (q (m, a) : ℂ) := by
    intro k a
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  simp_rw [hinner]
  -- Swap sums: `k ∈ cubicModes L` filtered by `torusBallModes L` equals `m ∈ torusBallModes L`!
  have hsub : torusBallModes L ⊆ cubicModes L := torusBallModes_subset_cubicModes hL
  have hsum_k : (∑ k : cubicModes L,
      if k.1 ∈ torusBallModes L then
        ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ))) *
          ∑ b : Fin 3, ((transverseProjMat (torusLatticeWaveVec L k.1) i b : ℝ) : ℂ) *
            ∑ m : Fin 3 → Fin L, (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ)) * (q (m, b) : ℂ)
      else 0)
      = ∑ k ∈ torusBallModes L,
          ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
            ∑ m : Fin 3 → Fin L, ∑ b : Fin 3,
              (q (m, b) : ℂ) *
                (((transverseProjMat (torusLatticeWaveVec L k) i b : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k, x - (siteVec m + τ)⟫_ℝ : ℂ))) := by
    rw [Finset.univ_eq_attach, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k.1)
      (fun k hk => (Finset.mem_filter.1 hk).2)
      (fun a _ b _ h => Subtype.ext h)
      (fun k hk => ⟨⟨k, hsub hk⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hk⟩, rfl⟩)
      fun k _ => ?_
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
    have hexp_sub : Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x - (siteVec m + τ)⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [inner_sub_right, Complex.ofReal_sub]; ring
    rw [hexp_sub]
    calc ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ))) *
            (((transverseProjMat (torusLatticeWaveVec L k.1) i b : ℝ) : ℂ) *
              ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ)) * (q (m, b) : ℂ)))
        = ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((q (m, b) : ℂ) * (((transverseProjMat (torusLatticeWaveVec L k.1) i b : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k.1, x⟫_ℝ : ℂ)) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k.1, siteVec m + τ⟫_ℝ : ℂ))))) := by ring
      _ = _ := by rw [hpowL]
  rw [hsum_k]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Pointwise `L → ∞` convergence of `torusTransverseKernel L z i j` to `transverseKernelInt z i j`
via `CoherentBound.tendsto_torusBall_riemannSum`. -/
theorem tendsto_torusTransverseKernel (z : Vec3) (i j : Fin 3) :
    Tendsto (fun L : ℕ => torusTransverseKernel L z i j) atTop (nhds (transverseKernelInt z i j)) := by
  have hpi := pi_pos
  let g : Vec3 → ℂ := fun k =>
    ((Fourier.transverseProjMat k i j : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))
  have hg_bdd : ∀ k : Vec3, k ≠ 0 → ‖k‖ < π → ‖g k‖ ≤ 1 := fun k hk _ => by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (⟪k, z⟫_ℝ : ℂ) = (⟪k, z⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    unfold Fourier.transverseProjMat; simp only [hk, ↓reduceIte]
    have h1 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i
    have h2 : |k j| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j
    have hprod_le : |k i * k j| / ‖k‖ ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2), abs_mul]
      nlinarith [abs_nonneg (k i), abs_nonneg (k j)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]
      have hnn : 0 ≤ (k i) ^ 2 / ‖k‖ ^ 2 := by positivity
      have hle1 : (k i) ^ 2 / ‖k‖ ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos (norm_pos_iff.2 hk) 2)]
        nlinarith [sq_abs (k i), abs_nonneg (k i)]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp only [hij, ↓reduceIte, zero_sub, abs_neg, abs_div,
        abs_of_pos (pow_pos (norm_pos_iff.2 hk) 2)]
      exact hprod_le
  have hg_cont : ∀ k : Vec3, k ≠ 0 → ‖k‖ < π → ContinuousAt g k := fun k hk _ => by
    have hP_cont : ContinuousAt (fun v : Vec3 => Fourier.transverseProjMat v i j) k := by
      have hev : (fun v : Vec3 => Fourier.transverseProjMat v i j) =ᶠ[nhds k]
          fun v => (if i = j then (1 : ℝ) else 0) - v i * v j / ‖v‖ ^ 2 := by
        filter_upwards [isOpen_ne.mem_nhds hk] with v hv
        simp [Fourier.transverseProjMat, hv]
      refine ContinuousAt.congr ?_ hev.symm
      exact continuousAt_const.sub ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt)).div
        ((continuous_norm.pow 2).continuousAt) (pow_ne_zero 2 (norm_ne_zero_iff.2 hk)))
    exact (Complex.continuous_ofReal.continuousAt.comp hP_cont).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp (continuous_id.inner continuous_const).continuousAt)))
  have hriem := (tendsto_torusBall_riemannSum (E := ℂ) (M := 1) zero_le_one hg_bdd hg_cont).const_mul
    (((2 * π) ^ 3 : ℂ)⁻¹)
  refine hriem.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL1
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  unfold torusTransverseKernel
  rw [Complex.real_smul]
  have hfac : (((2 * π) ^ 3 : ℂ)⁻¹) * (((2 * π / (L : ℝ)) ^ 3 : ℝ) : ℂ) = ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [hpi.ne', hLr.ne']
  rw [← mul_assoc, hfac]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [g]
  change ((Fourier.transverseProjMat (torusLatticeWaveVec L m) i j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪torusLatticeWaveVec L m, z⟫_ℝ : ℂ)) = _
  rw [fourier_transverseProjMat_eq]

/-- Torus Gram trace `tr G_Q^{(L)} = ∑_{m ∈ (Fin s)³} ∫_{x ∈ blockCube a₀ s} ‖K_L(x - blockSincPt a₀ m)‖_{HS}² dx`. -/
def gramTraceTorus (L : ℕ) (a₀ : Vec3) (s : ℕ) : ℝ :=
  ∑ m : Fin 3 → Fin s, ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - blockSincPt a₀ m)

/-- Exact torus integral of `‖K_L(z)‖_{HS}²` over a fundamental domain `(0, L)³`: equals `rhoMTorus L`. -/
theorem integral_torusTransverseKernelHSSq {L : ℕ} (hL : 0 < L) :
    ∫ z in openOriginCube (L : ℝ), torusTransverseKernelHSSq L z = rhoMTorus L := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold torusTransverseKernelHSSq
  have hint_ij : ∀ i j : Fin 3,
      IntegrableOn (fun z : Vec3 => ‖torusTransverseKernel L z i j‖ ^ 2) (openOriginCube (L : ℝ)) volume := fun i j =>
    (((continuous_torusTransverseKernel L i j).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ => hint_ij _ j]
  -- Evaluate each `(i, j)` integral by orthogonality of `torusPlaneWave` on `(0, L)³`!
  have hterm : ∀ i j : Fin 3,
      ∫ z in openOriginCube (L : ℝ), ‖torusTransverseKernel L z i j‖ ^ 2 =
        ((L : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes L, (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 := fun i j => by
    have hC : ((∫ z in openOriginCube (L : ℝ), ‖torusTransverseKernel L z i j‖ ^ 2 : ℝ) : ℂ) =
        ((((L : ℝ) ^ 3)⁻¹ * ∑ m ∈ torusBallModes L, (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 : ℝ) : ℂ) := by
      have hcomm := (Complex.ofRealCLM.integral_comp_comm (hint_ij i j)).symm
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]
      have hsq_pt : ∀ z : Vec3, ((‖torusTransverseKernel L z i j‖ ^ 2 : ℝ) : ℂ) =
          ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ∑ m ∈ torusBallModes L, ∑ n ∈ torusBallModes L,
            ((transverseProjMat (torusLatticeWaveVec L m) i j *
              transverseProjMat (torusLatticeWaveVec L n) i j : ℝ) : ℂ) *
              (starRingEnd ℂ (torusPlaneWave L n z) * torusPlaneWave L m z) := fun z => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold torusTransverseKernel torusPlaneWave
        rw [map_mul, Complex.conj_ofReal, map_sum, mul_mul_mul_comm, Finset.sum_mul]
        have hpow : ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) =
            ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ((((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              (((L : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) := by
          congr 1
          rw [← Complex.ofReal_mul, ← Real.rpow_add hLr,
            show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hLr.le]
          norm_cast
        rw [hpow, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, Complex.conj_ofReal, map_mul, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [hsq_pt]
      rw [integral_const_mul]
      have hint_mn : ∀ m n : Fin 3 → ℤ,
          IntegrableOn (fun z : Vec3 => ((transverseProjMat (torusLatticeWaveVec L m) i j *
            transverseProjMat (torusLatticeWaveVec L n) i j : ℝ) : ℂ) *
            (starRingEnd ℂ (torusPlaneWave L n z) * torusPlaneWave L m z))
            (openOriginCube (L : ℝ)) volume := fun m n => by
        have hcont : Continuous (fun z : Vec3 => ((transverseProjMat (torusLatticeWaveVec L m) i j *
            transverseProjMat (torusLatticeWaveVec L n) i j : ℝ) : ℂ) *
            (starRingEnd ℂ (torusPlaneWave L n z) * torusPlaneWave L m z)) := by
          unfold torusPlaneWave
          refine continuous_const.mul ((Complex.continuous_conj.comp (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id)))))).mul (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id))))))
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set
          (openBox_subset_closedBox _ _)
      rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hint_mn m n]
      simp_rw [integral_finsetSum _ fun n _ => hint_mn _ n, integral_const_mul,
        torusPlaneWave_orthonormal_box hL]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_eq_single m]
      · simp [sq]
      · intro n _ hnm; simp [hnm]
      · intro hm'; exact (hm' hm).elim
    exact Complex.ofReal_inj.1 hC
  simp_rw [hterm, ← Finset.mul_sum]
  have htr2 : ∀ m ∈ torusBallModes L,
      ∑ i : Fin 3, ∑ j : Fin 3, (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 = 2 := fun m hm => by
    have hne : torusLatticeWaveVec L m ≠ 0 := by
      intro h0
      apply (mem_torusBallModes.1 hm).1; ext r
      have hr := congrArg (fun v : Vec3 => v r) h0
      simp only [torusLatticeWaveVec, PiLp.smul_apply, smul_eq_mul, intVec_apply, PiLp.zero_apply,
        mul_eq_zero] at hr
      have hcoeff : (2 * π / (L : ℝ)) ≠ 0 := by positivity
      exact_mod_cast hr.resolve_left hcoeff
    exact transverseProjMat_hs_sq hne
  have hsum_eq : ∑ m ∈ torusBallModes L, ∑ i : Fin 3, ∑ j : Fin 3,
        (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 = 2 * ((torusBallModes L).card : ℝ) := by
    calc ∑ m ∈ torusBallModes L, ∑ i : Fin 3, ∑ j : Fin 3,
            (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2
        = ∑ _m ∈ torusBallModes L, (2 : ℝ) := Finset.sum_congr rfl fun m hm => htr2 m hm
      _ = 2 * ((torusBallModes L).card : ℝ) := by simp [mul_comm]
  have hswap : ∑ i : Fin 3, ∑ j : Fin 3, ∑ m ∈ torusBallModes L,
        (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 =
      ∑ m ∈ torusBallModes L, ∑ i : Fin 3, ∑ j : Fin 3,
        (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ m ∈ torusBallModes L,
            (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2
        = ∑ i : Fin 3, ∑ m ∈ torusBallModes L, ∑ j : Fin 3,
            (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ torusBallModes L, ∑ i : Fin 3, ∑ j : Fin 3,
            (transverseProjMat (torusLatticeWaveVec L m) i j) ^ 2 := Finset.sum_comm
  rw [hswap, hsum_eq]
  unfold rhoMTorus torusBallModeCount
  ring

/-- **Lemma 6.6(b) on `𝕋_L` (`lem:gram`(b), upper bound)**:
for `0 < s ≤ L`, `0 ≤ rhoMTorus L * s³ - gramTraceTorus L a₀ s` (and `gramTraceTorus` dominates
the torus `Q × Q` Hilbert–Schmidt integral `∫_Q ∫_Q ‖K_L(x - y)‖_{HS}²`). -/
theorem paperI_lemma_6_6_b_torus {L s : ℕ} (hL : 0 < L) (hsL : s ≤ L) (a₀ : Vec3) :
    gramTraceTorus L a₀ s ≤ rhoMTorus L * (s : ℝ) ^ 3 ∧
    ∫ y in blockCube a₀ s, ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - y) ≤
      gramTraceTorus L a₀ s := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsrL : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsL
  -- Periodicity of `torusTransverseKernelHSSq L` modulo `L ℤ³` gives `∫_{blockCube a₀ s} K_L(x - b) ≤ rhoMTorus L`!
  have hper_1d : ∀ (z : Vec3) (r : Fin 3) (n : ℤ),
      torusTransverseKernelHSSq L (z + ((n : ℝ) * (L : ℝ)) • stdBasis r) = torusTransverseKernelHSSq L z := by
    intro z r n
    unfold torusTransverseKernelHSSq torusTransverseKernel
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2; congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [inner_add_right, inner_smul_right, inner_stdBasis_right, Complex.ofReal_add, mul_add,
      Complex.exp_add]
    have h1 : Complex.exp (Complex.I * (((n : ℝ) * (L : ℝ) * torusLatticeWaveVec L m r : ℝ) : ℂ)) = 1 := by
      have hval : (n : ℝ) * (L : ℝ) * torusLatticeWaveVec L m r = ((n * m r : ℤ) : ℝ) * (2 * π) := by
        simp only [torusLatticeWaveVec, PiLp.smul_apply, smul_eq_mul, intVec_apply]
        push_cast; field_simp [hLr.ne']
      rw [hval]
      have harg : Complex.I * ((((n * m r : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) =
          ((n * m r : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  have hper_int : ∀ (b : Vec3),
      ∫ x in openBox (fun r => b r) (fun r => b r + (L : ℝ)), torusTransverseKernelHSSq L x = rhoMTorus L := by
    intro b
    rw [← integral_torusTransverseKernelHSSq hL]
    have hcont : Continuous (torusTransverseKernelHSSq L) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_torusTransverseKernel L i j).norm.pow 2
    -- Apply 1D periodicity coordinate-by-coordinate via Fubini on `ℝ³`!
    have hstep : ∀ (a : Fin 3 → ℝ) (r : Fin 3) (c : ℝ),
        ∫ x in openBox a (fun j => a j + (L : ℝ)), torusTransverseKernelHSSq L x =
          ∫ x in openBox (Function.update a r c) (fun j => Function.update a r c j + (L : ℝ)),
            torusTransverseKernelHSSq L x := by
      intro a r c
      let eVec : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Vec3 :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) r).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      have hmp : MeasurePreserving eVec (volume.prod volume) volume :=
        (PiLp.volume_preserving_toLp (Fin 3)).comp
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) r).symm
      let Bperp : Set (Fin 2 → ℝ) := Set.univ.pi fun k : Fin 2 => Ioo (a (r.succAbove k)) (a (r.succAbove k) + (L : ℝ))
      have hpre1 : eVec ⁻¹' openBox a (fun j => a j + (L : ℝ)) = Ioo (a r) (a r + (L : ℝ)) ×ˢ Bperp := by
        ext ⟨s, y⟩
        simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
        constructor
        · intro h
          refine ⟨by simpa [eVec] using h r, fun k => by simpa [eVec] using h (r.succAbove k)⟩
        · rintro ⟨hs, hy⟩ j
          refine r.succAboveCases ?_ ?_ j
          · simpa [eVec] using hs
          · intro k; simpa [eVec] using hy k
      have hpre2 : eVec ⁻¹' openBox (Function.update a r c) (fun j => Function.update a r c j + (L : ℝ)) =
          Ioo c (c + (L : ℝ)) ×ˢ Bperp := by
        ext ⟨s, y⟩
        simp only [mem_preimage, openBox, mem_ofPred_eq, mem_prod, mem_Ioo, Bperp, Set.mem_univ_pi]
        constructor
        · intro h
          refine ⟨by simpa [eVec] using h r, fun k => by
            simpa [eVec, Function.update_of_ne (Fin.succAbove_ne r k)] using h (r.succAbove k)⟩
        · rintro ⟨hs, hy⟩ j
          refine r.succAboveCases ?_ ?_ j
          · simpa [eVec] using hs
          · intro k; simpa [eVec, Function.update_of_ne (Fin.succAbove_ne r k)] using hy k
      have hint1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => torusTransverseKernelHSSq L (eVec p))
          ((volume.restrict (Ioo (a r) (a r + (L : ℝ)))).prod (volume.restrict Bperp)) := by
        rw [Measure.prod_restrict, ← hpre1]
        have hbox : IntegrableOn (torusTransverseKernelHSSq L) (openBox a (fun j => a j + (L : ℝ))) volume :=
          (hcont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
        exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb eVec.measurableEmbedding).2 hbox
      have hint2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => torusTransverseKernelHSSq L (eVec p))
          ((volume.restrict (Ioo c (c + (L : ℝ)))).prod (volume.restrict Bperp)) := by
        rw [Measure.prod_restrict, ← hpre2]
        have hbox : IntegrableOn (torusTransverseKernelHSSq L)
            (openBox (Function.update a r c) (fun j => Function.update a r c j + (L : ℝ))) volume :=
          (hcont.continuousOn.integrableOn_compact (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
        exact ((hmp.restrict_preimage (measurableSet_openBox _ _)).integrable_comp_emb eVec.measurableEmbedding).2 hbox
      rw [← hmp.setIntegral_preimage_emb eVec.measurableEmbedding, hpre1,
        ← hmp.setIntegral_preimage_emb eVec.measurableEmbedding, hpre2,
        ← Measure.prod_restrict, ← Measure.prod_restrict,
        integral_prod_symm _ hint1, integral_prod_symm _ hint2]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun y _ => ?_
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : a r ≤ a r + (L : ℝ)),
        ← intervalIntegral.integral_of_le (by linarith : c ≤ c + (L : ℝ))]
      have hper_s : Function.Periodic (fun s : ℝ => torusTransverseKernelHSSq L (eVec (s, y))) (L : ℝ) := fun s => by
        have hvec : eVec (s + (L : ℝ), y) = eVec (s, y) + ((1 : ℤ) * (L : ℝ)) • stdBasis r := by
          ext j
          simp only [eVec, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
            MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            stdBasis_apply, Int.cast_one, one_mul]
          refine r.succAboveCases ?_ ?_ j
          · simp
          · intro k; simp
        dsimp only
        rw [hvec, hper_1d]
      exact (hper_s.intervalIntegral_add_eq (a r) c)
    have h0 := hstep (fun _ => 0) 0 (b 0)
    have h1 := hstep (Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 (b 0)) 1 (b 1)
    have h2 := hstep (Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 (b 0)) 1 (b 1)) 2 (b 2)
    have hupd : Function.update (Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 (b 0)) 1 (b 1)) 2 (b 2) = b := by
      ext j; fin_cases j <;> simp
    rw [hupd] at h2
    have h0_eq : openBox (fun _ : Fin 3 => (0 : ℝ)) (fun _ => (0 : ℝ) + (L : ℝ)) = openOriginCube (L : ℝ) := by
      ext x; simp [openOriginCube, openOriginCubeD, openBox]
    rw [h0_eq] at h0
    exact ((h0.trans h1).trans h2).symm
  -- Part 1 (upper bound `gramTraceTorus L a₀ s ≤ rhoMTorus L * s³`):
  have hupper : gramTraceTorus L a₀ s ≤ rhoMTorus L * (s : ℝ) ^ 3 := by
    unfold gramTraceTorus
    have hcont : Continuous (torusTransverseKernelHSSq L) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_torusTransverseKernel L i j).norm.pow 2
    calc ∑ m : Fin 3 → Fin s, ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - blockSincPt a₀ m)
        ≤ ∑ m : Fin 3 → Fin s, rhoMTorus L := Finset.sum_le_sum fun m _ => by
          have hsub : blockCube a₀ s ⊆ openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)) := by
            intro x hx r
            have hr := (mem_blockCube_iff a₀ s x).1 hx r
            exact ⟨hr.1, lt_of_lt_of_le hr.2 (by linarith)⟩
          have hbox_int : IntegrableOn (fun x : Vec3 => torusTransverseKernelHSSq L (x - blockSincPt a₀ m))
              (openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ))) volume :=
            ((hcont.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
              (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
          have hle := setIntegral_mono_set hbox_int
            (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            hsub.eventuallyLE
          have hshift : ∫ x in openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)),
                torusTransverseKernelHSSq L (x - blockSincPt a₀ m) = rhoMTorus L := by
            have hmp := measurePreserving_sub_right (volume : Measure Vec3) (blockSincPt a₀ m)
            have hpre : (fun x : Vec3 => x - blockSincPt a₀ m) ⁻¹'
                openBox (fun r => (a₀ - blockSincPt a₀ m) r) (fun r => (a₀ - blockSincPt a₀ m) r + (L : ℝ)) =
                openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)) := by
              ext x; simp only [mem_preimage, openBox, mem_ofPred_eq, PiLp.sub_apply]
              refine forall_congr' fun r => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
                fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
            rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_subRight _)]
            exact hper_int (a₀ - blockSincPt a₀ m)
          exact hle.trans_eq hshift
      _ = rhoMTorus L * (s : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]; ring
  -- Part 2 (finite-sum `D_Q · χ̂₁` comparison `∫_Q ∫_Q ‖K_L(x - y)‖² ≤ gramTraceTorus`):
  let trPL : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ := fun k k' =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      transverseProjMat (torusLatticeWaveVec L k) i j * transverseProjMat (torusLatticeWaveVec L k') i j
  have htrPL_nn : ∀ k k', 0 ≤ trPL k k' := fun k k' =>
    transverseProjMat_trace_prod_nonneg _ _
  have hKL_exp : ∀ z : Vec3, ((torusTransverseKernelHSSq L z : ℝ) : ℂ) =
      ((((L : ℝ) ^ 6)⁻¹ : ℝ) : ℂ) *
        ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
          (trPL k k' : ℂ) * Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', z⟫_ℝ : ℂ)) := by
    intro z
    unfold torusTransverseKernelHSSq
    rw [Complex.ofReal_sum]
    have hentry : ∀ i j : Fin 3, ((‖torusTransverseKernel L z i j‖ ^ 2 : ℝ) : ℂ) =
        ((((L : ℝ) ^ 6)⁻¹ : ℝ) : ℂ) *
          ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
            ((transverseProjMat (torusLatticeWaveVec L k) i j *
              transverseProjMat (torusLatticeWaveVec L k') i j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', z⟫_ℝ : ℂ)) := fun i j => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold torusTransverseKernel
      rw [map_mul, Complex.conj_ofReal, map_sum, mul_mul_mul_comm]
      have hpow6 : ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ((((L : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) = ((((L : ℝ) ^ 6)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; field_simp [hLr.ne']
      rw [hpow6]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_sub_left, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
      push_cast; ring_nf
    simp_rw [Complex.ofReal_sum, hentry, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := torusBallModes L)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := torusBallModes L)]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp only [trPL, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  let DQ : Vec3 → ℂ := fun κ => ∑ m : Fin 3 → Fin s, Complex.exp (Complex.I * (⟪κ, blockSincPt a₀ m⟫_ℝ : ℂ))
  have hgram_eq : gramTraceTorus L a₀ s =
      ((L : ℝ) ^ 6)⁻¹ * ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
        trPL k k' * ‖DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')‖ ^ 2 *
          unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') := by
    have hC : ((gramTraceTorus L a₀ s : ℝ) : ℂ) =
        (((((L : ℝ) ^ 6)⁻¹ * ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
          trPL k k' * ‖DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')‖ ^ 2 *
            unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℝ)) : ℂ) := by
      unfold gramTraceTorus
      rw [Complex.ofReal_sum]
      have hterm : ∀ m : Fin 3 → Fin s,
          ((∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - blockSincPt a₀ m) : ℝ) : ℂ) =
            ((((L : ℝ) ^ 6)⁻¹ : ℝ) : ℂ) * ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
              (trPL k k' : ℂ) * (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
                (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ)) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
                  blockSincPt a₀ m⟫_ℝ : ℂ)) := fun m => by
        have hcont : Continuous (fun x : Vec3 => torusTransverseKernelHSSq L (x - blockSincPt a₀ m)) :=
          (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            (continuous_torusTransverseKernel L i j).norm.pow 2).comp (continuous_id.sub continuous_const)
        have hint_m : IntegrableOn (fun x : Vec3 => torusTransverseKernelHSSq L (x - blockSincPt a₀ m))
            (blockCube a₀ s) volume :=
          integrableOn_openCube_of_continuous hcont (blockCenter a₀ s) (s : ℝ)
        have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_m).symm
        simp only [Complex.ofRealCLM_apply] at hcomm
        rw [hcomm]
        simp_rw [hKL_exp]
        rw [integral_const_mul]
        congr 1
        have hint_kk : ∀ k k' : Fin 3 → ℤ,
            IntegrableOn (fun x : Vec3 => (trPL k k' : ℂ) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
                x - blockSincPt a₀ m⟫_ℝ : ℂ))) (blockCube a₀ s) volume := fun k k' =>
          integrableOn_openCube_of_continuous (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner
              (continuous_id.sub continuous_const)))))) (blockCenter a₀ s) (s : ℝ)
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint_kk k k']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun k' _ => hint_kk k k']
        refine Finset.sum_congr rfl fun k' _ => ?_
        have hfac : (fun x : Vec3 => (trPL k k' : ℂ) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
                x - blockSincPt a₀ m⟫_ℝ : ℂ))) =
            fun x => ((trPL k k' : ℂ) *
              Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
                blockSincPt a₀ m⟫_ℝ : ℂ))) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', x⟫_ℝ : ℂ)) := by
          funext x
          rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
            ← Complex.exp_neg, show -(Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
              blockSincPt a₀ m⟫_ℝ : ℂ)) = -Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
                blockSincPt a₀ m⟫_ℝ : ℂ) by ring]
          ring
        rw [hfac, integral_const_mul, setIntegral_blockCube_cexp a₀ s _]
        dsimp only [DQ]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      push_cast
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [← Finset.mul_sum]
      have hconj_DQ : ∑ m : Fin 3 → Fin s,
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k',
              blockSincPt a₀ m⟫_ℝ : ℂ)) =
          starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) := by
        dsimp only [DQ]; rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj_DQ]
      have hmul_conj : DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
            starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) =
          ((‖DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (trPL k k' : ℂ) * (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
              (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ)) *
              starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k'))
          = (trPL k k' : ℂ) * (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
              starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k'))) *
              (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ) := by ring
        _ = _ := by rw [hmul_conj]; push_cast; rfl
    exact Complex.ofReal_inj.1 hC
  have hQQ_eq : ∫ y in blockCube a₀ s, ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - y) =
      ((L : ℝ) ^ 6)⁻¹ * ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
        trPL k k' * ‖DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')‖ ^ 2 *
          (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) ^ 2 := by
    have hcontK : Continuous (torusTransverseKernelHSSq L) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_torusTransverseKernel L i j).norm.pow 2
    have houter_int : IntegrableOn (fun y : Vec3 => ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - y))
        (blockCube a₀ s) volume := by
      have hm_unc : StronglyMeasurable (Function.uncurry fun y x : Vec3 => torusTransverseKernelHSSq L (x - y)) :=
        (hcontK.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
      refine (integrableOn_const (C := rhoMTorus L) (hs := (volume_openCube_lt_top _ _).ne)).mono'
        hm_unc.integral_prod_right.measurable.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      have hnn : ∀ z : Vec3, 0 ≤ torusTransverseKernelHSSq L z := fun _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => hnn _)]
      have hsub : blockCube a₀ s ⊆ openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)) := by
        intro x hx r
        have hr := (mem_blockCube_iff a₀ s x).1 hx r
        exact ⟨hr.1, lt_of_lt_of_le hr.2 (by linarith)⟩
      have hbox_int : IntegrableOn (fun x : Vec3 => torusTransverseKernelHSSq L (x - y))
          (openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ))) volume :=
        ((hcontK.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBox _ _)).mono_set (openBox_subset_closedBox _ _)
      have hle := setIntegral_mono_set hbox_int
        (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hsub.eventuallyLE
      have hshift : ∫ x in openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)),
            torusTransverseKernelHSSq L (x - y) = rhoMTorus L := by
        have hmp := measurePreserving_sub_right (volume : Measure Vec3) y
        have hpre : (fun x : Vec3 => x - y) ⁻¹'
            openBox (fun r => (a₀ - y) r) (fun r => (a₀ - y) r + (L : ℝ)) =
            openBox (fun r => a₀ r) (fun r => a₀ r + (L : ℝ)) := by
          ext x; simp only [mem_preimage, openBox, mem_ofPred_eq, PiLp.sub_apply]
          refine forall_congr' fun r => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
        rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_subRight _)]
        exact hper_int (a₀ - y)
      exact hle.trans_eq hshift
    have hC : ((∫ y in blockCube a₀ s, ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - y) : ℝ) : ℂ) =
        (((((L : ℝ) ^ 6)⁻¹ * ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
          trPL k k' * ‖DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')‖ ^ 2 *
            (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) ^ 2 : ℝ)) : ℂ) := by
      have hcomm_out := (Complex.ofRealCLM.integral_comp_comm houter_int).symm
      simp only [Complex.ofRealCLM_apply] at hcomm_out
      rw [hcomm_out]
      have hinner_y : ∀ y : Vec3,
          ((∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - y) : ℝ) : ℂ) =
            ((((L : ℝ) ^ 6)⁻¹ : ℝ) : ℂ) * ∑ k ∈ torusBallModes L, ∑ k' ∈ torusBallModes L,
              (trPL k k' : ℂ) * (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
                (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ)) *
                Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', y⟫_ℝ : ℂ)) := fun y => by
        have hcont_y : Continuous (fun x : Vec3 => torusTransverseKernelHSSq L (x - y)) :=
          hcontK.comp (continuous_id.sub continuous_const)
        have hint_y : IntegrableOn (fun x : Vec3 => torusTransverseKernelHSSq L (x - y))
            (blockCube a₀ s) volume :=
          integrableOn_openCube_of_continuous hcont_y (blockCenter a₀ s) (s : ℝ)
        have hcomm_in := (Complex.ofRealCLM.integral_comp_comm hint_y).symm
        simp only [Complex.ofRealCLM_apply] at hcomm_in
        rw [hcomm_in]
        simp_rw [hKL_exp]
        rw [integral_const_mul]
        congr 1
        have hint_kk : ∀ k k' : Fin 3 → ℤ,
            IntegrableOn (fun x : Vec3 => (trPL k k' : ℂ) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', x - y⟫_ℝ : ℂ)))
              (blockCube a₀ s) volume := fun k k' =>
          integrableOn_openCube_of_continuous (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner
              (continuous_id.sub continuous_const)))))) (blockCenter a₀ s) (s : ℝ)
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint_kk k k']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun k' _ => hint_kk k k']
        refine Finset.sum_congr rfl fun k' _ => ?_
        have hfac : (fun x : Vec3 => (trPL k k' : ℂ) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', x - y⟫_ℝ : ℂ))) =
            fun x => ((trPL k k' : ℂ) *
              Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', y⟫_ℝ : ℂ))) *
              Complex.exp (Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', x⟫_ℝ : ℂ)) := by
          funext x
          rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
            ← Complex.exp_neg, show -(Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', y⟫_ℝ : ℂ)) =
              -Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', y⟫_ℝ : ℂ) by ring]
          ring
        rw [hfac, integral_const_mul, setIntegral_blockCube_cexp a₀ s _]
        dsimp only [DQ]; ring
      simp_rw [hinner_y]
      rw [integral_const_mul]
      push_cast
      congr 1
      have hint_ykk : ∀ k k' : Fin 3 → ℤ,
          IntegrableOn (fun y : Vec3 => (trPL k k' : ℂ) *
            (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
              (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ)) *
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', y⟫_ℝ : ℂ)))
            (blockCube a₀ s) volume := fun k k' =>
        integrableOn_openCube_of_continuous (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))))
          (blockCenter a₀ s) (s : ℝ)
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint_ykk k k']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun k' _ => hint_ykk k k']
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [integral_const_mul]
      have hconj_F : ∫ y in blockCube a₀ s,
            Complex.exp (-Complex.I * (⟪torusLatticeWaveVec L k - torusLatticeWaveVec L k', y⟫_ℝ : ℂ)) =
          starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) *
            (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ) := by
        have h1 := congrArg (starRingEnd ℂ)
          (setIntegral_blockCube_cexp a₀ s (torusLatticeWaveVec L k - torusLatticeWaveVec L k'))
        rw [← integral_conj, map_mul, Complex.conj_ofReal] at h1
        rw [← h1]
        refine setIntegral_congr_fun (measurableSet_openCube _ _) fun y _ => ?_
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj_F]
      have hmul_conj : DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
            starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) =
          ((‖DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (trPL k k' : ℂ) * (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
              (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ)) *
              (starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k')) *
                (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ))
          = (trPL k k' : ℂ) * (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k') *
              starRingEnd ℂ (DQ (torusLatticeWaveVec L k - torusLatticeWaveVec L k'))) *
              (unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') : ℂ) ^ 2 := by ring
        _ = _ := by rw [hmul_conj]; push_cast; rfl
    exact Complex.ofReal_inj.1 hC
  have hlower : ∫ y in blockCube a₀ s, ∫ x in blockCube a₀ s, torusTransverseKernelHSSq L (x - y) ≤
      gramTraceTorus L a₀ s := by
    rw [hQQ_eq, hgram_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun k' hk' => ?_) (by positivity)
    have hnorm_lt : ∀ m ∈ torusBallModes L, ‖torusLatticeWaveVec L m‖ < π := fun m hm => by
      simp only [torusLatticeWaveVec, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π / (L : ℝ))]
      have h1 := mul_lt_mul_of_pos_left (mem_torusBallModes.1 hm).2 (show 0 < 2 * π / (L : ℝ) by positivity)
      have h2 : 2 * π / (L : ℝ) * ((L : ℝ) / 2) = π := by field_simp [hLr.ne']
      rwa [h2] at h1
    have hchi_b := unitCubeFourier_mem_Icc (hnorm_lt k hk) (hnorm_lt k' hk')
    have hsq_le : unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') ^ 2 ≤
        unitCubeFourier (torusLatticeWaveVec L k - torusLatticeWaveVec L k') := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (htrPL_nn k k') (sq_nonneg _))
  exact ⟨hupper, hlower⟩

end Lemma6_6

end PauliFierzUV.PaperI
