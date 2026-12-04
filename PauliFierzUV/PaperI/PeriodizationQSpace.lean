import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PauliFierzUV.Foundations.Fock.SecondQuant
import PauliFierzUV.Foundations.Gaussian.QSpaceWeyl
import PauliFierzUV.Foundations.Operators.HilbertTensor

/-!
# Paper I, Section 5 Helpers: Q-Space Tensor Quadratic Forms, Block Factorization, and Basis Invariance

Paper I is arXiv:2610.34122. This module builds the Q-space second-quantized quadratic-form
infrastructure used in Section 5 (`thm:periodization`):

1. **Tensor lift of Q-space unitaries (`lpTensorUnitary`)**: lifts any unitary
   `V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂` to `Lp K 2 μ₁ ≃ₗᵢ[ℂ] Lp K 2 μ₂` via `lpEquivHilbertTensor`,
   intertwining `innerSL ℂ u` coordinate extraction with `V` without choosing a basis of `K`.
2. **Extended second-quantized form `dGammaQExt` and tensor form `dGammaTensorForm`**:
   `ℝ≥0∞`-valued quadratic form of `dΓ(T) ⊗ 1` on `Lp K 2 (qMeasure ι)` for an arbitrary complete
   complex Hilbert space `K`, with monotonicity (`0 ≤ T₁ ≤ T₂`), positive scaling, basis-change
   invariance, unitary covariance, and the vector-valued energy-relative field bound `(T2)`
   (`lintegral_qField_sq_mul_norm_sq_le_real` and `lintegral_qField_sq_mul_norm_sq_le`).
3. **Product factorization of `QSpace (ι₁ ⊕ ι₂)`**:
   measure-preserving isomorphism `qSpaceSumEquiv : QSpace (ι₁ ⊕ ι₂) ≃ᵐ QSpace ι₁ × QSpace ι₂`,
   a.e. slicing `qSlice`, vacuum pullback `qPullback`, the exact block-left Fubini identity for
   `dΓ(T₁ ⊕ 0)` (`dGammaTensorForm_blockLeft`), and the exact compressed pullback identity for
   `dΓ(T)` on `Ψ₁ ⊗ Ω₂` (`dGammaTensorForm_pullback`).
4. **Basis invariance of real Gaussian field laws (`wisChangeBasis_pushforward_eq`)**:
   via `Measure.ext_of_charFunDual` and `wisEquiv_expField_real_coeFn`, showing that any change of
   `J`-real Hilbert basis preserves the joint distribution of finitely many real fields weighted by
   `|F(q)|² dμ(q)` and lifts to full `Lp K 2` invariance of continuous field-dependent forms.
-/

noncomputable section

universe u v w

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

namespace PauliFierzUV.PaperI

open PauliFierzUV.Foundations.Fock
open PauliFierzUV.Foundations.Gaussian
open PauliFierzUV.Foundations.Operators

/-! ### Section 1: Tensor Lift of `L²` Unitaries and Coordinate Parseval on `Lp K 2 μ` -/

section LpTensor

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
  {μ₁ : Measure X₁} {μ₂ : Measure X₂}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lift a scalar `L²` unitary `V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂` to `Lp K 2 μ₁ ≃ₗᵢ[ℂ] Lp K 2 μ₂`
via `lpEquivHilbertTensor`. -/
def lpTensorUnitary (V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂) :
    Lp K 2 μ₁ ≃ₗᵢ[ℂ] Lp K 2 μ₂ :=
  (lpEquivHilbertTensor (μ := μ₁) (K := K)).trans
    ((HilbertTensor.congrIsometry V (LinearIsometryEquiv.refl ℂ K)).trans
      (lpEquivHilbertTensor (μ := μ₂) (K := K)).symm)

@[simp]
lemma lpTensorUnitary_prodState (V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂)
    (φ : Lp ℂ 2 μ₁) (v : K) :
    lpTensorUnitary (K := K) V (prodState φ v) = prodState (V φ) v := by
  simp [lpTensorUnitary]

private lemma dense_range_hilbertTensorToLpAlg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Dense (Set.range (hilbertTensorToLpAlg (μ := μ) (K := E))) := by
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨w, rfl⟩ := hilbertTensorToLp_surjective (μ := μ) (K := E) z
  obtain ⟨t, ht⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt w hε
  refine ⟨hilbertTensorToLpAlg t, ?_, ⟨t, rfl⟩⟩
  rw [Metric.mem_ball]
  have hcoe : hilbertTensorToLpAlg (μ := μ) (K := E) t =
      hilbertTensorToLp (μ := μ) (K := E) (t : HilbertTensor (Lp ℂ 2 μ) E) := by
    change _ = (hilbertTensorToLpAlg (μ := μ) (K := E)).toContinuousLinearMap.fromCompletion
      (t : HilbertTensor (Lp ℂ 2 μ) E)
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  rw [hcoe, (hilbertTensorToLp (μ := μ) (K := E)).isometry.dist_eq]
  rwa [dist_comm]

@[simp]
lemma lpTensorUnitary_symm (V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂) :
    (lpTensorUnitary (K := K) V).symm = lpTensorUnitary (K := K) V.symm := by
  refine LinearIsometryEquiv.ext fun Ψ => ?_
  have hEq := Continuous.ext_on (dense_range_hilbertTensorToLpAlg (μ := μ₂) (E := K))
    (lpTensorUnitary (K := K) V).symm.continuous
    (lpTensorUnitary (K := K) V.symm).continuous
    (by
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | tmul φ v =>
        change (lpTensorUnitary (K := K) V).symm (prodState φ v) =
          lpTensorUnitary (K := K) V.symm (prodState φ v)
        rw [lpTensorUnitary_prodState]
        apply (lpTensorUnitary (K := K) V).injective
        simp
      | add a b ha hb =>
        change (lpTensorUnitary (K := K) V).symm (hilbertTensorToLpAlg (a + b)) =
          lpTensorUnitary (K := K) V.symm (hilbertTensorToLpAlg (a + b))
        simp only [map_add] at ha hb ⊢
        rw [ha, hb])
  exact congrFun hEq Ψ

/-- `lpTensorUnitary V` intertwines any bounded linear map `L : K₁ →L[ℂ] K₂` applied pointwise. -/
theorem compLp_lpTensorUnitary {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂) (L : K₁ →L[ℂ] K₂) (Ψ : Lp K₁ 2 μ₁) :
    L.compLp (lpTensorUnitary (K := K₁) V Ψ) =
      lpTensorUnitary (K := K₂) V (L.compLp Ψ) := by
  have hcomp_prod₁ : ∀ (φ : Lp ℂ 2 μ₁) (v : K₁),
      L.compLp (prodState φ v) = prodState φ (L v) := fun φ v => by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp (prodState φ v), prodState_coeFn φ v,
      prodState_coeFn φ (L v)] with x h1 h2 h3
    rw [h1, h2, h3, map_smul]
  have hcomp_prod₂ : ∀ (φ : Lp ℂ 2 μ₂) (v : K₁),
      L.compLp (prodState φ v) = prodState φ (L v) := fun φ v => by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp (prodState φ v), prodState_coeFn φ v,
      prodState_coeFn φ (L v)] with x h1 h2 h3
    rw [h1, h2, h3, map_smul]
  have hcont1 : Continuous (fun Φ : Lp K₁ 2 μ₁ => L.compLp (lpTensorUnitary (K := K₁) V Φ)) :=
    (L.compLpL 2 μ₂).continuous.comp (lpTensorUnitary (K := K₁) V).continuous
  have hcont2 : Continuous (fun Φ : Lp K₁ 2 μ₁ => lpTensorUnitary (K := K₂) V (L.compLp Φ)) :=
    (lpTensorUnitary (K := K₂) V).continuous.comp (L.compLpL 2 μ₁).continuous
  have hEq := Continuous.ext_on (dense_range_hilbertTensorToLpAlg (μ := μ₁) (E := K₁)) hcont1 hcont2 (by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul φ v =>
      change L.compLp (lpTensorUnitary V (prodState φ v)) = lpTensorUnitary V (L.compLp (prodState φ v))
      rw [lpTensorUnitary_prodState, hcomp_prod₂, hcomp_prod₁, lpTensorUnitary_prodState]
    | add a b ha hb =>
      change L.compLp (lpTensorUnitary V (hilbertTensorToLpAlg (a + b))) =
        lpTensorUnitary V (L.compLp (hilbertTensorToLpAlg (a + b)))
      have hadd₁ : ∀ x y : Lp K₁ 2 μ₁, L.compLp (x + y) = L.compLp x + L.compLp y :=
        map_add (L.compLpL 2 μ₁)
      have hadd₂ : ∀ x y : Lp K₁ 2 μ₂, L.compLp (x + y) = L.compLp x + L.compLp y :=
        map_add (L.compLpL 2 μ₂)
      simp only [map_add, hadd₁, hadd₂]
      dsimp only at ha hb
      rw [ha, hb])
  exact congrFun hEq Ψ

/-- On `K = ℂ`, `lpTensorUnitary V` equals `V`. -/
lemma lpTensorUnitary_complex (V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂) (φ : Lp ℂ 2 μ₁) :
    lpTensorUnitary (K := ℂ) V φ = V φ := by
  have h1 : prodState φ (1 : ℂ) = φ := by
    apply Lp.ext
    filter_upwards [prodState_coeFn φ (1 : ℂ)] with x hx
    simp [hx]
  have h2 : prodState (V φ) (1 : ℂ) = V φ := by
    apply Lp.ext
    filter_upwards [prodState_coeFn (V φ) (1 : ℂ)] with x hx
    simp [hx]
  rw [← h1, lpTensorUnitary_prodState, h1, h2]

/-- Coordinate functionals `innerSL ℂ u` commute with `lpTensorUnitary V`:
`(innerSL ℂ u).compLp (lpTensorUnitary V Ψ) = V ((innerSL ℂ u).compLp Ψ)`. -/
theorem innerSL_compLp_lpTensorUnitary (V : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂)
    (u : K) (Ψ : Lp K 2 μ₁) :
    (innerSL ℂ u).compLp (lpTensorUnitary (K := K) V Ψ) =
      V ((innerSL ℂ u).compLp Ψ) := by
  rw [compLp_lpTensorUnitary, lpTensorUnitary_complex]

/-- Helper: `‖f‖² = ∫ ‖f x‖² dμ` for `f : Lp E 2 μ`. -/
lemma qSpace_lp_norm_sq_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : X → E) x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  have hpt : (fun x => ⟪(f : X → E) x, (f : X → E) x⟫_ℂ) =
      fun x => ((‖(f : X → E) x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [hpt, integral_complex_ofReal]
  simp [RCLike.re_to_complex]

/-- Helper: `ENNReal.ofReal (‖f‖²) = ∫⁻ x, ENNReal.ofReal (‖f x‖²) ∂μ` for `f : Lp E 2 μ`. -/
lemma lp_ofReal_norm_sq_eq_lintegral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖(f : X → E) x‖ ^ 2) ∂μ := by
  rw [qSpace_lp_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))
    (Eventually.of_forall fun _ => sq_nonneg _)]

omit [CompleteSpace K] in
/-- Coordinate Bessel summability on `Lp K 2 μ` along ANY Hilbert basis `b : HilbertBasis κ ℂ K`. -/
theorem summable_norm_sq_innerSL_compLp {κ : Type*} (b : HilbertBasis κ ℂ K)
    (Ψ : Lp K 2 μ₁) :
    Summable (fun α : κ => ‖(innerSL ℂ (b α)).compLp Ψ‖ ^ 2) := by
  refine summable_of_sum_le (fun _ => sq_nonneg _) (fun s => ?_) (c := ‖Ψ‖ ^ 2)
  have hnorm_eq : ∀ α : κ,
      ‖(innerSL ℂ (b α)).compLp Ψ‖ ^ 2 =
        ∫ x, ‖⟪b α, (Ψ : X₁ → K) x⟫_ℂ‖ ^ 2 ∂μ₁ := fun α => by
    rw [qSpace_lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℂ (b α)).coeFn_compLp Ψ] with x hx
    rw [hx, innerSL_apply_apply]
  simp_rw [hnorm_eq]
  rw [qSpace_lp_norm_sq_eq_integral, ← integral_finsetSum]
  · refine integral_mono_ae
      (integrable_finsetSum s fun α _ =>
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ((innerSL ℂ (b α)).compLp Ψ))).1
          (Lp.memLp _)).congr (by
            filter_upwards [(innerSL ℂ (b α)).coeFn_compLp Ψ] with x hx
            rw [hx, innerSL_apply_apply]))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ)).1 (Lp.memLp Ψ))
      (Eventually.of_forall fun x => b.orthonormal.sum_inner_products_le ((Ψ : X₁ → K) x))
  · intro α _
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ((innerSL ℂ (b α)).compLp Ψ))).1
      (Lp.memLp _)).congr (by
        filter_upwards [(innerSL ℂ (b α)).coeFn_compLp Ψ] with x hx
        rw [hx, innerSL_apply_apply])

/-- Pointwise a.e. Parseval identity on `Lp K 2 μ` restricted to the countable support
`S_Ψ := {α : κ | (innerSL ℂ (b α)).compLp Ψ ≠ 0}` of `Ψ`. -/
theorem ae_norm_sq_eq_tsum_support {κ : Type*} (b : HilbertBasis κ ℂ K)
    (Ψ : Lp K 2 μ₁) :
    let S : Set κ := {α : κ | (innerSL ℂ (b α)).compLp Ψ ≠ 0}
    S.Countable ∧
      (∀ᵐ x ∂μ₁,
        ENNReal.ofReal (‖(Ψ : X₁ → K) x‖ ^ 2) =
          ∑' α : S, ENNReal.ofReal (‖((innerSL ℂ (b α.1)).compLp Ψ : X₁ → ℂ) x‖ ^ 2)) := by
  classical
  intro S
  have hsumm := summable_norm_sq_innerSL_compLp b Ψ
  have hS_eq : S = Function.support (fun α : κ => ‖(innerSL ℂ (b α)).compLp Ψ‖ ^ 2) := by
    ext α
    simp [S, Function.mem_support, norm_eq_zero]
  have hS_cnt : S.Countable := hS_eq ▸ hsumm.countable_support
  refine ⟨hS_cnt, ?_⟩
  have _ : Countable S := hS_cnt.to_subtype
  let W : Submodule ℂ K := (Submodule.span ℂ (b '' S)).topologicalClosure
  have hW_closed : IsClosed (W : Set K) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace W := hW_closed.completeSpace_coe
  let Q : K →L[ℂ] K := ContinuousLinearMap.id ℂ K - W.subtypeL.comp W.orthogonalProjectionOnto
  have hQ_zero : Q.compLp Ψ = 0 := by
    have hcoord0 : ∀ α : κ, (innerSL ℂ (b α)).compLp (Q.compLp Ψ) = 0 := fun α => by
      have hQ_adj : ∀ u v : K, ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := fun u v => by
        dsimp only [Q]
        simp only [sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          inner_sub_left, inner_sub_right]
        congr 1
        exact Submodule.inner_starProjection_left_eq_right W u v
      by_cases hα : α ∈ S
      · have hmem : b α ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, hα, rfl⟩)
        have hQb : Q (b α) = 0 := by
          dsimp only [Q]
          simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b α, hmem⟩]
        apply Lp.ext
        filter_upwards [(innerSL ℂ (b α)).coeFn_compLp (Q.compLp Ψ), Q.coeFn_compLp Ψ,
          Lp.coeFn_zero ℂ 2 μ₁] with x h1 h2 h3
        rw [h1, h3, innerSL_apply_apply, h2, ← hQ_adj, hQb, inner_zero_left]; rfl
      · have horth : b α ∈ Wᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          have hcl : ∀ z ∈ (Submodule.span ℂ (b '' S) : Set K), ⟪z, b α⟫_ℂ = 0 := by
            intro z hz
            refine Submodule.span_induction ?_ (by simp)
              (fun a c _ _ ha hc => by rw [inner_add_left, ha, hc, add_zero])
              (fun r a _ ha => by rw [inner_smul_left, ha, mul_zero]) hz
            rintro _ ⟨β, hβ, rfl⟩
            have hne : β ≠ α := fun h => hα (h ▸ hβ)
            exact (orthonormal_iff_ite.1 b.orthonormal β α).trans (by simp [hne])
          have hclosed : IsClosed {z : K | ⟪z, b α⟫_ℂ = 0} :=
            isClosed_eq (continuous_id.inner continuous_const) continuous_const
          exact closure_minimal hcl hclosed hy
        have hQb : Q (b α) = b α := by
          dsimp only [Q]
          simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth]
        have hα0 : (innerSL ℂ (b α)).compLp Ψ = 0 := by
          by_contra hne; exact hα hne
        apply Lp.ext
        filter_upwards [(innerSL ℂ (b α)).coeFn_compLp (Q.compLp Ψ), Q.coeFn_compLp Ψ,
          (innerSL ℂ (b α)).coeFn_compLp Ψ,
          Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 μ₁ => (f : X₁ → ℂ)) hα0),
          Lp.coeFn_zero ℂ 2 μ₁] with x h1 h2 h3 h4 h5
        rw [h1, innerSL_apply_apply, h2, ← hQ_adj, hQb, ← innerSL_apply_apply, ← h3, h4]
    have hΦ0 : ∀ (Φ : Lp K 2 μ₁), (∀ α : κ, (innerSL ℂ (b α)).compLp Φ = 0) → Φ = 0 := fun Φ hΦ => by
      apply (lpEquivHilbertTensor (μ := μ₁) (K := K)).injective
      rw [map_zero]
      apply ext_inner_left ℂ
      intro w
      rw [inner_zero_right]
      induction w using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
      | ih t =>
        induction t using TensorProduct.inductionOn with
        | tmul φ v =>
          change ⟪tmulHilbert φ v, lpEquivHilbertTensor Φ⟫_ℂ = 0
          rw [← lpEquivHilbertTensor_prodState, LinearIsometryEquiv.inner_map_map]
          have hspan : ∀ z ∈ Submodule.span ℂ (Set.range b), ⟪prodState φ z, Φ⟫_ℂ = 0 := by
            intro z hz
            refine Submodule.span_induction ?_
              (by
                have h0 : prodState φ (0 : K) = 0 := by
                  apply Lp.ext; filter_upwards [prodState_coeFn φ (0 : K), Lp.coeFn_zero K 2 μ₁] with x h1 h2
                  rw [h1, smul_zero, h2]; rfl
                rw [h0, inner_zero_left])
              (fun a c _ _ ha hc => by rw [prodState_add_right, inner_add_left, ha, hc, add_zero])
              (fun r a _ ha => by rw [prodState_smul_right, inner_smul_left, ha, mul_zero]) hz
            rintro _ ⟨α, rfl⟩
            have hinner : ⟪prodState φ (b α), Φ⟫_ℂ = ⟪φ, (innerSL ℂ (b α)).compLp Φ⟫_ℂ := by
              rw [L2.inner_def, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [prodState_coeFn φ (b α), (innerSL ℂ (b α)).coeFn_compLp Φ] with x h1 h2
              rw [h1, h2, inner_smul_left, innerSL_apply_apply, RCLike.inner_apply, mul_comm]
            rw [hinner, hΦ α, inner_zero_right]
          have hclosed : IsClosed {z : K | ⟪prodState φ z, Φ⟫_ℂ = 0} := by
            let hclm : K →L[ℂ] Lp K 2 μ₁ :=
              LinearMap.mkContinuous
                { toFun := prodState φ
                  map_add' := prodState_add_right φ
                  map_smul' := fun c z => prodState_smul_right φ c z }
                ‖φ‖ (fun z => by change ‖prodState φ z‖ ≤ ‖φ‖ * ‖z‖; rw [norm_prodState])
            exact isClosed_eq (hclm.continuous.inner continuous_const) continuous_const
          have hv_mem : v ∈ closure (Submodule.span ℂ (Set.range b) : Set K) := by
            rw [← Submodule.topologicalClosure_coe, b.dense_span]; trivial
          exact closure_minimal hspan hclosed hv_mem
        | add a c ha hc =>
          simp only [UniformSpace.Completion.coe_add, inner_add_left] at ha hc ⊢
          rw [ha, hc, add_zero]
    exact hΦ0 (Q.compLp Ψ) hcoord0
  have hae_coord : ∀ᵐ x ∂μ₁, ∀ α : S,
      ((innerSL ℂ (b α.1)).compLp Ψ : X₁ → ℂ) x = ⟪b α.1, (Ψ : X₁ → K) x⟫_ℂ := by
    rw [ae_all_iff]
    intro α
    filter_upwards [(innerSL ℂ (b α.1)).coeFn_compLp Ψ] with x hx
    rw [hx, innerSL_apply_apply]
  have hae_W : ∀ᵐ x ∂μ₁, (Ψ : X₁ → K) x ∈ W := by
    filter_upwards [Q.coeFn_compLp Ψ,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp K 2 μ₁ => (f : X₁ → K)) hQ_zero),
      Lp.coeFn_zero K 2 μ₁] with x h1 h2 h3
    have hQx : Q ((Ψ : X₁ → K) x) = 0 := by rw [← h1, h2, h3]; rfl
    dsimp only [Q] at hQx
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype] at hQx
    have heq : (Ψ : X₁ → K) x = (W.orthogonalProjectionOnto ((Ψ : X₁ → K) x) : K) :=
      sub_eq_zero.mp hQx
    rw [heq]
    exact (W.orthogonalProjectionOnto ((Ψ : X₁ → K) x)).2
  filter_upwards [hae_coord, hae_W] with x hcoord hxW
  have hzero_out : ∀ α : κ, α ∉ S → ⟪b α, (Ψ : X₁ → K) x⟫_ℂ = 0 := fun α hα => by
    have hcl : ∀ z ∈ (Submodule.span ℂ (b '' S) : Set K), ⟪b α, z⟫_ℂ = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc => by rw [inner_add_right, ha, hc, add_zero])
        (fun r a _ ha => by rw [inner_smul_right, ha, mul_zero]) hz
      rintro _ ⟨β, hβ, rfl⟩
      have hne : α ≠ β := fun h => hα (h ▸ hβ)
      exact (orthonormal_iff_ite.1 b.orthonormal α β).trans (by simp [hne])
    exact closure_minimal hcl (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hxW
  have hparseval : HasSum (fun α : κ => ‖⟪b α, (Ψ : X₁ → K) x⟫_ℂ‖ ^ 2) (‖(Ψ : X₁ → K) x‖ ^ 2) := by
    have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr ((Ψ : X₁ → K) x))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply] at h1
    exact h1
  have hparseval_S : HasSum (fun α : S => ‖⟪b α.1, (Ψ : X₁ → K) x⟫_ℂ‖ ^ 2) (‖(Ψ : X₁ → K) x‖ ^ 2) := by
    refine (hasSum_subtype_iff_of_support_subset ?_).2 hparseval
    intro α hα
    by_contra hnot
    exact hα (by simp [hzero_out α hnot])
  rw [← hparseval_S.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hparseval_S.summable]
  refine tsum_congr fun α => ?_
  rw [hcoord α]

theorem norm_sq_eq_tsum_innerSL_compLp {κ : Type*} (b : HilbertBasis κ ℂ K)
    (Ψ : Lp K 2 μ₁) :
    ‖Ψ‖ ^ 2 = ∑' α : κ, ‖(innerSL ℂ (b α)).compLp Ψ‖ ^ 2 := by
  have hsupp := ae_norm_sq_eq_tsum_support b Ψ
  let S : Set κ := {α : κ | (innerSL ℂ (b α)).compLp Ψ ≠ 0}
  have _ : Countable S := hsupp.1.to_subtype
  have hmeas : ∀ α : S,
      AEMeasurable (fun a : X₁ => ENNReal.ofReal (‖((innerSL ℂ (b α.1)).compLp Ψ : X₁ → ℂ) a‖ ^ 2)) μ₁ := fun α => by
    simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable ((innerSL ℂ (b α.1)).compLp Ψ)).norm.pow 2).aemeasurable.ennreal_ofReal
  have h2 : ENNReal.ofReal (‖Ψ‖ ^ 2) =
      ∑' α : S, ENNReal.ofReal (‖(innerSL ℂ (b α.1)).compLp Ψ‖ ^ 2) := by
    rw [lp_ofReal_norm_sq_eq_lintegral, lintegral_congr_ae hsupp.2, lintegral_tsum hmeas]
    refine tsum_congr fun α => (lp_ofReal_norm_sq_eq_lintegral _).symm
  have h3 : ∑' α : S, ENNReal.ofReal (‖(innerSL ℂ (b α.1)).compLp Ψ‖ ^ 2) =
      ∑' α : κ, ENNReal.ofReal (‖(innerSL ℂ (b α)).compLp Ψ‖ ^ 2) := by
    rw [tsum_subtype S (fun α => ENNReal.ofReal (‖(innerSL ℂ (b α)).compLp Ψ‖ ^ 2))]
    refine tsum_congr fun α => ?_
    by_cases hα : α ∈ S
    · simp [Set.indicator_of_mem hα]
    · have h0 : (innerSL ℂ (b α)).compLp Ψ = 0 := by by_contra hne; exact hα hne
      simp [Set.indicator_of_notMem hα, h0]
  rw [h3, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_norm_sq_innerSL_compLp b Ψ)] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).1 h2

end LpTensor

/-! ### Section 2: Extended Second-Quantized Quadratic Form `dGammaQExt` and `dGammaTensorForm` -/

section DGammaTensorForm

variable {ι ℌ : Type*}
  [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Helper: if `T` is a nonnegative self-adjoint operator, its canonical closed form is nonnegative
everywhere on its form domain. -/
private lemma selfAdjoint_form_eval_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hB : T.toPMap.BddBelow) (x : (T.form hB).domain) :
    0 ≤ (T.form hB).eval x := by
  let q := T.form hB
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hcore := T.form_hasFormCore_domain hB
  have hcl := ((SemiboundedForm.hasFormCore_iff_of_shift hγ).1 hcore).2
  have hdom_nonneg : {y : SemiboundedForm.FormSpace q γ hγ | y.val.1 ∈ T.toPMap.domain} ⊆
      {y : SemiboundedForm.FormSpace q γ hγ | 0 ≤ q.eval y.val} := by
    intro y hy
    change 0 ≤ q.eval y.val
    have hev := T.form_eval_domain hB ⟨y.val.1, hy⟩
    have hsub : (⟨y.val.1, (T.form_hasFormCore_domain hB).le_domain hy⟩ : q.domain) = y.val := Subtype.ext rfl
    rw [hsub] at hev
    rw [hev]
    have h0 := hT0.2 ⟨y.val.1, hy⟩
    simpa using h0
  have hcont : Continuous (fun y : SemiboundedForm.FormSpace q γ hγ => q.eval y.val) := by
    have h1 : (fun y : SemiboundedForm.FormSpace q γ hγ => q.eval y.val) =
        fun y => ‖y‖ ^ 2 - γ * ‖(SemiboundedForm.FormSpace.toHilbert q γ hγ) y‖ ^ 2 := funext fun y => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.toHilbert_apply]; ring
    rw [h1]
    exact (continuous_norm.pow 2).sub
      (continuous_const.mul ((SemiboundedForm.FormSpace.toHilbert q γ hγ).continuous.norm.pow 2))
  have hclosed : IsClosed {y : SemiboundedForm.FormSpace q γ hγ | 0 ≤ q.eval y.val} :=
    isClosed_le continuous_const hcont
  have hmem : (⟨x⟩ : SemiboundedForm.FormSpace q γ hγ) ∈
      {y : SemiboundedForm.FormSpace q γ hγ | 0 ≤ q.eval y.val} :=
    closure_minimal hdom_nonneg hclosed (hcl ⟨x⟩)
  exact hmem

/-- Helper: on the operator domain of `T`, the sesquilinear form of `T.form hB` agrees with
`⟪x, T y⟫_ℂ`. -/
private lemma selfAdjoint_form_sesq_domain {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : SelfAdjointOperator H) (hB : T.toPMap.BddBelow) (x y : T.toPMap.domain) :
    (T.form hB).toSesq
        ⟨x.1, (T.form_hasFormCore_domain hB).le_domain x.2⟩
        ⟨y.1, (T.form_hasFormCore_domain hB).le_domain y.2⟩ =
      ⟪(x : H), T.toPMap y⟫_ℂ := by
  set q := T.form hB
  let dx : q.domain := ⟨x.1, (T.form_hasFormCore_domain hB).le_domain x.2⟩
  let dy : q.domain := ⟨y.1, (T.form_hasFormCore_domain hB).le_domain y.2⟩
  have hpol := q.polarization dx dy
  have hev : ∀ (u : T.toPMap.domain),
      q.eval ⟨u.1, (T.form_hasFormCore_domain hB).le_domain u.2⟩ = (⟪(u : H), T.toPMap u⟫_ℂ).re :=
    fun u => T.form_eval_domain hB u
  have hev_add : q.eval (dx + dy) = (⟪(x : H) + y, T.toPMap x + T.toPMap y⟫_ℂ).re := by
    have h1 := hev (x + y)
    have hsub : (⟨(x + y).1, (T.form_hasFormCore_domain hB).le_domain (x + y).2⟩ : q.domain) = dx + dy :=
      Subtype.ext rfl
    rw [hsub, LinearPMap.map_add] at h1
    exact h1
  have hev_sub : q.eval (dx - dy) = (⟪(x : H) - y, T.toPMap x - T.toPMap y⟫_ℂ).re := by
    have h1 := hev (x - y)
    have hsub : (⟨(x - y).1, (T.form_hasFormCore_domain hB).le_domain (x - y).2⟩ : q.domain) = dx - dy :=
      Subtype.ext rfl
    rw [hsub, LinearPMap.map_sub] at h1
    exact h1
  have hev_addI : q.eval (dx + Complex.I • dy) =
      (⟪(x : H) + Complex.I • (y : H), T.toPMap x + Complex.I • T.toPMap y⟫_ℂ).re := by
    have h1 := hev (x + Complex.I • y)
    have hsub : (⟨(x + Complex.I • y).1, (T.form_hasFormCore_domain hB).le_domain (x + Complex.I • y).2⟩ : q.domain) =
        dx + Complex.I • dy := Subtype.ext rfl
    rw [hsub, LinearPMap.map_add, LinearPMap.map_smul] at h1
    exact h1
  have hev_subI : q.eval (dx - Complex.I • dy) =
      (⟪(x : H) - Complex.I • (y : H), T.toPMap x - Complex.I • T.toPMap y⟫_ℂ).re := by
    have h1 := hev (x - Complex.I • y)
    have hsub : (⟨(x - Complex.I • y).1, (T.form_hasFormCore_domain hB).le_domain (x - Complex.I • y).2⟩ : q.domain) =
        dx - Complex.I • dy := Subtype.ext rfl
    rw [hsub, LinearPMap.map_sub, LinearPMap.map_smul] at h1
    exact h1
  have hsymm : ⟪(y : H), T.toPMap x⟫_ℂ = conj ⟪(x : H), T.toPMap y⟫_ℂ := by
    rw [← inner_conj_symm, ← T.isSymmetric x y]
  have hre1 : (⟪(x : H) + y, T.toPMap x + T.toPMap y⟫_ℂ).re -
      (⟪(x : H) - y, T.toPMap x - T.toPMap y⟫_ℂ).re = 4 * (⟪(x : H), T.toPMap y⟫_ℂ).re := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hsymm,
      Complex.add_re, Complex.sub_re, Complex.conj_re]
    ring
  have hre2 : (⟪(x : H) + Complex.I • (y : H), T.toPMap x + Complex.I • T.toPMap y⟫_ℂ).re -
      (⟪(x : H) - Complex.I • (y : H), T.toPMap x - Complex.I • T.toPMap y⟫_ℂ).re =
      -4 * (⟪(x : H), T.toPMap y⟫_ℂ).im := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hsymm, Complex.conj_I,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hev_add, hev_sub, hev_addI, hev_subI] at hpol
  have hre_diff : (((⟪(x : H) + y, T.toPMap x + T.toPMap y⟫_ℂ).re : ℂ) -
      ((⟪(x : H) - y, T.toPMap x - T.toPMap y⟫_ℂ).re : ℂ)) = ((4 * (⟪(x : H), T.toPMap y⟫_ℂ).re : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, hre1]
  have him_diff : (((⟪(x : H) + Complex.I • (y : H), T.toPMap x + Complex.I • T.toPMap y⟫_ℂ).re : ℂ) -
      ((⟪(x : H) - Complex.I • (y : H), T.toPMap x - Complex.I • T.toPMap y⟫_ℂ).re : ℂ)) =
      ((-4 * (⟪(x : H), T.toPMap y⟫_ℂ).im : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, hre2]
  have hxy : ⟪(x : H), T.toPMap y⟫_ℂ = ((⟪(x : H), T.toPMap y⟫_ℂ).re : ℂ) +
      ((⟪(x : H), T.toPMap y⟫_ℂ).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  rw [hre_diff, him_diff] at hpol
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [hpol]
  conv_rhs => rw [hxy]
  push_cast
  ring

private lemma mem_domain_symm_of_mem_map {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (D : Submodule ℂ H₁) {x : H₂} (hx : x ∈ D.map U.toLinearMap) :
    U.symm x ∈ D := by
  rcases Submodule.mem_map.mp hx with ⟨z, hz, hzx⟩
  have hEq : U.symm x = z := by rw [← hzx]; simp
  rwa [hEq]

/-- Helper: unitary pullback `q'(x) := q(U⁻¹ x)` of a semibounded quadratic form. -/
private def conjUnitaryForm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (q : SemiboundedForm H₁) : SemiboundedForm H₂ where
  domain := q.domain.map U.toLinearMap
  toSesq :=
    { toFun := fun x =>
        { toFun := fun y =>
            q.toSesq
              ⟨U.symm x.1, mem_domain_symm_of_mem_map U q.domain x.2⟩
              ⟨U.symm y.1, mem_domain_symm_of_mem_map U q.domain y.2⟩
          map_add' := fun y₁ y₂ => by
            have hsub : (⟨U.symm (y₁ + y₂).1, mem_domain_symm_of_mem_map U q.domain (y₁ + y₂).2⟩ : q.domain) =
                ⟨U.symm y₁.1, mem_domain_symm_of_mem_map U q.domain y₁.2⟩ +
                  ⟨U.symm y₂.1, mem_domain_symm_of_mem_map U q.domain y₂.2⟩ :=
              Subtype.ext (map_add U.symm y₁.1 y₂.1)
            rw [hsub, map_add]
          map_smul' := fun c y => by
            have hsub : (⟨U.symm (c • y).1, mem_domain_symm_of_mem_map U q.domain (c • y).2⟩ : q.domain) =
                c • ⟨U.symm y.1, mem_domain_symm_of_mem_map U q.domain y.2⟩ :=
              Subtype.ext (map_smul U.symm c y.1)
            rw [hsub, map_smul]; rfl }
      map_add' := fun x₁ x₂ => by
        ext y
        have hsub : (⟨U.symm (x₁ + x₂).1, mem_domain_symm_of_mem_map U q.domain (x₁ + x₂).2⟩ : q.domain) =
            ⟨U.symm x₁.1, mem_domain_symm_of_mem_map U q.domain x₁.2⟩ +
              ⟨U.symm x₂.1, mem_domain_symm_of_mem_map U q.domain x₂.2⟩ :=
          Subtype.ext (map_add U.symm x₁.1 x₂.1)
        change q.toSesq ⟨U.symm (x₁ + x₂).1, _⟩ _ =
          q.toSesq ⟨U.symm x₁.1, _⟩ _ + q.toSesq ⟨U.symm x₂.1, _⟩ _
        rw [hsub, map_add]; rfl
      map_smul' := fun c x => by
        ext y
        have hsub : (⟨U.symm (c • x).1, mem_domain_symm_of_mem_map U q.domain (c • x).2⟩ : q.domain) =
            c • ⟨U.symm x.1, mem_domain_symm_of_mem_map U q.domain x.2⟩ :=
          Subtype.ext (map_smul U.symm c x.1)
        change q.toSesq ⟨U.symm (c • x).1, _⟩ _ =
          starRingEnd ℂ c • q.toSesq ⟨U.symm x.1, _⟩ _
        rw [hsub, map_smulₛₗ]; rfl }
  isHermitian := fun x y => q.isHermitian _ _
  bddBelow := by
    obtain ⟨m, hm⟩ := q.bddBelow
    refine ⟨m, fun x => ?_⟩
    have hx := mem_domain_symm_of_mem_map U q.domain x.2
    have hnorm : ‖U.symm x.1‖ = ‖(x : H₂)‖ := U.symm.norm_map x.1
    rw [← hnorm]
    exact hm ⟨U.symm x.1, hx⟩

private lemma conjUnitaryForm_eval {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (q : SemiboundedForm H₁) (x : (conjUnitaryForm U q).domain)
    (hx : U.symm x.1 ∈ q.domain) :
    (conjUnitaryForm U q).eval x = q.eval ⟨U.symm x.1, hx⟩ := rfl

private lemma conjUnitaryForm_isClosed {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {q : SemiboundedForm H₁} (hq : q.IsClosed) :
    (conjUnitaryForm U q).IsClosed := by
  obtain ⟨γ, hγ, hcomp⟩ := hq
  have hγ' : (conjUnitaryForm U q).IsCoerciveShift γ := fun x => by
    have hx := mem_domain_symm_of_mem_map U q.domain x.2
    rw [conjUnitaryForm_eval U q x hx, ← U.symm.norm_map x.1]
    exact hγ ⟨U.symm x.1, hx⟩
  refine ⟨γ, hγ', ?_⟩
  let e : SemiboundedForm.FormSpace (conjUnitaryForm U q) γ hγ' ≃ₗᵢ[ℂ]
      SemiboundedForm.FormSpace q γ hγ :=
    { toFun := fun x => ⟨⟨U.symm x.val.1, mem_domain_symm_of_mem_map U q.domain x.val.2⟩⟩
      invFun := fun y => ⟨⟨U y.val.1, Submodule.mem_map_of_mem y.val.2⟩⟩
      left_inv := fun x => by apply SemiboundedForm.FormSpace.ext; ext; simp
      right_inv := fun y => by apply SemiboundedForm.FormSpace.ext; ext; simp
      map_add' := fun x₁ x₂ => by apply SemiboundedForm.FormSpace.ext; ext; exact map_add U.symm _ _
      map_smul' := fun c x => by apply SemiboundedForm.FormSpace.ext; ext; exact map_smul U.symm _ _
      norm_map' := fun x => by
        let y : SemiboundedForm.FormSpace q γ hγ :=
          ⟨⟨U.symm x.val.1, mem_domain_symm_of_mem_map U q.domain x.val.2⟩⟩
        change ‖y‖ = ‖x‖
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq,
            U.symm.norm_map]; rfl
        nlinarith [norm_nonneg x, norm_nonneg y] }
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hv : CauchySeq (fun n => e (u n)) := e.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨e.symm y, ?_⟩
  simpa [Function.comp_def] using (e.symm.continuous.tendsto y).comp hy

private lemma conjUnitaryForm_hasFormCore {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {q : SemiboundedForm H₁} {S : Submodule ℂ H₁}
    (hS : q.HasFormCore S) :
    (conjUnitaryForm U q).HasFormCore (S.map U.toLinearMap) := by
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hγ' : (conjUnitaryForm U q).IsCoerciveShift γ := fun x => by
    have hx : U.symm x.1 ∈ q.domain := by
      rcases Submodule.mem_map.mp x.2 with ⟨z, hz, hzx⟩
      have : U.symm x.1 = z := by rw [← hzx]; simp
      rwa [this]
    rw [conjUnitaryForm_eval U q x hx, ← U.symm.norm_map x.1]
    exact hγ ⟨U.symm x.1, hx⟩
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ']
  refine ⟨Submodule.map_mono hS.le_domain, ?_⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hx : U.symm x.val.1 ∈ q.domain := by
    rcases Submodule.mem_map.mp x.val.2 with ⟨z, hz, hzx⟩
    have : U.symm x.val.1 = z := by rw [← hzx]; simp
    rwa [this]
  have hcl := ((SemiboundedForm.hasFormCore_iff_of_shift hγ).1 hS).2
  rw [Metric.dense_iff] at hcl
  obtain ⟨y, hy_ball, hy_S⟩ := hcl ⟨⟨U.symm x.val.1, hx⟩⟩ ε hε
  refine ⟨⟨⟨U y.val.1, Submodule.mem_map_of_mem y.val.2⟩⟩, ?_, Submodule.mem_map_of_mem hy_S⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball ⊢
  have hsq : ‖(⟨⟨U y.val.1, Submodule.mem_map_of_mem y.val.2⟩⟩ : SemiboundedForm.FormSpace (conjUnitaryForm U q) γ hγ') - x‖ ^ 2 =
      ‖y - ⟨⟨U.symm x.val.1, hx⟩⟩‖ ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
    have hdiff : U.symm (U y.val.1 - x.val.1) = y.val.1 - U.symm x.val.1 := by
      rw [map_sub, U.symm_apply_apply]
    have hsub : (⟨U.symm (U y.val.1 - x.val.1), by rw [hdiff]; exact q.domain.sub_mem y.val.2 hx⟩ : q.domain) =
        (y - ⟨⟨U.symm x.val.1, hx⟩⟩).val := Subtype.ext hdiff
    have hnorm : ‖U y.val.1 - x.val.1‖ = ‖y.val.1 - U.symm x.val.1‖ := by
      rw [← U.symm.norm_map, hdiff]
    change (conjUnitaryForm U q).eval ⟨U y.val.1 - x.val.1, _⟩ + γ * ‖U y.val.1 - x.val.1‖ ^ 2 = _
    rw [conjUnitaryForm_eval U q _ (by rw [hdiff]; exact q.domain.sub_mem y.val.2 hx), hsub, hnorm]; rfl
  nlinarith [norm_nonneg ((⟨⟨U y.val.1, Submodule.mem_map_of_mem y.val.2⟩⟩ :
    SemiboundedForm.FormSpace (conjUnitaryForm U q) γ hγ') - x), norm_nonneg (y - ⟨⟨U.symm x.val.1, hx⟩⟩)]

private lemma compLp_zero_eq {X K₁ K₂ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (L : K₁ →L[ℂ] K₂) :
    L.compLp (0 : Lp K₁ 2 μ) = 0 :=
  map_zero (L.compLpL 2 μ)

/-- Extended `ℝ≥0∞`-valued quadratic form of `dΓ(T)` on `Lp ℂ 2 (qMeasure ι)` via `wisEquiv J b hb`:
equals `ENNReal.ofReal (q_{dΓ(T)}[U^* f])` on the form domain and `⊤` outside. -/
def dGammaQExt (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (f : Lp ℂ 2 (qMeasure ι)) : ℝ≥0∞ :=
  open scoped Classical in
  if hf : (wisEquiv J b hb).symm f ∈ ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain then
    ENNReal.ofReal (((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval ⟨(wisEquiv J b hb).symm f, hf⟩)
  else ⊤

lemma dGammaQExt_zero (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    dGammaQExt J b hb T hT0 0 = 0 := by
  unfold dGammaQExt
  have h0 : (wisEquiv J b hb).symm 0 ∈ ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain := by
    rw [map_zero]; exact Submodule.zero_mem _
  split_ifs with h
  · have hsub : (⟨(wisEquiv J b hb).symm 0, h⟩ : ((dGamma T).form _).domain) = 0 := by ext; simp
    rw [hsub, SemiboundedForm.eval_zero, ENNReal.ofReal_zero]
  · exact absurd h0 h

lemma dGammaQExt_smul (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (c : ℂ) (f : Lp ℂ 2 (qMeasure ι)) :
    dGammaQExt J b hb T hT0 (c • f) = ENNReal.ofReal (‖c‖ ^ 2) * dGammaQExt J b hb T hT0 f := by
  by_cases hc : c = 0
  · subst hc; simp [dGammaQExt_zero]
  · unfold dGammaQExt
    set q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
    have hiff : (wisEquiv J b hb).symm (c • f) ∈ q.domain ↔ (wisEquiv J b hb).symm f ∈ q.domain := by
      rw [map_smul]
      constructor
      · intro h
        have h' := q.domain.smul_mem c⁻¹ h
        rwa [inv_smul_smul₀ hc] at h'
      · exact q.domain.smul_mem c
    by_cases hf : (wisEquiv J b hb).symm f ∈ q.domain
    · have hcf : (wisEquiv J b hb).symm (c • f) ∈ q.domain := hiff.2 hf
      rw [dite_eq_left hcf, dite_eq_left hf]
      have hsub : (⟨(wisEquiv J b hb).symm (c • f), hcf⟩ : q.domain) =
          c • ⟨(wisEquiv J b hb).symm f, hf⟩ := by ext; simp
      rw [hsub, SemiboundedForm.eval_smul, ENNReal.ofReal_mul (sq_nonneg _)]
    · have hcf : (wisEquiv J b hb).symm (c • f) ∉ q.domain := fun h => hf (hiff.1 h)
      rw [dite_eq_right hcf, dite_eq_right hf]
      have hpos : ENNReal.ofReal (‖c‖ ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact sq_pos_of_pos (norm_pos_iff.2 hc)
      exact (ENNReal.mul_top hpos).symm

lemma dGammaQExt_mono (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {T₁ T₂ : SelfAdjointOperator ℌ}
    (hT₁ : T₁.toPMap.IsSemiboundedBelow 0) (hT₂ : T₂.toPMap.IsSemiboundedBelow 0)
    (hdom : T₂.toPMap.domain ≤ T₁.toPMap.domain)
    (hle : ∀ x : T₂.toPMap.domain,
      (⟪(x : ℌ), T₁.toPMap ⟨x.1, hdom x.2⟩⟫_ℂ).re ≤ (⟪(x : ℌ), T₂.toPMap x⟫_ℂ).re)
    (f : Lp ℂ 2 (qMeasure ι)) :
    dGammaQExt J b hb T₁ hT₁ f ≤ dGammaQExt J b hb T₂ hT₂ f := by
  unfold dGammaQExt
  obtain ⟨hqdom, hqle⟩ := dGamma_form_mono hT₁ hT₂ hdom hle
  by_cases hf2 : (wisEquiv J b hb).symm f ∈ ((dGamma T₂).form (dGamma_bddBelow_of_nonneg T₂ hT₂)).domain
  · have hf1 := hqdom hf2
    rw [dite_eq_left hf1, dite_eq_left hf2]
    exact ENNReal.ofReal_le_ofReal (hqle ⟨(wisEquiv J b hb).symm f, hf2⟩)
  · rw [dite_eq_right hf2]
    exact le_top

lemma dGammaQExt_smulReal (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {c : ℝ} (hc : 0 < c) (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hcT0 : (smulRealSelfAdjoint c hc T).toPMap.IsSemiboundedBelow 0)
    (f : Lp ℂ 2 (qMeasure ι)) :
    dGammaQExt J b hb (smulRealSelfAdjoint c hc T) hcT0 f =
      ENNReal.ofReal c * dGammaQExt J b hb T hT0 f := by
  have hop := dGamma_smulReal hc T
  set q1 := (dGamma (smulRealSelfAdjoint c hc T)).form (dGamma_bddBelow_of_nonneg _ hcT0)
  set q2 := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  have hq2_nn : ∀ x : q2.domain, 0 ≤ q2.eval x :=
    selfAdjoint_form_eval_nonneg (dGamma T) (dGamma_isSemiboundedBelow_zero T hT0)
      (dGamma_bddBelow_of_nonneg T hT0)
  let cq2 : SemiboundedForm (FockSpace ℌ) := q2.smulNonneg c hc.le
  have hcq2_eval : ∀ x : cq2.domain, cq2.eval x = c * q2.eval x :=
    fun x => q2.smulNonneg_eval c hc.le x
  have hγ2 : q2.IsCoerciveShift (max (1 / c) 1) := fun x => by
    have hnn := hq2_nn x
    have h1 : (1 : ℝ) ≤ max (1 / c) 1 := le_max_right _ _
    nlinarith [sq_nonneg ‖(x : FockSpace ℌ)‖]
  have hγ1 : cq2.IsCoerciveShift (max 1 c) := fun x => by
    rw [hcq2_eval]; have hnn := hq2_nn x
    have h1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
    nlinarith [sq_nonneg ‖(x : FockSpace ℌ)‖]
  have hc_mul_max : c * max (1 / c) 1 = max 1 c := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_one_div_cancel hc.ne', mul_one]
  have hcq2_closed : cq2.IsClosed := by
    have _ : CompleteSpace (SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2) :=
      ((dGamma T).form_isClosed (dGamma_bddBelow_of_nonneg T hT0)).completeSpace hγ2
    refine ⟨max 1 c, hγ1, ?_⟩
    have heq_norm : ∀ x : SemiboundedForm.FormSpace cq2 (max 1 c) hγ1,
        ‖x‖ = Real.sqrt c * ‖(⟨x.val⟩ : SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2)‖ := fun x => by
      let x2 : SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2 := ⟨x.val⟩
      change ‖x‖ = Real.sqrt c * ‖x2‖
      have hsq : ‖x‖ ^ 2 = (Real.sqrt c * ‖x2‖) ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, hcq2_eval, mul_pow, Real.sq_sqrt hc.le,
          SemiboundedForm.FormSpace.norm_sq_eq]
        have hx2_eq : q2.eval x2.val = q2.eval x.val := rfl
        have hxn_eq : ‖(x2.val : FockSpace ℌ)‖ = ‖(x.val : FockSpace ℌ)‖ := rfl
        rw [hx2_eq, hxn_eq]
        nlinarith [hc_mul_max]
      nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x2)]
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    let v : ℕ → SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2 := fun n => ⟨(u n).val⟩
    have hv : CauchySeq v := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (Real.sqrt c * ε) (mul_pos (Real.sqrt_pos.2 hc) hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd ⊢
      have hsc : ‖u m - u n‖ = Real.sqrt c * ‖v m - v n‖ := by
        have h1 := heq_norm (u m - u n)
        have h2 : (⟨(u m - u n).val⟩ : SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2) = v m - v n :=
          SemiboundedForm.FormSpace.ext (Subtype.ext rfl)
        rwa [h2] at h1
      rw [hsc] at hd
      exact lt_of_mul_lt_mul_left hd (Real.sqrt_nonneg c)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv
    let y1 : SemiboundedForm.FormSpace cq2 (max 1 c) hγ1 := ⟨y.val⟩
    refine ⟨y1, ?_⟩
    rw [Metric.tendsto_atTop] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy (ε / Real.sqrt c) (div_pos hε (Real.sqrt_pos.2 hc))
    refine ⟨N, fun n hn => ?_⟩
    have hd := hN n hn
    rw [dist_eq_norm] at hd ⊢
    have hsc : ‖u n - y1‖ = Real.sqrt c * ‖v n - y‖ := by
      have h1 := heq_norm (u n - y1)
      have h2 : (⟨(u n - y1).val⟩ : SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2) = v n - y :=
        SemiboundedForm.FormSpace.ext (Subtype.ext rfl)
      rwa [h2] at h1
    rw [hsc]
    exact (lt_div_iff₀' (Real.sqrt_pos.2 hc)).1 hd
  have hD_eq : (dGamma (smulRealSelfAdjoint c hc T)).toPMap.domain = (dGamma T).toPMap.domain := by
    rw [hop]; rfl
  have hcore_D : cq2.HasFormCore (dGamma (smulRealSelfAdjoint c hc T)).toPMap.domain := by
    rw [hD_eq]
    have hcore2 := (dGamma T).form_hasFormCore_domain (dGamma_bddBelow_of_nonneg T hT0)
    rw [SemiboundedForm.hasFormCore_iff_of_shift hγ1]
    refine ⟨hcore2.le_domain, ?_⟩
    rw [Metric.dense_iff]
    intro x ε hε
    have hcl := ((SemiboundedForm.hasFormCore_iff_of_shift hγ2).1 hcore2).2
    rw [Metric.dense_iff] at hcl
    let x2 : SemiboundedForm.FormSpace q2 (max (1 / c) 1) hγ2 := ⟨x.val⟩
    obtain ⟨y, hy_ball, hy_dom⟩ := hcl x2 (ε / Real.sqrt c) (div_pos hε (Real.sqrt_pos.2 hc))
    let y1 : SemiboundedForm.FormSpace cq2 (max 1 c) hγ1 := ⟨y.val⟩
    refine ⟨y1, ?_, hy_dom⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball ⊢
    have hsq : ‖y1 - x‖ ^ 2 = (Real.sqrt c * ‖y - x2‖) ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, hcq2_eval, mul_pow, Real.sq_sqrt hc.le,
        SemiboundedForm.FormSpace.norm_sq_eq]
      have hsub : q2.eval (y1 - x).val = q2.eval (y - x2).val := by congr 1
      have hsubn : ‖((y1 - x).val : FockSpace ℌ)‖ = ‖((y - x2).val : FockSpace ℌ)‖ := rfl
      rw [hsub, hsubn]
      nlinarith [hc_mul_max]
    have hsc : ‖y1 - x‖ = Real.sqrt c * ‖y - x2‖ :=
      by nlinarith [norm_nonneg (y1 - x), mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg (y - x2))]
    rw [hsc]
    exact (lt_div_iff₀' (Real.sqrt_pos.2 hc)).1 hy_ball
  have hq_eq : q1 = cq2 := by
    have hD_core1 := (dGamma (smulRealSelfAdjoint c hc T)).form_hasFormCore_domain
      (dGamma_bddBelow_of_nonneg _ hcT0)
    have hagree : ∀ x : (dGamma (smulRealSelfAdjoint c hc T)).toPMap.domain,
        q1.eval ⟨x.1, hD_core1.le_domain x.2⟩ = cq2.eval ⟨x.1, hcore_D.le_domain x.2⟩ := fun x => by
      rw [(dGamma (smulRealSelfAdjoint c hc T)).form_eval_domain (dGamma_bddBelow_of_nonneg _ hcT0) x,
        hcq2_eval]
      have hx2 : x.1 ∈ (dGamma T).toPMap.domain := hD_eq ▸ x.2
      have hsub2 : (⟨x.1, hcore_D.le_domain x.2⟩ : q2.domain) =
          ⟨x.1, ((dGamma T).form_hasFormCore_domain (dGamma_bddBelow_of_nonneg T hT0)).le_domain hx2⟩ :=
        Subtype.ext rfl
      change (⟪(x : FockSpace ℌ), _⟫_ℂ).re = c * q2.eval (⟨x.1, hcore_D.le_domain x.2⟩ : q2.domain)
      rw [hsub2, (dGamma T).form_eval_domain (dGamma_bddBelow_of_nonneg T hT0) ⟨x.1, hx2⟩]
      have happ : (dGamma (smulRealSelfAdjoint c hc T)).toPMap x =
          (c : ℂ) • (dGamma T).toPMap ⟨x.1, hx2⟩ := by
        have h1 := congrArg SelfAdjointOperator.toPMap hop
        have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h1
        exact @hfun x.1 x.2 hx2
      rw [happ, inner_smul_right, Complex.re_ofReal_mul]
    exact SemiboundedForm.eq_of_hasFormCore_eq
      ((dGamma (smulRealSelfAdjoint c hc T)).form_isClosed (dGamma_bddBelow_of_nonneg _ hcT0))
      hcq2_closed hD_core1 hcore_D hagree
  unfold dGammaQExt
  change (open scoped Classical in
      if hf : (wisEquiv J b hb).symm f ∈ q1.domain then
        ENNReal.ofReal (q1.eval ⟨(wisEquiv J b hb).symm f, hf⟩)
      else ⊤) =
    ENNReal.ofReal c * (open scoped Classical in
      if hf : (wisEquiv J b hb).symm f ∈ q2.domain then
        ENNReal.ofReal (q2.eval ⟨(wisEquiv J b hb).symm f, hf⟩)
      else ⊤)
  rw [hq_eq]
  by_cases h2 : (wisEquiv J b hb).symm f ∈ q2.domain
  · have h1 : (wisEquiv J b hb).symm f ∈ cq2.domain := h2
    rw [dite_eq_left h1, dite_eq_left h2, hcq2_eval, ENNReal.ofReal_mul hc.le]
    rfl
  · have h1 : (wisEquiv J b hb).symm f ∉ cq2.domain := h2
    rw [dite_eq_right h1, dite_eq_right h2]
    exact (ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hc)).symm

/-- Change-of-basis unitary `U₂ ∘ U₁⁻¹ : Lp ℂ 2 (qMeasure ι₁) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι₂)`
between two `J`-real Hilbert bases of `(ℌ, J)`. -/
def wisChangeBasis {ι₁ ι₂ : Type*}
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i) :
    Lp ℂ 2 (qMeasure ι₁) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι₂) :=
  (wisEquiv J b₁ hb₁).symm.trans (wisEquiv J b₂ hb₂)

lemma dGammaQExt_wisChangeBasis {ι₁ ι₂ : Type*}
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (f : Lp ℂ 2 (qMeasure ι₁)) :
    dGammaQExt J b₂ hb₂ T hT0 (wisChangeBasis J b₁ hb₁ b₂ hb₂ f) =
      dGammaQExt J b₁ hb₁ T hT0 f := by
  have hsymm : (wisEquiv J b₂ hb₂).symm (wisChangeBasis J b₁ hb₁ b₂ hb₂ f) =
      (wisEquiv J b₁ hb₁).symm f := by
    simp [wisChangeBasis]
  unfold dGammaQExt
  by_cases h : (wisEquiv J b₁ hb₁).symm f ∈ ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain
  · have h2 : (wisEquiv J b₂ hb₂).symm (wisChangeBasis J b₁ hb₁ b₂ hb₂ f) ∈
        ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain := by rwa [hsymm]
    rw [dite_eq_left h2, dite_eq_left h]
    congr 2; exact Subtype.ext hsymm
  · have h2 : (wisEquiv J b₂ hb₂).symm (wisChangeBasis J b₁ hb₁ b₂ hb₂ f) ∉
        ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain := by rwa [hsymm]
    rw [dite_eq_right h2, dite_eq_right h]

/-- Unitary covariance of `dGammaQExt` under a `J`-intertwining unitary `U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂`. -/
lemma dGammaQExt_conjUnitary {ι₁ ι₂ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (J₁ : Conjugation ℌ₁) (b₁ : HilbertBasis ι₁ ℂ ℌ₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation ℌ₂) (b₂ : HilbertBasis ι₂ ℂ ℌ₂) (hb₂ : ∀ i, J₂.toEquiv (b₂ i) = b₂ i)
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂)
    (T : SelfAdjointOperator ℌ₁) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hUT0 : (SelfAdjointOperator.conjUnitary U T).toPMap.IsSemiboundedBelow 0)
    (f : Lp ℂ 2 (qMeasure ι₁)) :
    let V : Lp ℂ 2 (qMeasure ι₁) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι₂) :=
      (wisEquiv J₁ b₁ hb₁).symm.trans ((secondQuantUnitary U).trans (wisEquiv J₂ b₂ hb₂))
    dGammaQExt J₂ b₂ hb₂ (SelfAdjointOperator.conjUnitary U T) hUT0 (V f) =
      dGammaQExt J₁ b₁ hb₁ T hT0 f := by
  intro V
  have hop := dGamma_conjUnitary U T
  set q1 := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  set q2 := (dGamma (SelfAdjointOperator.conjUnitary U T)).form (dGamma_bddBelow_of_nonneg _ hUT0)
  have hconj_eq : q2 = conjUnitaryForm (secondQuantUnitary U) q1 := by
    have hclosed := conjUnitaryForm_isClosed (secondQuantUnitary U)
      ((dGamma T).form_isClosed (dGamma_bddBelow_of_nonneg T hT0))
    have hD1 := (dGamma T).form_hasFormCore_domain (dGamma_bddBelow_of_nonneg T hT0)
    have hD2 := (dGamma (SelfAdjointOperator.conjUnitary U T)).form_hasFormCore_domain
      (dGamma_bddBelow_of_nonneg _ hUT0)
    have hD_eq : (dGamma (SelfAdjointOperator.conjUnitary U T)).toPMap.domain =
        (dGamma T).toPMap.domain.map (secondQuantUnitary U).toLinearMap := by
      rw [← hop]; rfl
    have hcore_c : (conjUnitaryForm (secondQuantUnitary U) q1).HasFormCore
        (dGamma (SelfAdjointOperator.conjUnitary U T)).toPMap.domain := by
      rw [hD_eq]
      exact conjUnitaryForm_hasFormCore (secondQuantUnitary U) hD1
    have hagree : ∀ x : (dGamma (SelfAdjointOperator.conjUnitary U T)).toPMap.domain,
        q2.eval ⟨x.1, hD2.le_domain x.2⟩ =
          (conjUnitaryForm (secondQuantUnitary U) q1).eval ⟨x.1, hcore_c.le_domain x.2⟩ := fun x => by
      rw [(dGamma (SelfAdjointOperator.conjUnitary U T)).form_eval_domain (dGamma_bddBelow_of_nonneg _ hUT0) x]
      have hx1 : (secondQuantUnitary U).symm x.1 ∈ (dGamma T).toPMap.domain :=
        mem_domain_symm_of_mem_map (secondQuantUnitary U) (dGamma T).toPMap.domain (hD_eq ▸ x.2)
      rw [conjUnitaryForm_eval (secondQuantUnitary U) q1 _ (hD1.le_domain hx1),
        (dGamma T).form_eval_domain (dGamma_bddBelow_of_nonneg T hT0) ⟨(secondQuantUnitary U).symm x.1, hx1⟩]
      have happ : (dGamma (SelfAdjointOperator.conjUnitary U T)).toPMap x =
          secondQuantUnitary U ((dGamma T).toPMap ⟨(secondQuantUnitary U).symm x.1, hx1⟩) := by
        have h1 := congrArg SelfAdjointOperator.toPMap hop.symm
        have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h1
        have hx' : x.1 ∈ (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain :=
          Submodule.mem_map.mpr ⟨(secondQuantUnitary U).symm x.1, hx1,
            (secondQuantUnitary U).apply_symm_apply x.1⟩
        have h2 := @hfun x.1 x.2 hx'
        rw [h2]
        have hsubx : (⟨x.1, hx'⟩ : (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain) =
            ⟨secondQuantUnitary U ((secondQuantUnitary U).symm x.1),
              Submodule.mem_map_of_mem hx1⟩ :=
          Subtype.ext ((secondQuantUnitary U).apply_symm_apply x.1).symm
        rw [hsubx]
        exact conjUnitary_apply (secondQuantUnitary U) (dGamma T).toPMap ⟨(secondQuantUnitary U).symm x.1, hx1⟩
      rw [happ, ← LinearIsometryEquiv.inner_map_map (secondQuantUnitary U).symm,
        LinearIsometryEquiv.symm_apply_apply]
    exact SemiboundedForm.eq_of_hasFormCore_eq
      ((dGamma (SelfAdjointOperator.conjUnitary U T)).form_isClosed (dGamma_bddBelow_of_nonneg _ hUT0))
      hclosed hD2 hcore_c hagree
  unfold dGammaQExt
  change (open scoped Classical in
      if hf : (wisEquiv J₂ b₂ hb₂).symm (V f) ∈ q2.domain then
        ENNReal.ofReal (q2.eval ⟨(wisEquiv J₂ b₂ hb₂).symm (V f), hf⟩)
      else ⊤) =
    (open scoped Classical in
      if hf : (wisEquiv J₁ b₁ hb₁).symm f ∈ q1.domain then
        ENNReal.ofReal (q1.eval ⟨(wisEquiv J₁ b₁ hb₁).symm f, hf⟩)
      else ⊤)
  have hsymm : (wisEquiv J₂ b₂ hb₂).symm (V f) = secondQuantUnitary U ((wisEquiv J₁ b₁ hb₁).symm f) := by
    simp [V]
  rw [hsymm, hconj_eq]
  have hmem_iff : secondQuantUnitary U ((wisEquiv J₁ b₁ hb₁).symm f) ∈
      (conjUnitaryForm (secondQuantUnitary U) q1).domain ↔ (wisEquiv J₁ b₁ hb₁).symm f ∈ q1.domain := by
    constructor
    · intro h
      have h1 := mem_domain_symm_of_mem_map (secondQuantUnitary U) q1.domain h
      rwa [(secondQuantUnitary U).symm_apply_apply] at h1
    · exact Submodule.mem_map_of_mem
  by_cases h1 : (wisEquiv J₁ b₁ hb₁).symm f ∈ q1.domain
  · have h2 : secondQuantUnitary U ((wisEquiv J₁ b₁ hb₁).symm f) ∈
        (conjUnitaryForm (secondQuantUnitary U) q1).domain := hmem_iff.2 h1
    rw [dite_eq_left h2, dite_eq_left h1]
    congr 1
    have h1' : (secondQuantUnitary U).symm (secondQuantUnitary U ((wisEquiv J₁ b₁ hb₁).symm f)) ∈ q1.domain := by
      rwa [(secondQuantUnitary U).symm_apply_apply]
    rw [conjUnitaryForm_eval (secondQuantUnitary U) q1 _ h1']
    congr 1
    exact Subtype.ext ((secondQuantUnitary U).symm_apply_apply _)
  · have h2 : secondQuantUnitary U ((wisEquiv J₁ b₁ hb₁).symm f) ∉
        (conjUnitaryForm (secondQuantUnitary U) q1).domain := fun h => h1 (hmem_iff.1 h)
    rw [dite_eq_right h2, dite_eq_right h1]

/-- Canonical Hilbert basis index set of a complete complex Hilbert space `K`. -/
private def canonicalBasisIdx (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : Type u :=
  ↥(exists_hilbertBasis ℂ K).choose

/-- Canonical Hilbert basis of a complete complex Hilbert space `K`. -/
private def canonicalBasis (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : HilbertBasis (canonicalBasisIdx K) ℂ K :=
  (exists_hilbertBasis ℂ K).choose_spec.choose

/-- Extended `ℝ≥0∞`-valued quadratic form of `dΓ(T) ⊗ 1_K` on `Lp K 2 (qMeasure ι)` for an
arbitrary complete complex Hilbert space `K` (no separability assumption required). -/
def dGammaTensorForm {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι)) : ℝ≥0∞ :=
  ∑' α : canonicalBasisIdx K,
    dGammaQExt J b hb T hT0 ((innerSL ℂ (canonicalBasis K α)).compLp Ψ)

lemma dGammaTensorForm_zero {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0) :
    dGammaTensorForm (K := K) J b hb T hT0 0 = 0 := by
  unfold dGammaTensorForm
  simp [compLp_zero_eq, dGammaQExt_zero]

lemma dGammaTensorForm_prodState {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (φ : Lp ℂ 2 (qMeasure ι)) (v : K) :
    dGammaTensorForm (K := K) J b hb T hT0 (prodState φ v) =
      ENNReal.ofReal (‖v‖ ^ 2) * dGammaQExt J b hb T hT0 φ := by
  unfold dGammaTensorForm
  have hcoord : ∀ α : canonicalBasisIdx K,
      (innerSL ℂ (canonicalBasis K α)).compLp (prodState φ v) = ⟪canonicalBasis K α, v⟫_ℂ • φ := fun α => by
    apply Lp.ext
    filter_upwards [(innerSL ℂ (canonicalBasis K α)).coeFn_compLp (prodState φ v),
      prodState_coeFn φ v, Lp.coeFn_smul ⟪canonicalBasis K α, v⟫_ℂ φ] with q h1 h2 h3
    rw [h1, h2, h3, innerSL_apply_apply, inner_smul_right, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hcoord, dGammaQExt_smul, ENNReal.tsum_mul_right]
  congr 1
  have hparseval : HasSum (fun α : canonicalBasisIdx K => ‖⟪canonicalBasis K α, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
    have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((canonicalBasis K).repr v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply] at h1
    exact h1
  rw [← hparseval.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hparseval.summable]

lemma dGammaTensorForm_complex
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (φ : Lp ℂ 2 (qMeasure ι)) :
    dGammaTensorForm (K := ℂ) J b hb T hT0 φ = dGammaQExt J b hb T hT0 φ := by
  have h1 : prodState φ (1 : ℂ) = φ := by
    apply Lp.ext; filter_upwards [prodState_coeFn φ (1 : ℂ)] with q hq; simp [hq]
  rw [← h1, dGammaTensorForm_prodState, h1]
  simp

lemma dGammaTensorForm_mono {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {T₁ T₂ : SelfAdjointOperator ℌ}
    (hT₁ : T₁.toPMap.IsSemiboundedBelow 0) (hT₂ : T₂.toPMap.IsSemiboundedBelow 0)
    (hdom : T₂.toPMap.domain ≤ T₁.toPMap.domain)
    (hle : ∀ x : T₂.toPMap.domain,
      (⟪(x : ℌ), T₁.toPMap ⟨x.1, hdom x.2⟩⟫_ℂ).re ≤ (⟪(x : ℌ), T₂.toPMap x⟫_ℂ).re)
    (Ψ : Lp K 2 (qMeasure ι)) :
    dGammaTensorForm J b hb T₁ hT₁ Ψ ≤ dGammaTensorForm J b hb T₂ hT₂ Ψ :=
  ENNReal.tsum_le_tsum fun _ => dGammaQExt_mono J b hb hT₁ hT₂ hdom hle _

lemma dGammaTensorForm_smulReal {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    {c : ℝ} (hc : 0 < c) (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hcT0 : (smulRealSelfAdjoint c hc T).toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι)) :
    dGammaTensorForm J b hb (smulRealSelfAdjoint c hc T) hcT0 Ψ =
      ENNReal.ofReal c * dGammaTensorForm J b hb T hT0 Ψ := by
  unfold dGammaTensorForm
  simp_rw [dGammaQExt_smulReal J b hb hc T hT0 hcT0, ENNReal.tsum_mul_left]

lemma dGammaTensorForm_wisChangeBasis {ι₁ ι₂ : Type*}
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι₁)) :
    dGammaTensorForm J b₂ hb₂ T hT0 (lpTensorUnitary (wisChangeBasis J b₁ hb₁ b₂ hb₂) Ψ) =
      dGammaTensorForm J b₁ hb₁ T hT0 Ψ := by
  unfold dGammaTensorForm
  refine tsum_congr fun α => ?_
  rw [innerSL_compLp_lpTensorUnitary, dGammaQExt_wisChangeBasis]

lemma dGammaTensorForm_conjUnitary {ι₁ ι₂ ℌ₁ ℌ₂ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J₁ : Conjugation ℌ₁) (b₁ : HilbertBasis ι₁ ℂ ℌ₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation ℌ₂) (b₂ : HilbertBasis ι₂ ℂ ℌ₂) (hb₂ : ∀ i, J₂.toEquiv (b₂ i) = b₂ i)
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂)
    (T : SelfAdjointOperator ℌ₁) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hUT0 : (SelfAdjointOperator.conjUnitary U T).toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι₁)) :
    let V : Lp ℂ 2 (qMeasure ι₁) ≃ₗᵢ[ℂ] Lp ℂ 2 (qMeasure ι₂) :=
      (wisEquiv J₁ b₁ hb₁).symm.trans ((secondQuantUnitary U).trans (wisEquiv J₂ b₂ hb₂))
    dGammaTensorForm J₂ b₂ hb₂ (SelfAdjointOperator.conjUnitary U T) hUT0 (lpTensorUnitary V Ψ) =
      dGammaTensorForm J₁ b₁ hb₁ T hT0 Ψ := by
  intro V
  unfold dGammaTensorForm
  refine tsum_congr fun α => ?_
  rw [innerSL_compLp_lpTensorUnitary]
  exact dGammaQExt_conjUnitary J₁ b₁ hb₁ J₂ b₂ hb₂ U T hT0 hUT0 _

/-- **Scalar energy-relative Q-space field bound (T2)** for a `J`-real vector `h : ℌ`:
`∫⁻ q, ‖(qField b h) q‖² ‖f q‖² dμ ≤ 4 C² dGammaQExt T f + 2 ‖h‖² ‖f‖²`. -/
theorem lintegral_qField_sq_mul_scalar_le_real
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {h : ℌ} (hh : J.IsReal h) {C : ℝ}
    (hC : ∀ x : T.toPMap.domain, ‖⟪h, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (f : Lp ℂ 2 (qMeasure ι)) :
    ∫⁻ q, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 * ‖(f : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (4 * C ^ 2) * dGammaQExt J b hb T hT0 f +
        ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖f‖ ^ 2) := by
  set q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  by_cases hf : (wisEquiv J b hb).symm f ∈ q.domain
  · set ψ : FockSpace ℌ := (wisEquiv J b hb).symm f
    have hmem : ψ ∈ createDomain h := dGamma_form_domain_le_createDomain T hT0 h hC hf
    have hbd := norm_fieldOp_sq_le_dGamma_form T hT0 h hC ⟨ψ, hf⟩
    have hcoe := wisEquiv_fieldOp_real_coeFn J b hb hh ⟨ψ, hmem⟩
    have hUf : wisEquiv J b hb ψ = f := (wisEquiv J b hb).apply_symm_apply f
    rw [hUf] at hcoe
    have hlhs : ∫⁻ x, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) x‖ ^ 2 * ‖(f : QSpace ι → ℂ) x‖ ^ 2) ∂qMeasure ι =
        ENNReal.ofReal (‖(fieldOp h) ⟨ψ, hmem⟩‖ ^ 2) := by
      have hnorm_U : ‖(fieldOp h) ⟨ψ, hmem⟩‖ = ‖wisEquiv J b hb ((fieldOp h) ⟨ψ, hmem⟩)‖ :=
        ((wisEquiv J b hb).norm_map _).symm
      rw [hnorm_U, lp_ofReal_norm_sq_eq_lintegral]
      refine lintegral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      have hx' : (wisEquiv J b hb ((fieldOp h) ⟨ψ, hmem⟩) : QSpace ι → ℂ) x =
          (qField b h : QSpace ι → ℂ) x * (f : QSpace ι → ℂ) x := hx
      rw [hx', norm_mul, mul_pow]
    rw [hlhs]
    have hψ_norm : ‖ψ‖ = ‖f‖ := (wisEquiv J b hb).symm.norm_map f
    rw [hψ_norm] at hbd
    have hdG : dGammaQExt J b hb T hT0 f = ENNReal.ofReal (q.eval ⟨ψ, hf⟩) := by
      unfold dGammaQExt; split_ifs with h'
      · rfl
      · exact absurd hf h'
    rw [hdG]
    have hqnn : 0 ≤ q.eval ⟨ψ, hf⟩ :=
      selfAdjoint_form_eval_nonneg (dGamma T) (dGamma_isSemiboundedBelow_zero T hT0)
        (dGamma_bddBelow_of_nonneg T hT0) ⟨ψ, hf⟩
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * C ^ 2),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) hqnn) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hbd
  · have hdG : dGammaQExt J b hb T hT0 f = ⊤ := by
      unfold dGammaQExt; split_ifs with h'
      · exact absurd h' hf
      · rfl
    rw [hdG]
    by_cases hC0 : C = 0
    · subst hC0
      have hh0 : h = 0 := by
        have horth : ∀ x : T.toPMap.domain, ⟪h, (x : ℌ)⟫_ℂ = 0 := fun x => by
          have hx := hC x; simp only [zero_pow two_ne_zero, zero_mul] at hx
          exact norm_eq_zero.1 (by nlinarith [norm_nonneg ⟪h, (x : ℌ)⟫_ℂ])
        have hcl : ∀ x ∈ closure (T.toPMap.domain : Set ℌ), ⟪h, x⟫_ℂ = 0 :=
          closure_minimal (fun x hx => horth ⟨x, hx⟩)
            (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
        have hself := hcl h (T.dense_domain h)
        exact inner_self_eq_zero.1 hself
      have hqf0 : qField b h = 0 := by rw [hh0]; simp [qField]
      have hlhs0 : ∫⁻ q, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 * ‖(f : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 (qMeasure ι) => (g : QSpace ι → ℂ)) hqf0),
          Lp.coeFn_zero ℂ 2 (qMeasure ι)] with x h1 h2
        rw [h1, h2]; simp
      rw [hlhs0]; exact zero_le
    · have hpos : ENNReal.ofReal (4 * C ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [ENNReal.mul_top hpos, top_add]
      exact le_top

/-- **Vector-valued energy-relative Q-space field bound (T2)** for a `J`-real vector `h : ℌ`
and arbitrary Hilbert space `K`:
`∫⁻ q, ‖(qField b h) q‖² ‖Ψ q‖_K² dμ ≤ 4 C² dGammaTensorForm T Ψ + 2 ‖h‖² ‖Ψ‖²`. -/
theorem lintegral_qField_sq_mul_norm_sq_le_real
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    {h : ℌ} (hh : J.IsReal h) {C : ℝ}
    (hC : ∀ x : T.toPMap.domain, ‖⟪h, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (Ψ : Lp K 2 (qMeasure ι)) :
    ∫⁻ q, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (4 * C ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
        ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖Ψ‖ ^ 2) := by
  have hsupp := ae_norm_sq_eq_tsum_support (canonicalBasis K) Ψ
  let S : Set (canonicalBasisIdx K) :=
    {α : canonicalBasisIdx K | (innerSL ℂ (canonicalBasis K α)).compLp Ψ ≠ 0}
  have _ : Countable S := hsupp.1.to_subtype
  have hae_mul : (fun q => ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2)) =ᵐ[qMeasure ι]
      fun q => ∑' α : S, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 *
        ‖((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ : QSpace ι → ℂ) q‖ ^ 2) := by
    filter_upwards [hsupp.2] with q hq
    rw [ENNReal.ofReal_mul (sq_nonneg _), hq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hmeas_S : ∀ α : S,
      AEMeasurable (fun a : QSpace ι => ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) a‖ ^ 2 *
        ‖((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ : QSpace ι → ℂ) a‖ ^ 2)) (qMeasure ι) := fun α => by
    simpa [Pi.pow_apply, Pi.mul_apply] using
      (((Lp.aestronglyMeasurable (qField b h)).norm.pow 2).mul
        ((Lp.aestronglyMeasurable ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ)).norm.pow 2)).aemeasurable.ennreal_ofReal
  rw [lintegral_congr_ae hae_mul, lintegral_tsum hmeas_S]
  have hterm : ∀ α : S,
      ∫⁻ q, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 *
          ‖((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι ≤
        ENNReal.ofReal (4 * C ^ 2) * dGammaQExt J b hb T hT0 ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ) +
          ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖(innerSL ℂ (canonicalBasis K α.1)).compLp Ψ‖ ^ 2) :=
    fun α => lintegral_qField_sq_mul_scalar_le_real J b hb T hT0 hh hC _
  calc ∑' α : S, ∫⁻ q, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 *
          ‖((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ : QSpace ι → ℂ) q‖ ^ 2) ∂qMeasure ι
      ≤ ∑' α : S, (ENNReal.ofReal (4 * C ^ 2) *
            dGammaQExt J b hb T hT0 ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ) +
          ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖(innerSL ℂ (canonicalBasis K α.1)).compLp Ψ‖ ^ 2)) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (4 * C ^ 2) * (∑' α : S,
          dGammaQExt J b hb T hT0 ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ)) +
        ∑' α : S, ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖(innerSL ℂ (canonicalBasis K α.1)).compLp Ψ‖ ^ 2) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (4 * C ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
        ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖Ψ‖ ^ 2) := by
        congr 1
        · congr 1
          unfold dGammaTensorForm
          rw [tsum_subtype S (fun α => dGammaQExt J b hb T hT0 ((innerSL ℂ (canonicalBasis K α)).compLp Ψ))]
          refine tsum_congr fun α => ?_
          by_cases hα : α ∈ S
          · simp [Set.indicator_of_mem hα]
          · have h0 : (innerSL ℂ (canonicalBasis K α)).compLp Ψ = 0 := by by_contra hne; exact hα hne
            simp [Set.indicator_of_notMem hα, h0, dGammaQExt_zero]
        · rw [norm_sq_eq_tsum_innerSL_compLp (canonicalBasis K) Ψ]
          have hsumm := (summable_norm_sq_innerSL_compLp (canonicalBasis K) Ψ).mul_left (2 * ‖h‖ ^ 2)
          rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm,
            tsum_subtype S (fun α => ENNReal.ofReal (2 * ‖h‖ ^ 2 * ‖(innerSL ℂ (canonicalBasis K α)).compLp Ψ‖ ^ 2))]
          refine tsum_congr fun α => ?_
          by_cases hα : α ∈ S
          · simp [Set.indicator_of_mem hα]
          · have h0 : (innerSL ℂ (canonicalBasis K α)).compLp Ψ = 0 := by by_contra hne; exact hα hne
            simp [Set.indicator_of_notMem hα, h0]

/-- **Vector-valued energy-relative Q-space field bound (T2)** for a GENERAL (not necessarily `J`-real)
vector `h : ℌ`, by splitting `h = u + i v` into `J`-real parts `u = ½ (h + J h)` and
`v = (-i/2) (h - J h)`:
`∫⁻ q, ‖(qField b h) q‖² ‖Ψ q‖_K² dμ ≤ 8 C² dGammaTensorForm T Ψ + 4 ‖h‖² ‖Ψ‖²`. -/
theorem lintegral_qField_sq_mul_norm_sq_le
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (T : SelfAdjointOperator ℌ) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (h : ℌ) {C : ℝ}
    (hC1 : ∀ x : T.toPMap.domain, ‖⟪h, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (hC2 : ∀ x : T.toPMap.domain, ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (Ψ : Lp K 2 (qMeasure ι)) :
    ∫⁻ q, ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2) ∂qMeasure ι ≤
      ENNReal.ofReal (8 * C ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
        ENNReal.ofReal (4 * ‖h‖ ^ 2 * ‖Ψ‖ ^ 2) := by
  let u : ℌ := ((1 / 2 : ℝ) : ℂ) • (h + J.toEquiv h)
  let v : ℌ := (-Complex.I * ((1 / 2 : ℝ) : ℂ)) • (h - J.toEquiv h)
  have hu_real : J.IsReal u := by
    change J.toEquiv u = u; dsimp only [u]
    rw [map_smulₛₗ, Complex.conj_ofReal, map_add, J.involutive, add_comm]
  have hv_real : J.IsReal v := by
    change J.toEquiv v = v; dsimp only [v]
    rw [map_smulₛₗ, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, map_sub, J.involutive,
      ← neg_sub h (J.toEquiv h), smul_neg, ← neg_smul]
    congr 1; ring
  have hdecomp : h = u + Complex.I • v := by
    dsimp only [u, v]
    rw [smul_smul, show Complex.I * (-Complex.I * ((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by
      push_cast; have hI : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
      linear_combination -(1 / 2 : ℂ) * hI]
    rw [← smul_add, show (h + J.toEquiv h) + (h - J.toEquiv h) = (2 : ℂ) • h by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hnorm_sum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖h‖ ^ 2 := by
    have h1 : ‖u‖ ^ 2 = (1 / 4 : ℝ) * ‖h + J.toEquiv h‖ ^ 2 := by
      dsimp only [u]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
    have h2 : ‖v‖ ^ 2 = (1 / 4 : ℝ) * ‖h - J.toEquiv h‖ ^ 2 := by
      dsimp only [v]
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), mul_pow]; ring
    have hpar := parallelogram_law_with_norm ℂ h (J.toEquiv h)
    have hJn : ‖J.toEquiv h‖ = ‖h‖ := J.norm_map h
    rw [hJn] at hpar
    linarith
  have hCu : ∀ x : T.toPMap.domain, ‖⟪u, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re := fun x => by
    have htr : ‖⟪u, (x : ℌ)⟫_ℂ‖ ≤ (1 / 2 : ℝ) * (‖⟪h, (x : ℌ)⟫_ℂ‖ + ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖) := by
      dsimp only [u]
      rw [inner_smul_left, inner_add_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htr 2
    have hsq2 : ((1 / 2 : ℝ) * (‖⟪h, (x : ℌ)⟫_ℂ‖ + ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖)) ^ 2 ≤
        (1 / 2 : ℝ) * (‖⟪h, (x : ℌ)⟫_ℂ‖ ^ 2 + ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖⟪h, (x : ℌ)⟫_ℂ‖ - ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖)]
    linarith [hC1 x, hC2 x]
  have hCv : ∀ x : T.toPMap.domain, ‖⟪v, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re := fun x => by
    have htr : ‖⟪v, (x : ℌ)⟫_ℂ‖ ≤ (1 / 2 : ℝ) * (‖⟪h, (x : ℌ)⟫_ℂ‖ + ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖) := by
      dsimp only [v]
      rw [inner_smul_left, inner_sub_left, norm_mul, map_mul, map_neg, Complex.conj_I, neg_neg,
        Complex.conj_ofReal, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htr 2
    have hsq2 : ((1 / 2 : ℝ) * (‖⟪h, (x : ℌ)⟫_ℂ‖ + ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖)) ^ 2 ≤
        (1 / 2 : ℝ) * (‖⟪h, (x : ℌ)⟫_ℂ‖ ^ 2 + ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖⟪h, (x : ℌ)⟫_ℂ‖ - ‖⟪J.toEquiv h, (x : ℌ)⟫_ℂ‖)]
    linarith [hC1 x, hC2 x]
  have hpyth : (fun q => ENNReal.ofReal (‖(qField b h : QSpace ι → ℂ) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2)) =ᵐ[qMeasure ι]
      fun q => ENNReal.ofReal (‖(qField b u : QSpace ι → ℂ) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2) +
        ENNReal.ofReal (‖(qField b v : QSpace ι → ℂ) q‖ ^ 2 * ‖(Ψ : QSpace ι → K) q‖ ^ 2) := by
    have hqf : qField b h = qField b u + Complex.I • qField b v := by
      conv_lhs => rw [hdecomp]
      simp only [qField, map_add, map_smul]
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 (qMeasure ι) => (g : QSpace ι → ℂ)) hqf),
      Lp.coeFn_add (qField b u) (Complex.I • qField b v),
      Lp.coeFn_smul Complex.I (qField b v),
      qField_real_im_zero hb hu_real, qField_real_im_zero hb hv_real] with q h1 h2 h3 him_u him_v
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hsq : ‖(qField b u : QSpace ι → ℂ) q + Complex.I * (qField b v : QSpace ι → ℂ) q‖ ^ 2 =
        ‖(qField b u : QSpace ι → ℂ) q‖ ^ 2 + ‖(qField b v : QSpace ι → ℂ) q‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.normSq_apply]
      simp [him_u, him_v]
    rw [hsq]; ring
  have hmeas_u : AEMeasurable
      (fun a : QSpace ι => ENNReal.ofReal (‖(qField b u : QSpace ι → ℂ) a‖ ^ 2 * ‖(Ψ : QSpace ι → K) a‖ ^ 2))
      (qMeasure ι) := by
    simpa [Pi.pow_apply, Pi.mul_apply] using
      (((Lp.aestronglyMeasurable (qField b u)).norm.pow 2).mul
        ((Lp.aestronglyMeasurable Ψ).norm.pow 2)).aemeasurable.ennreal_ofReal
  rw [lintegral_congr_ae hpyth, lintegral_add_left' hmeas_u]
  have hbu := lintegral_qField_sq_mul_norm_sq_le_real J b hb T hT0 hu_real hCu Ψ
  have hbv := lintegral_qField_sq_mul_norm_sq_le_real J b hb T hT0 hv_real hCv Ψ
  calc _ ≤ (ENNReal.ofReal (4 * C ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
            ENNReal.ofReal (2 * ‖u‖ ^ 2 * ‖Ψ‖ ^ 2)) +
          (ENNReal.ofReal (4 * C ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
            ENNReal.ofReal (2 * ‖v‖ ^ 2 * ‖Ψ‖ ^ 2)) := add_le_add hbu hbv
    _ = (ENNReal.ofReal (4 * C ^ 2) + ENNReal.ofReal (4 * C ^ 2)) * dGammaTensorForm J b hb T hT0 Ψ +
          (ENNReal.ofReal (2 * ‖u‖ ^ 2 * ‖Ψ‖ ^ 2) + ENNReal.ofReal (2 * ‖v‖ ^ 2 * ‖Ψ‖ ^ 2)) := by
        rw [add_mul]; ac_rfl
    _ ≤ ENNReal.ofReal (8 * C ^ 2) * dGammaTensorForm J b hb T hT0 Ψ +
          ENNReal.ofReal (4 * ‖h‖ ^ 2 * ‖Ψ‖ ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
        · linarith
        · nlinarith [hnorm_sum, sq_nonneg ‖Ψ‖]

end DGammaTensorForm

/-! ### Section 3: Product Factorization of `QSpace (ι₁ ⊕ ι₂)`, Slicing, Pullback, and Block `dΓ` -/

section QSpaceSplit

variable {ι₁ ι₂ : Type*}

/-- Measurable equivalence `QSpace (ι₁ ⊕ ι₂) ≃ᵐ QSpace ι₁ × QSpace ι₂`. -/
def qSpaceSumEquiv (ι₁ ι₂ : Type*) : QSpace (ι₁ ⊕ ι₂) ≃ᵐ QSpace ι₁ × QSpace ι₂ where
  toFun q := (fun i => q (Sum.inl i), fun j => q (Sum.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv q := by funext x; cases x <;> rfl
  right_inv p := by rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j))
  measurable_invFun := measurable_pi_iff.mpr fun x => by
    cases x with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd

/-- `qSpaceSumEquiv` pushes `qMeasure (ι₁ ⊕ ι₂)` forward to `(qMeasure ι₁).prod (qMeasure ι₂)`. -/
theorem measurePreserving_qSpaceSumEquiv (ι₁ ι₂ : Type*) :
    MeasurePreserving (qSpaceSumEquiv ι₁ ι₂) (qMeasure (ι₁ ⊕ ι₂))
      ((qMeasure ι₁).prod (qMeasure ι₂)) := by
  classical
  refine ⟨(qSpaceSumEquiv ι₁ ι₂).measurable, ?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  -- Prove for fixed `A` and `B` using π-λ induction on `squareCylinders` for `B`, then for `A`!
  have hcyl : ∀ (s₁ : Finset ι₁) (U₁ : ι₁ → Set ℝ) (s₂ : Finset ι₂) (U₂ : ι₂ → Set ℝ),
      (∀ i ∈ s₁, MeasurableSet (U₁ i)) → (∀ j ∈ s₂, MeasurableSet (U₂ j)) →
      ((qMeasure (ι₁ ⊕ ι₂)).map (qSpaceSumEquiv ι₁ ι₂)) (((s₁ : Set ι₁).pi U₁) ×ˢ ((s₂ : Set ι₂).pi U₂)) =
        qMeasure ι₁ ((s₁ : Set ι₁).pi U₁) * qMeasure ι₂ ((s₂ : Set ι₂).pi U₂) := by
    intro s₁ U₁ s₂ U₂ hU₁ hU₂
    have hA_m : MeasurableSet ((s₁ : Set ι₁).pi U₁) := MeasurableSet.pi s₁.countable_toSet hU₁
    have hB_m : MeasurableSet ((s₂ : Set ι₂).pi U₂) := MeasurableSet.pi s₂.countable_toSet hU₂
    rw [Measure.map_apply (qSpaceSumEquiv ι₁ ι₂).measurable (hA_m.prod hB_m)]
    have hpre : (qSpaceSumEquiv ι₁ ι₂) ⁻¹' (((s₁ : Set ι₁).pi U₁) ×ˢ ((s₂ : Set ι₂).pi U₂)) =
        ((s₁.disjSum s₂ : Finset (ι₁ ⊕ ι₂)) : Set (ι₁ ⊕ ι₂)).pi (Sum.elim U₁ U₂) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_disjSum,
        qSpaceSumEquiv, MeasurableEquiv.coe_mk]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        cases x with
        | inl i => exact h1 i (by simpa using hx)
        | inr j => exact h2 j (by simpa using hx)
      · intro h
        exact ⟨fun i hi => h (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩),
          fun j hj => h (Sum.inr j) (Or.inr ⟨j, hj, rfl⟩)⟩
    rw [hpre]
    dsimp only [qMeasure]
    rw [Measure.infinitePi_pi (fun _ => stdGauss1D) (fun x hx => by
        cases x with
        | inl i => exact hU₁ i (by simpa using hx)
        | inr j => exact hU₂ j (by simpa using hx)),
      Measure.infinitePi_pi (fun _ => stdGauss1D) hU₁,
      Measure.infinitePi_pi (fun _ => stdGauss1D) hU₂,
      Finset.prod_disjSum]
    rfl
  -- Fix `s₁, U₁` first and extend `B` from `squareCylinders` to all measurable `B` via `Measure.ext_of_generateFrom_of_iUnion`!
  have hleft_cyl : ∀ (s₁ : Finset ι₁) (U₁ : ι₁ → Set ℝ), (∀ i ∈ s₁, MeasurableSet (U₁ i)) →
      ((qMeasure (ι₁ ⊕ ι₂)).map (qSpaceSumEquiv ι₁ ι₂)) (((s₁ : Set ι₁).pi U₁) ×ˢ B) =
        qMeasure ι₁ ((s₁ : Set ι₁).pi U₁) * qMeasure ι₂ B := by
    intro s₁ U₁ hU₁
    let μL : Measure (QSpace ι₂) :=
      (((qMeasure (ι₁ ⊕ ι₂)).map (qSpaceSumEquiv ι₁ ι₂)).restrict (((s₁ : Set ι₁).pi U₁) ×ˢ Set.univ)).map Prod.snd
    let μR : Measure (QSpace ι₂) := qMeasure ι₁ ((s₁ : Set ι₁).pi U₁) • qMeasure ι₂
    have hμL_eq : ∀ S : Set (QSpace ι₂), MeasurableSet S →
        μL S = ((qMeasure (ι₁ ⊕ ι₂)).map (qSpaceSumEquiv ι₁ ι₂)) (((s₁ : Set ι₁).pi U₁) ×ˢ S) := fun S hS => by
      dsimp only [μL]
      rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (hS.preimage measurable_snd)]
      congr 1; ext ⟨q₁, q₂⟩; simp [Set.mem_prod, and_comm]
    have hμL_fin : μL Set.univ ≠ ⊤ := by
      rw [hμL_eq Set.univ MeasurableSet.univ]
      exact ne_top_of_le_ne_top (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have hmeas_eq : μL = μR := by
      refine Measure.ext_of_generateFrom_of_iUnion
        (squareCylinders (fun _ : ι₂ => {S : Set ℝ | MeasurableSet S}))
        (fun _ : ℕ => Set.univ)
        (generateFrom_squareCylinders (α := fun _ : ι₂ => ℝ)).symm
        (isPiSystem_squareCylinders
          (fun _ => fun s hs t ht _ => Set.mem_ofPred_eq.mpr
            ((Set.mem_ofPred_eq.mp hs).inter (Set.mem_ofPred_eq.mp ht)))
          (fun _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ))
        (by ext _; simp)
        (fun _ => ⟨∅, fun _ => Set.univ, fun _ _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ, by simp⟩)
        (fun _ => hμL_fin) ?_
      rintro S ⟨s₂, U₂, hU₂, rfl⟩
      have hU₂' : ∀ j ∈ s₂, MeasurableSet (U₂ j) := fun j _ => Set.mem_ofPred_eq.mp (hU₂ j (Set.mem_univ j))
      rw [hμL_eq _ (MeasurableSet.pi s₂.countable_toSet hU₂')]
      dsimp only [μR]
      rw [Measure.smul_apply, smul_eq_mul]
      exact hcyl s₁ U₁ s₂ U₂ hU₁ hU₂'
    have hB_eval := congrArg (fun m : Measure (QSpace ι₂) => m B) hmeas_eq
    rw [hμL_eq B hB] at hB_eval
    simpa [μR, smul_eq_mul] using hB_eval
  -- Now extend `A` from `squareCylinders` to all measurable `A` in the exact same way!
  let νL : Measure (QSpace ι₁) :=
    (((qMeasure (ι₁ ⊕ ι₂)).map (qSpaceSumEquiv ι₁ ι₂)).restrict (Set.univ ×ˢ B)).map Prod.fst
  let νR : Measure (QSpace ι₁) := qMeasure ι₂ B • qMeasure ι₁
  have hνL_eq : ∀ S : Set (QSpace ι₁), MeasurableSet S →
      νL S = ((qMeasure (ι₁ ⊕ ι₂)).map (qSpaceSumEquiv ι₁ ι₂)) (S ×ˢ B) := fun S hS => by
    dsimp only [νL]
    rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (hS.preimage measurable_fst)]
    congr 1; ext ⟨q₁, q₂⟩; simp [Set.mem_prod]
  have hνL_fin : νL Set.univ ≠ ⊤ := by
    rw [hνL_eq Set.univ MeasurableSet.univ]
    exact ne_top_of_le_ne_top (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have hmeas_eq : νL = νR := by
    refine Measure.ext_of_generateFrom_of_iUnion
      (squareCylinders (fun _ : ι₁ => {S : Set ℝ | MeasurableSet S}))
      (fun _ : ℕ => Set.univ)
      (generateFrom_squareCylinders (α := fun _ : ι₁ => ℝ)).symm
      (isPiSystem_squareCylinders
        (fun _ => fun s hs t ht _ => Set.mem_ofPred_eq.mpr
          ((Set.mem_ofPred_eq.mp hs).inter (Set.mem_ofPred_eq.mp ht)))
        (fun _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ))
      (by ext _; simp)
      (fun _ => ⟨∅, fun _ => Set.univ, fun _ _ => Set.mem_ofPred_eq.mpr MeasurableSet.univ, by simp⟩)
      (fun _ => hνL_fin) ?_
    rintro S ⟨s₁, U₁, hU₁, rfl⟩
    have hU₁' : ∀ i ∈ s₁, MeasurableSet (U₁ i) := fun i _ => Set.mem_ofPred_eq.mp (hU₁ i (Set.mem_univ i))
    rw [hνL_eq _ (MeasurableSet.pi s₁.countable_toSet hU₁')]
    dsimp only [νR]
    rw [Measure.smul_apply, smul_eq_mul, mul_comm]
    exact hleft_cyl s₁ U₁ hU₁'
  have hA_eval := congrArg (fun m : Measure (QSpace ι₁) => m A) hmeas_eq
  rw [hνL_eq A hA] at hA_eval
  simpa [νR, smul_eq_mul, mul_comm] using hA_eval

/-- Helper: swap `(μ.prod ν)` a.e. property to `∀ᵐ y ∂ν, ∀ᵐ x ∂μ`. -/
private lemma ae_ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (hP : ∀ᵐ p ∂(μ.prod ν), P p) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := by
  have hsw : ∀ᵐ p ∂(ν.prod μ), P (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hP
  exact Measure.ae_ae_of_ae_prod hsw

/-- Measurable slice `q₁ ↦ Ψ (Sum.elim q₁ q₂)` in `Lp K 2 (qMeasure ι₁)` for fixed `q₂ : QSpace ι₂`. -/
def qSlice {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) (q₂ : QSpace ι₂) : Lp K 2 (qMeasure ι₁) :=
  open scoped Classical in
  if h : MemLp (fun q₁ : QSpace ι₁ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂)) 2 (qMeasure ι₁) then
    h.toLp (fun q₁ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂))
  else 0

lemma qSlice_memLp_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∀ᵐ q₂ ∂qMeasure ι₂,
      MemLp (fun q₁ : QSpace ι₁ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂)) 2 (qMeasure ι₁) := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod : MemLp (fun p : QSpace ι₁ × QSpace ι₂ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2))
      2 ((qMeasure ι₁).prod (qMeasure ι₂)) :=
    (Lp.memLp Ψ).comp_measurePreserving hmp
  have hint : Integrable (fun p : QSpace ι₁ × QSpace ι₂ => ‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2)‖ ^ 2)
      ((qMeasure ι₁).prod (qMeasure ι₂)) :=
    (memLp_two_iff_integrable_sq_norm hprod.aestronglyMeasurable).1 hprod
  let g := hprod.aestronglyMeasurable.mk _
  have hg_sm : StronglyMeasurable g := hprod.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae : ∀ᵐ q₂ ∂qMeasure ι₂,
      (fun q₁ : QSpace ι₁ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂)) =ᵐ[qMeasure ι₁]
        fun q₁ => g (q₁, q₂) :=
    ae_ae_swap_of_ae_prod hprod.aestronglyMeasurable.ae_eq_mk
  have hint_right := hint.prod_left_ae
  filter_upwards [hg_ae, hint_right] with q₂ hgeq hi
  have hmeas_q₂ : AEStronglyMeasurable
      (fun q₁ : QSpace ι₁ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂)) (qMeasure ι₁) :=
    (hg_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr hgeq.symm
  exact (memLp_two_iff_integrable_sq_norm hmeas_q₂).2 hi

lemma qSlice_coeFn_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∀ᵐ q₂ ∂qMeasure ι₂,
      (qSlice Ψ q₂ : QSpace ι₁ → K) =ᵐ[qMeasure ι₁]
        fun q₁ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂) := by
  filter_upwards [qSlice_memLp_ae Ψ] with q₂ hq₂
  unfold qSlice
  split_ifs with h
  · exact h.coeFn_toLp
  · exact absurd hq₂ h

/-- Fubini `L²` norm identity for `qSlice`:
`∫⁻ q₂, ENNReal.ofReal (‖qSlice Ψ q₂‖²) dμ₂ = ENNReal.ofReal (‖Ψ‖²)`. -/
theorem lintegral_norm_sq_qSlice {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∫⁻ q₂, ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2) ∂qMeasure ι₂ = ENNReal.ofReal (‖Ψ‖ ^ 2) := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod : MemLp (fun p : QSpace ι₁ × QSpace ι₂ => (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2))
      2 ((qMeasure ι₁).prod (qMeasure ι₂)) :=
    (Lp.memLp Ψ).comp_measurePreserving hmp
  have hae_eq : (fun q₂ => ENNReal.ofReal (‖qSlice Ψ q₂‖ ^ 2)) =ᵐ[qMeasure ι₂]
      fun q₂ => ∫⁻ q₁, ENNReal.ofReal (‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim q₁ q₂)‖ ^ 2) ∂qMeasure ι₁ := by
    filter_upwards [qSlice_coeFn_ae Ψ] with q₂ hq₂
    rw [lp_ofReal_norm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hq₂] with q₁ hq₁
    rw [hq₁]
  have hprod_meas : AEMeasurable
      (fun p : QSpace ι₁ × QSpace ι₂ => ENNReal.ofReal (‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2)‖ ^ 2))
      ((qMeasure ι₁).prod (qMeasure ι₂)) := by
    simpa [Pi.pow_apply] using (hprod.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_congr_ae hae_eq, ← lintegral_prod_symm _ hprod_meas, lp_ofReal_norm_sq_eq_lintegral]
  exact hmp.lintegral_comp_emb (qSpaceSumEquiv ι₁ ι₂).symm.measurableEmbedding
    (fun q => ENNReal.ofReal (‖(Ψ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2))

lemma compLp_qSlice_ae {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (L : K₁ →L[ℂ] K₂) (Ψ : Lp K₁ 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∀ᵐ q₂ ∂qMeasure ι₂, L.compLp (qSlice Ψ q₂) = qSlice (L.compLp Ψ) q₂ := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
      (L.compLp Ψ : QSpace (ι₁ ⊕ ι₂) → K₂) (Sum.elim p.1 p.2) =
        L ((Ψ : QSpace (ι₁ ⊕ ι₂) → K₁) (Sum.elim p.1 p.2)) :=
    hmp.quasiMeasurePreserving.ae (L.coeFn_compLp Ψ)
  have hcurry := ae_ae_swap_of_ae_prod hprod_ae
  filter_upwards [qSlice_coeFn_ae Ψ, qSlice_coeFn_ae (L.compLp Ψ), hcurry] with q₂ h1 h2 h3
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (qSlice Ψ q₂), h1, h2, h3] with q₁ ha hb hc hd
  rw [ha, hb, hc, hd]

lemma qSlice_zero_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    ∀ᵐ q₂ ∂qMeasure ι₂, qSlice (0 : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) q₂ = 0 := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
      ((0 : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) = 0 :=
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_zero K 2 (qMeasure (ι₁ ⊕ ι₂)))
  have hcurry := ae_ae_swap_of_ae_prod hprod_ae
  filter_upwards [qSlice_coeFn_ae (0 : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))), hcurry] with q₂ h1 h2
  apply Lp.ext
  filter_upwards [h1, h2, Lp.coeFn_zero K 2 (qMeasure ι₁)] with q₁ ha hb hc
  rw [ha, hb, hc]; rfl

lemma qSlice_add_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ Φ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∀ᵐ q₂ ∂qMeasure ι₂, qSlice (Ψ + Φ) q₂ = qSlice Ψ q₂ + qSlice Φ q₂ := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
      ((Ψ + Φ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) =
        (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) + (Φ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) :=
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_add Ψ Φ)
  have hcurry := ae_ae_swap_of_ae_prod hprod_ae
  filter_upwards [qSlice_coeFn_ae (Ψ + Φ), qSlice_coeFn_ae Ψ, qSlice_coeFn_ae Φ, hcurry]
    with q₂ h1 h2 h3 h4
  apply Lp.ext
  filter_upwards [h1, h2, h3, h4, Lp.coeFn_add (qSlice Ψ q₂) (qSlice Φ q₂)] with q₁ ha hb hc hd he
  rw [ha, hd, he, Pi.add_apply, hb, hc]

lemma qSlice_sub_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ Φ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∀ᵐ q₂ ∂qMeasure ι₂, qSlice (Ψ - Φ) q₂ = qSlice Ψ q₂ - qSlice Φ q₂ := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
      ((Ψ - Φ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) =
        (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) - (Φ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) :=
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub Ψ Φ)
  have hcurry := ae_ae_swap_of_ae_prod hprod_ae
  filter_upwards [qSlice_coeFn_ae (Ψ - Φ), qSlice_coeFn_ae Ψ, qSlice_coeFn_ae Φ, hcurry]
    with q₂ h1 h2 h3 h4
  apply Lp.ext
  filter_upwards [h1, h2, h3, h4, Lp.coeFn_sub (qSlice Ψ q₂) (qSlice Φ q₂)] with q₁ ha hb hc hd he
  rw [ha, hd, he, Pi.sub_apply, hb, hc]

lemma qSlice_smul_ae {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (c : ℂ) (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∀ᵐ q₂ ∂qMeasure ι₂, qSlice (c • Ψ) q₂ = c • qSlice Ψ q₂ := by
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod_ae : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
      ((c • Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) =
        c • (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2) :=
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c Ψ)
  have hcurry := ae_ae_swap_of_ae_prod hprod_ae
  filter_upwards [qSlice_coeFn_ae (c • Ψ), qSlice_coeFn_ae Ψ, hcurry] with q₂ h1 h2 h3
  apply Lp.ext
  filter_upwards [h1, h2, h3, Lp.coeFn_smul c (qSlice Ψ q₂)] with q₁ ha hb hc hd
  rw [ha, hc, hd, Pi.smul_apply, hb]

private lemma measurePreserving_qInl (ι₁ ι₂ : Type*) :
    MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
      (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
  (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
    (measurePreserving_qSpaceSumEquiv ι₁ ι₂)

/-- Vacuum pullback `qPullback Ψ₁` representing `q ↦ Ψ₁ (q ∘ Sum.inl)` in `Lp K 2 (qMeasure (ι₁ ⊕ ι₂))`. -/
def qPullback {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ₁ : Lp K 2 (qMeasure ι₁)) : Lp K 2 (qMeasure (ι₁ ⊕ ι₂)) :=
  ((Lp.memLp Ψ₁).comp_measurePreserving (measurePreserving_qInl ι₁ ι₂)).toLp
    (fun q => (Ψ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i)))

lemma qPullback_coeFn {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ₁ : Lp K 2 (qMeasure ι₁)) :
    (qPullback (ι₂ := ι₂) Ψ₁ : QSpace (ι₁ ⊕ ι₂) → K) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => (Ψ₁ : QSpace ι₁ → K) (fun i => q (Sum.inl i)) :=
  ((Lp.memLp Ψ₁).comp_measurePreserving (measurePreserving_qInl ι₁ ι₂)).coeFn_toLp

lemma norm_qPullback {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Ψ₁ : Lp K 2 (qMeasure ι₁)) :
    ‖qPullback (ι₂ := ι₂) Ψ₁‖ = ‖Ψ₁‖ := by
  have hmp := measurePreserving_qInl ι₁ ι₂
  have hsq : ENNReal.ofReal (‖qPullback (ι₂ := ι₂) Ψ₁‖ ^ 2) = ENNReal.ofReal (‖Ψ₁‖ ^ 2) := by
    rw [lp_ofReal_norm_sq_eq_lintegral, lp_ofReal_norm_sq_eq_lintegral,
      lintegral_congr_ae (by filter_upwards [qPullback_coeFn (ι₂ := ι₂) Ψ₁] with q hq; rw [hq])]
    have hmeas : AEMeasurable (fun q₁ : QSpace ι₁ => ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) q₁‖ ^ 2)) (qMeasure ι₁) := by
      simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable Ψ₁).norm.pow 2).aemeasurable.ennreal_ofReal
    have hmeas' : AEMeasurable (fun q₁ : QSpace ι₁ => ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) q₁‖ ^ 2))
        ((qMeasure (ι₁ ⊕ ι₂)).map (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))) :=
      hmp.map_eq.symm ▸ hmeas
    have h1 := lintegral_map' hmeas' hmp.measurable.aemeasurable
    rw [hmp.map_eq] at h1
    exact h1.symm
  have hsq' := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 hsq
  nlinarith [norm_nonneg (qPullback (ι₂ := ι₂) Ψ₁), norm_nonneg Ψ₁]

lemma compLp_qPullback {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (L : K₁ →L[ℂ] K₂) (Ψ₁ : Lp K₁ 2 (qMeasure ι₁)) :
    L.compLp (qPullback (ι₂ := ι₂) Ψ₁) = qPullback (ι₂ := ι₂) (L.compLp Ψ₁) := by
  have hmp : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
      (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
    (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
      (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (qPullback (ι₂ := ι₂) Ψ₁), qPullback_coeFn (ι₂ := ι₂) Ψ₁,
    qPullback_coeFn (ι₂ := ι₂) (L.compLp Ψ₁), hmp.quasiMeasurePreserving.ae (L.coeFn_compLp Ψ₁)]
    with q h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- `qPullback` packaged as a linear isometry `Lp K 2 (qMeasure ι₁) →ₗᵢ[ℂ] Lp K 2 (qMeasure (ι₁ ⊕ ι₂))`. -/
def qPullbackIsometry (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Lp K 2 (qMeasure ι₁) →ₗᵢ[ℂ] Lp K 2 (qMeasure (ι₁ ⊕ ι₂)) where
  toFun := qPullback (ι₂ := ι₂)
  map_add' Ψ₁ Φ₁ := by
    have hmp : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    apply Lp.ext
    filter_upwards [qPullback_coeFn (ι₂ := ι₂) (Ψ₁ + Φ₁),
      Lp.coeFn_add (qPullback (ι₂ := ι₂) Ψ₁) (qPullback (ι₂ := ι₂) Φ₁),
      qPullback_coeFn (ι₂ := ι₂) Ψ₁, qPullback_coeFn (ι₂ := ι₂) Φ₁,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_add Ψ₁ Φ₁)] with q h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c Ψ₁ := by
    have hmp : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [qPullback_coeFn (ι₂ := ι₂) (c • Ψ₁),
      Lp.coeFn_smul c (qPullback (ι₂ := ι₂) Ψ₁),
      qPullback_coeFn (ι₂ := ι₂) Ψ₁,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c Ψ₁)] with q h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  norm_map' := norm_qPullback (ι₂ := ι₂)

/-- Product factorization of an `inr`-dependent measurable function against `‖qPullback Ψ₁‖²`. -/
lemma lintegral_prod_qPullback {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {g : QSpace ι₂ → ℝ≥0∞} (hg : AEMeasurable g (qMeasure ι₂))
    (Ψ₁ : Lp K 2 (qMeasure ι₁)) :
    ∫⁻ q, g (fun j => q (Sum.inr j)) * ENNReal.ofReal (‖(qPullback (ι₂ := ι₂) Ψ₁ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2)
        ∂qMeasure (ι₁ ⊕ ι₂) =
      (∫⁻ q₂, g q₂ ∂qMeasure ι₂) * ENNReal.ofReal (‖Ψ₁‖ ^ 2) := by
  have hmp := measurePreserving_qSpaceSumEquiv ι₁ ι₂
  have hae : (fun q => g (fun j => q (Sum.inr j)) *
        ENNReal.ofReal (‖(qPullback (ι₂ := ι₂) Ψ₁ : QSpace (ι₁ ⊕ ι₂) → K) q‖ ^ 2)) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => g ((qSpaceSumEquiv ι₁ ι₂ q).2) *
        ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) ((qSpaceSumEquiv ι₁ ι₂ q).1)‖ ^ 2) := by
    filter_upwards [qPullback_coeFn (ι₂ := ι₂) Ψ₁] with q hq
    rw [hq]; rfl
  have hmeas₁ : AEMeasurable (fun q₁ : QSpace ι₁ => ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) q₁‖ ^ 2)) (qMeasure ι₁) := by
    simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable Ψ₁).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_congr_ae hae,
    hmp.lintegral_comp_emb (qSpaceSumEquiv ι₁ ι₂).measurableEmbedding
      (fun p : QSpace ι₁ × QSpace ι₂ => g p.2 * ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) p.1‖ ^ 2)),
    show (fun p : QSpace ι₁ × QSpace ι₂ => g p.2 * ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) p.1‖ ^ 2)) =
      fun p => ENNReal.ofReal (‖(Ψ₁ : QSpace ι₁ → K) p.1‖ ^ 2) * g p.2 from funext fun p => mul_comm _ _,
    lintegral_prod_mul hmeas₁ hg, ← lp_ofReal_norm_sq_eq_lintegral, mul_comm]

/-- Combine `z₁ ∈ ℓ²(ι₁)` and `z₂ ∈ ℓ²(ι₂)` into `lpSum z₁ z₂ ∈ ℓ²(ι₁ ⊕ ι₂)`. -/
def lpSum (z₁ : lp (fun _ : ι₁ => ℂ) 2) (z₂ : lp (fun _ : ι₂ => ℂ) 2) :
    lp (fun _ : ι₁ ⊕ ι₂ => ℂ) 2 :=
  ⟨Sum.elim (fun i => z₁ i) (fun j => z₂ j), by
    classical
    change Memℓp (Sum.elim (fun i => z₁ i) (fun j => z₂ j)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z₁
    have h2 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z₂
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    refine summable_of_sum_le (fun _ => sq_nonneg _) (fun s => ?_) (c := ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2)
    let s₁ : Finset ι₁ := s.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)
    let s₂ : Finset ι₂ := s.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
    have hsub : s ⊆ s₁.disjSum s₂ := fun x hx => by
      cases x with
      | inl i => exact Finset.inl_mem_disjSum.2 (Finset.mem_preimage.2 hx)
      | inr j => exact Finset.inr_mem_disjSum.2 (Finset.mem_preimage.2 hx)
    calc ∑ x ∈ s, ‖Sum.elim (fun i => z₁ i) (fun j => z₂ j) x‖ ^ 2
        ≤ ∑ x ∈ s₁.disjSum s₂, ‖Sum.elim (fun i => z₁ i) (fun j => z₂ j) x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = (∑ i ∈ s₁, ‖z₁ i‖ ^ 2) + ∑ j ∈ s₂, ‖z₂ j‖ ^ 2 := Finset.sum_disjSum _ _ _
      _ ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 :=
          add_le_add (sum_le_hasSum s₁ (fun _ _ => sq_nonneg _) h1)
            (sum_le_hasSum s₂ (fun _ _ => sq_nonneg _) h2)⟩

@[simp]
lemma lpSum_inl (z₁ : lp (fun _ : ι₁ => ℂ) 2) (z₂ : lp (fun _ : ι₂ => ℂ) 2) (i : ι₁) :
    lpSum z₁ z₂ (Sum.inl i) = z₁ i := rfl

@[simp]
lemma lpSum_inr (z₁ : lp (fun _ : ι₁ => ℂ) 2) (z₂ : lp (fun _ : ι₂ => ℂ) 2) (j : ι₂) :
    lpSum z₁ z₂ (Sum.inr j) = z₂ j := rfl

lemma norm_lpSum_sq (z₁ : lp (fun _ : ι₁ => ℂ) 2) (z₂ : lp (fun _ : ι₂ => ℂ) 2) :
    ‖lpSum z₁ z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (lpSum z₁ z₂)
  have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z₁
  have h2 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z₂
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h h1 h2
  rw [← h.tsum_eq, ← h1.tsum_eq, ← h2.tsum_eq]
  exact h1.summable.tsum_sum h2.summable

/-- Exact product factorization of Wick exponentials on `QSpace (ι₁ ⊕ ι₂)`:
`(wickExp (lpSum z₁ z₂))(q) = (wickExp z₁)(q ∘ inl) * (wickExp z₂)(q ∘ inr)` a.e. -/
theorem wickExp_lpSum_coeFn (z₁ : lp (fun _ : ι₁ => ℂ) 2) (z₂ : lp (fun _ : ι₂ => ℂ) 2) :
    (wickExp (lpSum z₁ z₂) : QSpace (ι₁ ⊕ ι₂) → ℂ) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => (wickExp z₁ : QSpace ι₁ → ℂ) (fun i => q (Sum.inl i)) *
        (wickExp z₂ : QSpace ι₂ → ℂ) (fun j => q (Sum.inr j)) := by
  classical
  -- Step 1: exact for finitely supported `c₁ : ι₁ →₀ ℂ` and `c₂ : ι₂ →₀ ℂ`.
  have hfin : ∀ (c₁ : ι₁ →₀ ℂ) (c₂ : ι₂ →₀ ℂ),
      (wickExp (lpSum (ofFinsuppLp c₁) (ofFinsuppLp c₂)) : QSpace (ι₁ ⊕ ι₂) → ℂ) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
        fun q => (wickExp (ofFinsuppLp c₁) : QSpace ι₁ → ℂ) (fun i => q (Sum.inl i)) *
          (wickExp (ofFinsuppLp c₂) : QSpace ι₂ → ℂ) (fun j => q (Sum.inr j)) := fun c₁ c₂ => by
    let c : (ι₁ ⊕ ι₂) →₀ ℂ := Finsupp.sumFinsuppEquivProdFinsupp.symm (c₁, c₂)
    have hlp : lpSum (ofFinsuppLp c₁) (ofFinsuppLp c₂) = ofFinsuppLp c := by
      ext x; cases x <;> simp [c, ofFinsuppLp_apply]
    have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    have hmp2 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun j : ι₂ => q (Sum.inr j))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₂) :=
      (MeasureTheory.measurePreserving_snd (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    rw [hlp, wickExp_ofFinsuppLp, wickExp_ofFinsuppLp, wickExp_ofFinsuppLp]
    filter_upwards [wickExpFin_coeFn c, hmp1.quasiMeasurePreserving.ae (wickExpFin_coeFn c₁),
      hmp2.quasiMeasurePreserving.ae (wickExpFin_coeFn c₂)] with q hq hq1 hq2
    rw [hq, hq1, hq2]
    dsimp only [wickExpFinFun]
    have hsupp : c.support = c₁.support.disjSum c₂.support := by
      ext x; cases x <;> simp [c]
    rw [hsupp, Finset.prod_disjSum]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun _ _ => by simp [c])
      (Finset.prod_congr rfl fun _ _ => by simp [c])
  -- Step 2: approximate `z₁, z₂` by finitely supported sequences and pass to the `L²` limit!
  have hd₁ : ∀ n : ℕ, ∃ c : ι₁ →₀ ℂ, dist (ofFinsuppLp c) z₁ < (n + 1 : ℝ)⁻¹ := fun n => by
    have hmem := dense_range_ofFinsuppLp ι₁ z₁
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hmem ((n + 1 : ℝ)⁻¹) (by positivity)
    exact ⟨c, by rwa [dist_comm]⟩
  have hd₂ : ∀ n : ℕ, ∃ c : ι₂ →₀ ℂ, dist (ofFinsuppLp c) z₂ < (n + 1 : ℝ)⁻¹ := fun n => by
    have hmem := dense_range_ofFinsuppLp ι₂ z₂
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hmem ((n + 1 : ℝ)⁻¹) (by positivity)
    exact ⟨c, by rwa [dist_comm]⟩
  let c₁ : ℕ → (ι₁ →₀ ℂ) := fun n => (hd₁ n).choose
  let c₂ : ℕ → (ι₂ →₀ ℂ) := fun n => (hd₂ n).choose
  have hc₁ : Tendsto (fun n => ofFinsuppLp (c₁ n)) atTop (𝓝 z₁) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hd₁ n).choose_spec.trans ?_⟩
    calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
      _ < ε := hN
  have hc₂ : Tendsto (fun n => ofFinsuppLp (c₂ n)) atTop (𝓝 z₂) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hd₂ n).choose_spec.trans ?_⟩
    calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
      _ < ε := hN
  have hsum_tend : Tendsto (fun n => lpSum (ofFinsuppLp (c₁ n)) (ofFinsuppLp (c₂ n)))
      atTop (𝓝 (lpSum z₁ z₂)) := by
    rw [Metric.tendsto_atTop] at hc₁ hc₂ ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hc₁ (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hc₂ (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have d1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have d2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [dist_eq_norm] at d1 d2 ⊢
    have hsub : lpSum (ofFinsuppLp (c₁ n)) (ofFinsuppLp (c₂ n)) - lpSum z₁ z₂ =
        lpSum (ofFinsuppLp (c₁ n) - z₁) (ofFinsuppLp (c₂ n) - z₂) := by
      ext x; cases x <;> rfl
    rw [hsub]
    have hsq : ‖lpSum (ofFinsuppLp (c₁ n) - z₁) (ofFinsuppLp (c₂ n) - z₂)‖ ^ 2 < ε ^ 2 := by
      rw [norm_lpSum_sq]
      nlinarith [norm_nonneg (ofFinsuppLp (c₁ n) - z₁), norm_nonneg (ofFinsuppLp (c₂ n) - z₂)]
    nlinarith [norm_nonneg (lpSum (ofFinsuppLp (c₁ n) - z₁) (ofFinsuppLp (c₂ n) - z₂))]
  -- Define product `Lp` element `prodWick`.
  let prodWick : Lp ℂ 2 (qMeasure ι₁) → Lp ℂ 2 (qMeasure ι₂) → Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)) := fun f₁ f₂ =>
    have hmp := measurePreserving_qSpaceSumEquiv ι₁ ι₂
    have hprod_lp : MemLp (fun p : QSpace ι₁ × QSpace ι₂ => (f₁ : QSpace ι₁ → ℂ) p.1 * (f₂ : QSpace ι₂ → ℂ) p.2)
        2 ((qMeasure ι₁).prod (qMeasure ι₂)) := by
      have haesm : AEStronglyMeasurable
          (fun p : QSpace ι₁ × QSpace ι₂ => (f₁ : QSpace ι₁ → ℂ) p.1 * (f₂ : QSpace ι₂ → ℂ) p.2)
          ((qMeasure ι₁).prod (qMeasure ι₂)) :=
        ((Lp.aestronglyMeasurable f₁).comp_measurePreserving MeasureTheory.measurePreserving_fst).mul
          ((Lp.aestronglyMeasurable f₂).comp_measurePreserving MeasureTheory.measurePreserving_snd)
      refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
      have hi1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f₁)).1 (Lp.memLp f₁)
      have hi2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f₂)).1 (Lp.memLp f₂)
      exact (hi1.mul_prod hi2).congr (Eventually.of_forall fun p => by dsimp only; rw [norm_mul, mul_pow])
    (hprod_lp.comp_measurePreserving hmp).toLp
      (fun q => (f₁ : QSpace ι₁ → ℂ) (fun i => q (Sum.inl i)) * (f₂ : QSpace ι₂ → ℂ) (fun j => q (Sum.inr j)))
  have hprodWick_coe : ∀ f₁ f₂, (prodWick f₁ f₂ : QSpace (ι₁ ⊕ ι₂) → ℂ) =ᵐ[qMeasure (ι₁ ⊕ ι₂)]
      fun q => (f₁ : QSpace ι₁ → ℂ) (fun i => q (Sum.inl i)) *
        (f₂ : QSpace ι₂ → ℂ) (fun j => q (Sum.inr j)) := fun f₁ f₂ => MemLp.coeFn_toLp _
  have hprodWick_norm : ∀ f₁ f₂, ‖prodWick f₁ f₂‖ = ‖f₁‖ * ‖f₂‖ := fun f₁ f₂ => by
    have hmp := measurePreserving_qSpaceSumEquiv ι₁ ι₂
    have hsq : ENNReal.ofReal (‖prodWick f₁ f₂‖ ^ 2) = ENNReal.ofReal ((‖f₁‖ * ‖f₂‖) ^ 2) := by
      rw [lp_ofReal_norm_sq_eq_lintegral, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        lp_ofReal_norm_sq_eq_lintegral, lp_ofReal_norm_sq_eq_lintegral,
        lintegral_congr_ae (by filter_upwards [hprodWick_coe f₁ f₂] with q hq; rw [hq, norm_mul, mul_pow])]
      have h1 := hmp.lintegral_comp_emb (qSpaceSumEquiv ι₁ ι₂).measurableEmbedding
        (fun p : QSpace ι₁ × QSpace ι₂ =>
          ENNReal.ofReal (‖(f₁ : QSpace ι₁ → ℂ) p.1‖ ^ 2 * ‖(f₂ : QSpace ι₂ → ℂ) p.2‖ ^ 2))
      change ∫⁻ q, ENNReal.ofReal
          (‖(f₁ : QSpace ι₁ → ℂ) (fun i => q (Sum.inl i))‖ ^ 2 *
            ‖(f₂ : QSpace ι₂ → ℂ) (fun j => q (Sum.inr j))‖ ^ 2) ∂qMeasure (ι₁ ⊕ ι₂) =
        ∫⁻ p, ENNReal.ofReal
          (‖(f₁ : QSpace ι₁ → ℂ) p.1‖ ^ 2 * ‖(f₂ : QSpace ι₂ → ℂ) p.2‖ ^ 2) ∂((qMeasure ι₁).prod (qMeasure ι₂)) at h1
      rw [h1]
      have hmul : (fun p : QSpace ι₁ × QSpace ι₂ =>
          ENNReal.ofReal (‖(f₁ : QSpace ι₁ → ℂ) p.1‖ ^ 2 * ‖(f₂ : QSpace ι₂ → ℂ) p.2‖ ^ 2)) =
          fun p => ENNReal.ofReal (‖(f₁ : QSpace ι₁ → ℂ) p.1‖ ^ 2) * ENNReal.ofReal (‖(f₂ : QSpace ι₂ → ℂ) p.2‖ ^ 2) :=
        funext fun p => ENNReal.ofReal_mul (sq_nonneg _)
      have hm1 : AEMeasurable (fun x => ENNReal.ofReal (‖(f₁ : QSpace ι₁ → ℂ) x‖ ^ 2)) (qMeasure ι₁) := by
        simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable f₁).norm.pow 2).aemeasurable.ennreal_ofReal
      have hm2 : AEMeasurable (fun x => ENNReal.ofReal (‖(f₂ : QSpace ι₂ → ℂ) x‖ ^ 2)) (qMeasure ι₂) := by
        simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable f₂).norm.pow 2).aemeasurable.ennreal_ofReal
      rw [hmul, lintegral_prod_mul hm1 hm2]
    have hsq' := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 hsq
    nlinarith [norm_nonneg (prodWick f₁ f₂), mul_nonneg (norm_nonneg f₁) (norm_nonneg f₂)]
  have hprodWick_sub : ∀ f₁ g₁ f₂ g₂,
      ‖prodWick f₁ f₂ - prodWick g₁ g₂‖ ≤ ‖f₁ - g₁‖ * ‖f₂‖ + ‖g₁‖ * ‖f₂ - g₂‖ := fun f₁ g₁ f₂ g₂ => by
    have hmp1 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun i : ι₁ => q (Sum.inl i))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₁) :=
      (MeasureTheory.measurePreserving_fst (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    have hmp2 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun j : ι₂ => q (Sum.inr j))
        (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₂) :=
      (MeasureTheory.measurePreserving_snd (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
        (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
    have heq : prodWick f₁ f₂ - prodWick g₁ g₂ = prodWick (f₁ - g₁) f₂ + prodWick g₁ (f₂ - g₂) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (prodWick f₁ f₂) (prodWick g₁ g₂),
        Lp.coeFn_add (prodWick (f₁ - g₁) f₂) (prodWick g₁ (f₂ - g₂)),
        hprodWick_coe f₁ f₂, hprodWick_coe g₁ g₂, hprodWick_coe (f₁ - g₁) f₂, hprodWick_coe g₁ (f₂ - g₂),
        hmp1.quasiMeasurePreserving.ae (Lp.coeFn_sub f₁ g₁),
        hmp2.quasiMeasurePreserving.ae (Lp.coeFn_sub f₂ g₂)] with q h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, h2, Pi.sub_apply, Pi.add_apply, h3, h4, h5, h6, h7, h8, Pi.sub_apply, Pi.sub_apply]
      ring
    rw [heq]
    calc ‖prodWick (f₁ - g₁) f₂ + prodWick g₁ (f₂ - g₂)‖
        ≤ ‖prodWick (f₁ - g₁) f₂‖ + ‖prodWick g₁ (f₂ - g₂)‖ := norm_add_le _ _
      _ = ‖f₁ - g₁‖ * ‖f₂‖ + ‖g₁‖ * ‖f₂ - g₂‖ := by rw [hprodWick_norm, hprodWick_norm]
  have ht1 : Tendsto (fun n => wickExp (lpSum (ofFinsuppLp (c₁ n)) (ofFinsuppLp (c₂ n))))
      atTop (𝓝 (wickExp (lpSum z₁ z₂))) :=
    ((continuous_wickExp _).tendsto _).comp hsum_tend
  have ht2 : Tendsto (fun n => prodWick (wickExp (ofFinsuppLp (c₁ n))) (wickExp (ofFinsuppLp (c₂ n))))
      atTop (𝓝 (prodWick (wickExp z₁) (wickExp z₂))) := by
    have hw1 : Tendsto (fun n => wickExp (ofFinsuppLp (c₁ n))) atTop (𝓝 (wickExp z₁)) :=
      ((continuous_wickExp ι₁).tendsto _).comp hc₁
    have hw2 : Tendsto (fun n => wickExp (ofFinsuppLp (c₂ n))) atTop (𝓝 (wickExp z₂)) :=
      ((continuous_wickExp ι₂).tendsto _).comp hc₂
    have hbd : Tendsto (fun n => ‖wickExp (ofFinsuppLp (c₁ n)) - wickExp z₁‖ * ‖wickExp (ofFinsuppLp (c₂ n))‖ +
        ‖wickExp z₁‖ * ‖wickExp (ofFinsuppLp (c₂ n)) - wickExp z₂‖) atTop (𝓝 0) := by
      have h0a := (tendsto_iff_norm_sub_tendsto_zero.1 hw1).mul hw2.norm
      have h0b := (tendsto_const_nhds (x := ‖wickExp z₁‖)).mul (tendsto_iff_norm_sub_tendsto_zero.1 hw2)
      simpa using h0a.add h0b
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hprodWick_sub _ _ _ _) hbd
  have heq_n : (fun n => wickExp (lpSum (ofFinsuppLp (c₁ n)) (ofFinsuppLp (c₂ n)))) =
      fun n => prodWick (wickExp (ofFinsuppLp (c₁ n))) (wickExp (ofFinsuppLp (c₂ n))) := funext fun n => by
    apply Lp.ext
    exact (hfin (c₁ n) (c₂ n)).trans (hprodWick_coe _ _).symm
  rw [heq_n] at ht1
  have hEq : wickExp (lpSum z₁ z₂) = prodWick (wickExp z₁) (wickExp z₂) := tendsto_nhds_unique ht1 ht2
  rw [hEq]
  exact hprodWick_coe _ _

private lemma mem_ofCLM_domain {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T) (g : ℌ) :
    g ∈ (SelfAdjointOperator.ofCLM T hT_sa).toPMap.domain :=
  Submodule.mem_top

/-- Helper: inner product of exponential vectors under `dGamma (ofCLM T)`:
`⟪expVec f, dΓ(T) (expVec g)⟫ = ⟪f, T g⟫ * exp ⟪f, g⟫`. -/
lemma inner_expVec_dGamma_ofCLM {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T) (f g : ℌ) :
    ⟪expVec f, (dGamma (SelfAdjointOperator.ofCLM T hT_sa)).toPMap
        ⟨expVec g, expVec_mem_dGamma (SelfAdjointOperator.ofCLM T hT_sa) ⟨g, mem_ofCLM_domain T hT_sa g⟩⟩⟫_ℂ =
      ⟪f, T g⟫_ℂ * Complex.exp ⟪f, g⟫_ℂ := by
  rw [dGamma_expVec (SelfAdjointOperator.ofCLM T hT_sa) ⟨g, mem_ofCLM_domain T hT_sa g⟩]
  have hcreate : ⟪create (T g) ⟨expVec g, expVec_mem_createDomain (T g) g⟩, expVec f⟫_ℂ =
      ⟪expVec g, annihilate (T g) ⟨expVec f, expVec_mem_createDomain (T g) f⟩⟫_ℂ :=
    inner_create_eq_inner_annihilate (T g)
      ⟨expVec g, expVec_mem_createDomain (T g) g⟩
      ⟨expVec f, expVec_mem_createDomain (T g) f⟩
  rw [annihilate_expVec, inner_smul_right, inner_expVec] at hcreate
  have h1 : ⟪expVec f, create (T g) ⟨expVec g, expVec_mem_createDomain (T g) g⟩⟫_ℂ =
      starRingEnd ℂ ⟪create (T g) ⟨expVec g, expVec_mem_createDomain (T g) g⟩, expVec f⟫_ℂ :=
    (inner_conj_symm _ _).symm
  change ⟪expVec f, create (T g) ⟨expVec g, expVec_mem_createDomain (T g) g⟩⟫_ℂ = _
  rw [h1, hcreate, map_mul, inner_conj_symm, ← Complex.exp_conj, inner_conj_symm]

/-- Helper: if `D ≤ A.domain` is an operator core of a semibounded self-adjoint operator `A`,
then `D` is a form core of `A.form`. -/
lemma hasFormCore_of_hasCore {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SelfAdjointOperator H) (hB : A.toPMap.BddBelow) {D : Submodule ℂ H}
    (hD : A.toPMap.HasCore D) :
    (A.form hB).HasFormCore D := by
  set q := A.form hB
  have hcoreA := A.form_hasFormCore_domain hB
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  rw [SemiboundedForm.hasFormCore_iff_of_shift hγ]
  have hD_le_q : D ≤ q.domain := hD.1.trans hcoreA.le_domain
  refine ⟨hD_le_q, ?_⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨y, hy_ball, hy_A⟩ := Metric.dense_iff.1
    ((SemiboundedForm.hasFormCore_iff_of_shift hγ).1 hcoreA).2 x (ε / 2) (by positivity)
  -- Approximate `y ∈ D(A)` in graph norm by `u ∈ D`.
  have hy_cl : ((y.val.1, A.toPMap ⟨y.val.1, hy_A⟩) : H × H) ∈ (A.toPMap.domRestrict D).graph.topologicalClosure := by
    have hmem : (y.val.1, A.toPMap ⟨y.val.1, hy_A⟩) ∈ A.toPMap.graph := LinearPMap.mem_graph _ ⟨y.val.1, hy_A⟩
    have hcl_eq : (A.toPMap.domRestrict D).closure.graph = A.toPMap.graph := congrArg LinearPMap.graph hD.2
    rw [← hcl_eq] at hmem
    have hcl : (A.toPMap.domRestrict D).IsClosable := A.isClosed.isClosable.leIsClosable LinearPMap.domRestrict_le
    rwa [← hcl.graph_closure_eq_closure_graph] at hmem
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy_cl
  set δ : ℝ := min (ε / (4 * Real.sqrt (|γ| + 1))) (min 1 (ε ^ 2 / 16))
  have hδ : 0 < δ := by positivity
  obtain ⟨p, hp_g, hp_d⟩ := hy_cl δ hδ
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp_g
  rcases hp_g with ⟨z, hz1, hz2⟩
  have hzD : z.1 ∈ D := z.2.1
  have hp1 : p.1 = z.1 := hz1.symm
  have hp2 : p.2 = A.toPMap ⟨z.1, hD.1 hzD⟩ := by
    rw [← hz2]; exact congrArg A.toPMap (Subtype.ext rfl)
  have hd_x : ‖y.val.1 - z.1‖ < δ := by
    rw [Prod.dist_eq, sup_lt_iff, dist_eq_norm, dist_eq_norm, hp1] at hp_d
    exact hp_d.1
  have hd_Ax : ‖A.toPMap ⟨y.val.1, hy_A⟩ - A.toPMap ⟨z.1, hD.1 hzD⟩‖ < δ := by
    rw [Prod.dist_eq, sup_lt_iff, dist_eq_norm, dist_eq_norm, hp2] at hp_d
    exact hp_d.2
  refine ⟨⟨⟨z.1, hD_le_q hzD⟩⟩, ?_, hzD⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  calc dist (⟨⟨z.1, hD_le_q hzD⟩⟩ : SemiboundedForm.FormSpace q γ hγ) x
      ≤ dist (⟨⟨z.1, hD_le_q hzD⟩⟩ : SemiboundedForm.FormSpace q γ hγ) y + dist y x := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ?_ hy_ball
    _ = ε := add_halves ε
  rw [dist_comm, dist_eq_norm]
  have hsq : ‖y - ⟨⟨z.1, hD_le_q hzD⟩⟩‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [SemiboundedForm.FormSpace.norm_sq_eq]
    have hdiff_A : y.val.1 - z.1 ∈ A.toPMap.domain := A.toPMap.domain.sub_mem hy_A (hD.1 hzD)
    have hev : q.eval (y - ⟨⟨z.1, hD_le_q hzD⟩⟩).val =
        (⟪y.val.1 - z.1, A.toPMap ⟨y.val.1, hy_A⟩ - A.toPMap ⟨z.1, hD.1 hzD⟩⟫_ℂ).re := by
      have h1 := A.form_eval_domain hB ⟨y.val.1 - z.1, hdiff_A⟩
      have hsub : (⟨y.val.1 - z.1, hdiff_A⟩ : A.toPMap.domain) = ⟨y.val.1, hy_A⟩ - ⟨z.1, hD.1 hzD⟩ :=
        Subtype.ext rfl
      rw [hsub, LinearPMap.map_sub] at h1
      exact h1
    rw [hev]
    have hcs : (⟪y.val.1 - z.1, A.toPMap ⟨y.val.1, hy_A⟩ - A.toPMap ⟨z.1, hD.1 hzD⟩⟫_ℂ).re ≤
        ‖y.val.1 - z.1‖ * ‖A.toPMap ⟨y.val.1, hy_A⟩ - A.toPMap ⟨z.1, hD.1 hzD⟩‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h1 : ‖y.val.1 - z.1‖ * ‖A.toPMap ⟨y.val.1, hy_A⟩ - A.toPMap ⟨z.1, hD.1 hzD⟩‖ < ε ^ 2 / 16 := by
      have hd1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hd2 : δ ≤ ε ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
      calc ‖y.val.1 - z.1‖ * ‖A.toPMap ⟨y.val.1, hy_A⟩ - A.toPMap ⟨z.1, hD.1 hzD⟩‖
          ≤ ‖y.val.1 - z.1‖ * δ := mul_le_mul_of_nonneg_left hd_Ax.le (norm_nonneg _)
        _ < δ * δ := mul_lt_mul_of_pos_right hd_x hδ
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd1 hδ.le
        _ = δ := mul_one δ
        _ ≤ ε ^ 2 / 16 := hd2
    have h2 : γ * ‖y.val.1 - z.1‖ ^ 2 ≤ ε ^ 2 / 16 := by
      have hd3 : δ ≤ ε / (4 * Real.sqrt (|γ| + 1)) := min_le_left _ _
      have hsqx : ‖y.val.1 - z.1‖ ^ 2 ≤ (ε / (4 * Real.sqrt (|γ| + 1))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hd_x.le.trans hd3) 2
      have hγ_le : γ ≤ |γ| + 1 := (le_abs_self γ).trans (by linarith)
      have hr : (ε / (4 * Real.sqrt (|γ| + 1))) ^ 2 = ε ^ 2 / (16 * (|γ| + 1)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hr] at hsqx
      calc γ * ‖y.val.1 - z.1‖ ^ 2
          ≤ (|γ| + 1) * ‖y.val.1 - z.1‖ ^ 2 := mul_le_mul_of_nonneg_right hγ_le (sq_nonneg _)
        _ ≤ (|γ| + 1) * (ε ^ 2 / (16 * (|γ| + 1))) := mul_le_mul_of_nonneg_left hsqx (by positivity)
        _ = ε ^ 2 / 16 := by
            have hne : |γ| + 1 ≠ 0 := by positivity
            field_simp [hne]
    change _ + γ * ‖y.val.1 - z.1‖ ^ 2 < (ε / 2) ^ 2
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith
  nlinarith [norm_nonneg (y - ⟨⟨z.1, hD_le_q hzD⟩⟩)]

/-- **Exact scalar block-left Fubini identity (on form domain)** for `dΓ(T₁ ⊕ 0)` on
`QSpace (ι₁ ⊕ ι₂)`: if `(wisEquiv J b hb).symm f` lies in the form domain of `dΓ(T)`, then
`q₂ ↦ dGammaQExt J₁ b₁ hb₁ (ofCLM T₁) _ (qSlice f q₂)` is `AEMeasurable` and its integral equals
`dGammaQExt J b hb (ofCLM T) _ f`. -/
theorem dGammaQExt_blockLeft_of_mem
    {H₁ H₂ ℌ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J₁ : Conjugation H₁) (b₁ : HilbertBasis ι₁ ℂ H₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation H₂) (b₂ : HilbertBasis ι₂ ℂ H₂) (hb₂ : ∀ j, J₂.toEquiv (b₂ j) = b₂ j)
    (J : Conjugation ℌ) (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ) (hb : ∀ x, J.toEquiv (b x) = b x)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j)))
    (T₁ : H₁ →L[ℂ] H₁) (hT₁_sa : IsSelfAdjoint T₁)
    (hT₁0 : (SelfAdjointOperator.ofCLM T₁ hT₁_sa).toPMap.IsSemiboundedBelow 0)
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T)
    (hT0 : (SelfAdjointOperator.ofCLM T hT_sa).toPMap.IsSemiboundedBelow 0)
    (hTE : ∀ (x₁ : H₁) (x₂ : H₂), T (E (WithLp.toLp 2 (x₁, x₂))) = E (WithLp.toLp 2 (T₁ x₁, 0)))
    (f : Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)))
    (hf : (wisEquiv J b hb).symm f ∈
      ((dGamma (SelfAdjointOperator.ofCLM T hT_sa)).form
        (dGamma_bddBelow_of_nonneg (SelfAdjointOperator.ofCLM T hT_sa) hT0)).domain) :
    AEMeasurable (fun q₂ =>
        dGammaQExt J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0 (qSlice f q₂)) (qMeasure ι₂) ∧
      ∫⁻ q₂, dGammaQExt J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0 (qSlice f q₂) ∂qMeasure ι₂ =
        dGammaQExt J b hb (SelfAdjointOperator.ofCLM T hT_sa) hT0 f := by
  classical
  set A₁ := SelfAdjointOperator.ofCLM T₁ hT₁_sa
  set A := SelfAdjointOperator.ofCLM T hT_sa
  set q₁ := (dGamma A₁).form (dGamma_bddBelow_of_nonneg A₁ hT₁0)
  set q := (dGamma A).form (dGamma_bddBelow_of_nonneg A hT0)
  set ψ : FockSpace ℌ := (wisEquiv J b hb).symm f
  have hγ₁ : q₁.IsCoerciveShift 1 := fun x => by
    have hnn := selfAdjoint_form_eval_nonneg (dGamma A₁) (dGamma_isSemiboundedBelow_zero A₁ hT₁0)
      (dGamma_bddBelow_of_nonneg A₁ hT₁0) x
    linarith
  have hγ : q.IsCoerciveShift 1 := fun x => by
    have hnn := selfAdjoint_form_eval_nonneg (dGamma A) (dGamma_isSemiboundedBelow_zero A hT0)
      (dGamma_bddBelow_of_nonneg A hT0) x
    linarith
  have _ : CompleteSpace (SemiboundedForm.FormSpace q₁ 1 hγ₁) :=
    ((dGamma A₁).form_isClosed _).completeSpace hγ₁
  have _ : CompleteSpace (SemiboundedForm.FormSpace q 1 hγ) :=
    ((dGamma A).form_isClosed _).completeSpace hγ
  -- Auxiliary basis representation identity `b.repr (E (x₁, x₂)) = lpSum (b₁.repr x₁) (b₂.repr x₂)`.
  have hrepr_E : ∀ (x₁ : H₁) (x₂ : H₂),
      b.repr (E (WithLp.toLp 2 (x₁, x₂))) = lpSum (b₁.repr x₁) (b₂.repr x₂) := fun x₁ x₂ => by
    ext k
    rw [HilbertBasis.repr_apply_apply]
    cases k with
    | inl i =>
      rw [lpSum_inl, hE_inl i, LinearIsometryEquiv.inner_map_map, HilbertBasis.repr_apply_apply]
      simp [WithLp.prod_inner_apply]
    | inr j =>
      rw [lpSum_inr, hE_inr j, LinearIsometryEquiv.inner_map_map, HilbertBasis.repr_apply_apply]
      simp [WithLp.prod_inner_apply]
  -- Exponential core `D_exp := span { expVec h | h : ℌ }`.
  let D_exp : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {φ : FockSpace ℌ | ∃ h : A.toPMap.domain, φ = expVec (h : ℌ)}
  have hcore_q : q.HasFormCore D_exp :=
    hasFormCore_of_hasCore (dGamma A) (dGamma_bddBelow_of_nonneg A hT0) (dGamma_hasCore_expVec A)
  -- Map `expVec (E (x₁, x₂))` into `Lp (FormSpace q₁ 1 hγ₁) 2 (qMeasure ι₂)` via `prodState (wisEquiv J₂ (expVec x₂)) ⟨expVec x₁⟩`.
  let expToSlice : ℌ → Lp (SemiboundedForm.FormSpace q₁ 1 hγ₁) 2 (qMeasure ι₂) := fun h =>
    let p := (E.symm h).ofLp
    have h1 : expVec p.1 ∈ q₁.domain :=
      ((dGamma A₁).form_hasFormCore_domain _).le_domain (expVec_mem_dGamma A₁ ⟨p.1, mem_ofCLM_domain T₁ hT₁_sa p.1⟩)
    prodState (wisEquiv J₂ b₂ hb₂ (expVec p.2)) ⟨⟨expVec p.1, h1⟩⟩
  have hexpToSlice_inner : ∀ h g : ℌ,
      ⟪expToSlice h, expToSlice g⟫_ℂ =
        ⟪(⟨⟨expVec h, hcore_q.le_domain (Submodule.subset_span ⟨⟨h, mem_ofCLM_domain T hT_sa h⟩, rfl⟩)⟩⟩ : SemiboundedForm.FormSpace q 1 hγ),
          ⟨⟨expVec g, hcore_q.le_domain (Submodule.subset_span ⟨⟨g, mem_ofCLM_domain T hT_sa g⟩, rfl⟩)⟩⟩⟫_ℂ := fun h g => by
    dsimp only [expToSlice]
    rw [inner_prodState, LinearIsometryEquiv.inner_map_map, inner_expVec]
    set p := (E.symm h).ofLp
    set r := (E.symm g).ofLp
    have hpE : E (WithLp.toLp 2 (p.1, p.2)) = h := E.apply_symm_apply h
    have hrE : E (WithLp.toLp 2 (r.1, r.2)) = g := E.apply_symm_apply g
    have hinner_hg : ⟪h, g⟫_ℂ = ⟪p.1, r.1⟫_ℂ + ⟪p.2, r.2⟫_ℂ := by
      rw [← hpE, ← hrE, LinearIsometryEquiv.inner_map_map]
      simp [WithLp.prod_inner_apply]
    have hinner_T : ⟪h, T g⟫_ℂ = ⟪p.1, T₁ r.1⟫_ℂ := by
      rw [← hpE, ← hrE, hTE, LinearIsometryEquiv.inner_map_map]
      simp [WithLp.prod_inner_apply]
    have hsesq1 : q₁.toSesq
        ⟨expVec p.1, ((dGamma A₁).form_hasFormCore_domain _).le_domain (expVec_mem_dGamma A₁ ⟨p.1, mem_ofCLM_domain T₁ hT₁_sa p.1⟩)⟩
        ⟨expVec r.1, ((dGamma A₁).form_hasFormCore_domain _).le_domain (expVec_mem_dGamma A₁ ⟨r.1, mem_ofCLM_domain T₁ hT₁_sa r.1⟩)⟩ =
        ⟪p.1, T₁ r.1⟫_ℂ * Complex.exp ⟪p.1, r.1⟫_ℂ := by
      rw [selfAdjoint_form_sesq_domain (dGamma A₁) _ ⟨expVec p.1, expVec_mem_dGamma A₁ ⟨p.1, mem_ofCLM_domain T₁ hT₁_sa p.1⟩⟩
        ⟨expVec r.1, expVec_mem_dGamma A₁ ⟨r.1, mem_ofCLM_domain T₁ hT₁_sa r.1⟩⟩]
      exact inner_expVec_dGamma_ofCLM T₁ hT₁_sa p.1 r.1
    have hsesq : q.toSesq
        ⟨expVec h, hcore_q.le_domain (Submodule.subset_span ⟨⟨h, mem_ofCLM_domain T hT_sa h⟩, rfl⟩)⟩
        ⟨expVec g, hcore_q.le_domain (Submodule.subset_span ⟨⟨g, mem_ofCLM_domain T hT_sa g⟩, rfl⟩)⟩ =
        ⟪h, T g⟫_ℂ * Complex.exp ⟪h, g⟫_ℂ := by
      rw [selfAdjoint_form_sesq_domain (dGamma A) _ ⟨expVec h, expVec_mem_dGamma A ⟨h, mem_ofCLM_domain T hT_sa h⟩⟩
        ⟨expVec g, expVec_mem_dGamma A ⟨g, mem_ofCLM_domain T hT_sa g⟩⟩]
      exact inner_expVec_dGamma_ofCLM T hT_sa h g
    change Complex.exp ⟪p.2, r.2⟫_ℂ *
        (q₁.toSesq _ _ + (1 : ℂ) * ⟪expVec p.1, expVec r.1⟫_ℂ) =
      q.toSesq _ _ + (1 : ℂ) * ⟪expVec h, expVec g⟫_ℂ
    rw [hsesq1, hsesq, inner_expVec, inner_expVec, hinner_hg, hinner_T, Complex.exp_add]
    ring
  let D_span : Submodule ℂ (SemiboundedForm.FormSpace q 1 hγ) :=
    Submodule.span ℂ (Set.range fun h : ℌ =>
      (⟨⟨expVec h, hcore_q.le_domain (Submodule.subset_span ⟨⟨h, mem_ofCLM_domain T hT_sa h⟩, rfl⟩)⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ))
  have hdense_exp : D_span.topologicalClosure = ⊤ := by
    have h1 := ((SemiboundedForm.hasFormCore_iff_of_shift hγ).1 hcore_q).2
    rw [Submodule.eq_top_iff']
    intro x
    change x ∈ closure _
    have hsub : {z : SemiboundedForm.FormSpace q 1 hγ | z.val.1 ∈ D_exp} ⊆ (D_span : Set _) := by
      intro z hz
      change z ∈ D_span
      have hrec : ∀ w ∈ D_exp, ∀ (hw : w ∈ q.domain),
          (⟨⟨w, hw⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) ∈ D_span := by
        intro w hwD
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hwD
        · rintro _ ⟨h, rfl⟩ hw
          exact Submodule.subset_span ⟨h.1, rfl⟩
        · intro hw; exact Submodule.zero_mem _
        · intro a c haD hcD ha hc hac
          have haq := hcore_q.le_domain haD
          have hcq := hcore_q.le_domain hcD
          have heq : (⟨⟨a + c, hac⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) = ⟨⟨a, haq⟩⟩ + ⟨⟨c, hcq⟩⟩ := rfl
          rw [heq]; exact Submodule.add_mem _ (ha haq) (hc hcq)
        · intro r a haD ha hra
          have haq := hcore_q.le_domain haD
          have heq : (⟨⟨r • a, hra⟩⟩ : SemiboundedForm.FormSpace q 1 hγ) = r • ⟨⟨a, haq⟩⟩ := rfl
          rw [heq]; exact Submodule.smul_mem _ r (ha haq)
      exact hrec z.val.1 hz z.val.2
    exact closure_mono hsub (h1 x)
  let S : SemiboundedForm.FormSpace q 1 hγ →ₗᵢ[ℂ] Lp (SemiboundedForm.FormSpace q₁ 1 hγ₁) 2 (qMeasure ι₂) :=
    linearIsometryOfInner
      (fun h : ℌ => (⟨⟨expVec h, hcore_q.le_domain (Submodule.subset_span ⟨⟨h, mem_ofCLM_domain T hT_sa h⟩, rfl⟩)⟩⟩ :
        SemiboundedForm.FormSpace q 1 hγ))
      expToSlice hdense_exp hexpToSlice_inner
  let ιH₁ : SemiboundedForm.FormSpace q₁ 1 hγ₁ →L[ℂ] Lp ℂ 2 (qMeasure ι₁) :=
    (wisEquiv J₁ b₁ hb₁).toLinearIsometry.toContinuousLinearMap.comp (SemiboundedForm.FormSpace.toHilbert q₁ 1 hγ₁)
  -- Helper: `q₂ ↦ ENNReal.ofReal (‖qSlice g q₂‖²)` is `AEMeasurable` for any `g`.
  have hae_qSlice_norm_sq : ∀ g : Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)),
      AEMeasurable (fun q₂ => ENNReal.ofReal (‖qSlice g q₂‖ ^ 2)) (qMeasure ι₂) := fun g => by
    have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
    have hprod : AEStronglyMeasurable
        (fun p : QSpace ι₁ × QSpace ι₂ => (g : QSpace (ι₁ ⊕ ι₂) → ℂ) (Sum.elim p.1 p.2))
        ((qMeasure ι₁).prod (qMeasure ι₂)) :=
      (Lp.aestronglyMeasurable g).comp_measurePreserving hmp
    have hprod_m : AEMeasurable
        (fun p : QSpace ι₁ × QSpace ι₂ => ENNReal.ofReal (‖(g : QSpace (ι₁ ⊕ ι₂) → ℂ) (Sum.elim p.1 p.2)‖ ^ 2))
        ((qMeasure ι₁).prod (qMeasure ι₂)) := by
      simpa [Pi.pow_apply] using (hprod.norm.pow 2).aemeasurable.ennreal_ofReal
    have hmeas_int : AEMeasurable
        (fun q₂ => ∫⁻ q₁, ENNReal.ofReal (‖(g : QSpace (ι₁ ⊕ ι₂) → ℂ) (Sum.elim q₁ q₂)‖ ^ 2) ∂qMeasure ι₁)
        (qMeasure ι₂) :=
      hprod_m.lintegral_prod_left'
    refine hmeas_int.congr ?_
    filter_upwards [qSlice_coeFn_ae g] with q₂ hq₂
    rw [lp_ofReal_norm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hq₂] with q₁ hq₁
    rw [hq₁]
  -- On every `z ∈ D_span`, `ιH₁ ((S z) q₂) = qSlice (wisEquiv J b hb z.val.1) q₂` a.e.
  have hcore_ae : ∀ z ∈ D_span,
      ∀ᵐ q₂ ∂qMeasure ι₂,
        ιH₁ ((S z : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂) =
          qSlice (wisEquiv J b hb z.val.1) q₂ := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨h, rfl⟩
      have hSh : S ⟨⟨expVec h, _⟩⟩ = expToSlice h :=
        linearIsometryOfInner_apply _ _ hdense_exp hexpToSlice_inner h
      rw [hSh]
      set p := (E.symm h).ofLp
      have hpE : E (WithLp.toLp 2 (p.1, p.2)) = h := E.apply_symm_apply h
      have hwick := wickExp_lpSum_coeFn (b₁.repr p.1) (b₂.repr p.2)
      rw [← hrepr_E p.1 p.2, hpE, ← wisEquiv_expVec J b hb h] at hwick
      rw [← wisEquiv_expVec J₁ b₁ hb₁ p.1, ← wisEquiv_expVec J₂ b₂ hb₂ p.2] at hwick
      have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
      have hprod_ae : ∀ᵐ pr ∂((qMeasure ι₁).prod (qMeasure ι₂)),
          (wisEquiv J b hb (expVec h) : QSpace (ι₁ ⊕ ι₂) → ℂ) (Sum.elim pr.1 pr.2) =
            (wisEquiv J₁ b₁ hb₁ (expVec p.1) : QSpace ι₁ → ℂ) pr.1 *
              (wisEquiv J₂ b₂ hb₂ (expVec p.2) : QSpace ι₂ → ℂ) pr.2 :=
        hmp.quasiMeasurePreserving.ae hwick
      have hcurry := ae_ae_swap_of_ae_prod hprod_ae
      filter_upwards [prodState_coeFn (wisEquiv J₂ b₂ hb₂ (expVec p.2))
          (⟨⟨expVec p.1, ((dGamma A₁).form_hasFormCore_domain _).le_domain
            (expVec_mem_dGamma A₁ ⟨p.1, mem_ofCLM_domain T₁ hT₁_sa p.1⟩)⟩⟩ :
            SemiboundedForm.FormSpace q₁ 1 hγ₁),
        qSlice_coeFn_ae (wisEquiv J b hb (expVec h)), hcurry] with q₂ h1 h2 h3
      dsimp only [expToSlice]
      rw [h1, map_smul]
      change ((wisEquiv J₂ b₂ hb₂ (expVec p.2) : QSpace ι₂ → ℂ) q₂) • wisEquiv J₁ b₁ hb₁ (expVec p.1) = _
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul ((wisEquiv J₂ b₂ hb₂ (expVec p.2) : QSpace ι₂ → ℂ) q₂)
          (wisEquiv J₁ b₁ hb₁ (expVec p.1)), h2, h3] with q₁ ha hb hc
      rw [ha, Pi.smul_apply, smul_eq_mul, hb, hc, mul_comm]
    · filter_upwards [Lp.coeFn_zero (SemiboundedForm.FormSpace q₁ 1 hγ₁) 2 (qMeasure ι₂),
        qSlice_zero_ae (ι₁ := ι₁) (ι₂ := ι₂) (K := ℂ)] with q₂ h1 h2
      rw [map_zero, h1, Pi.zero_apply, map_zero]
      have h0 : wisEquiv J b hb ((0 : SemiboundedForm.FormSpace q 1 hγ).val.1) = 0 := map_zero _
      rw [h0, h2]
    · intro x y _ _ hx hy
      filter_upwards [Lp.coeFn_add (S x) (S y),
        qSlice_add_ae (wisEquiv J b hb x.val.1) (wisEquiv J b hb y.val.1), hx, hy] with q₂ h1 h2 h3 h4
      rw [map_add, h1, Pi.add_apply, map_add, h3, h4, ← h2]
      congr 1
      exact (map_add (wisEquiv J b hb) x.val.1 y.val.1).symm
    · intro r x _ hx
      filter_upwards [Lp.coeFn_smul r (S x),
        qSlice_smul_ae r (wisEquiv J b hb x.val.1), hx] with q₂ h1 h2 h3
      rw [map_smul, h1, Pi.smul_apply, map_smul, h3, ← h2]
      congr 1
      exact (map_smul (wisEquiv J b hb) r x.val.1).symm
  -- Fast approximating sequence `v n ∈ D_span` with `‖v n - x₀‖ < (1 / 2) ^ n`.
  set x₀ : SemiboundedForm.FormSpace q 1 hγ := ⟨⟨ψ, hf⟩⟩
  have hpick : ∀ n : ℕ, ∃ v : SemiboundedForm.FormSpace q 1 hγ, v ∈ D_span ∧ dist v x₀ < (1 / 2 : ℝ) ^ n := fun n => by
    have hcl : x₀ ∈ closure (D_span : Set _) := by
      rw [← Submodule.topologicalClosure_coe, hdense_exp]; trivial
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨v, hv, hdist⟩ := hcl ((1 / 2 : ℝ) ^ n) (by positivity)
    exact ⟨v, hv, by rwa [dist_comm]⟩
  let v : ℕ → SemiboundedForm.FormSpace q 1 hγ := fun n => (hpick n).choose
  have hv_mem : ∀ n, v n ∈ D_span := fun n => (hpick n).choose_spec.1
  have hv_norm : ∀ n, ‖v n - x₀‖ < (1 / 2 : ℝ) ^ n := fun n => by
    rw [← dist_eq_norm]; exact (hpick n).choose_spec.2
  have hgeom_sum : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hgeom_tsum_ne_top : (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom_sum]
    exact ENNReal.ofReal_ne_top
  -- (A) `S (v n) q₂ → S x₀ q₂` for a.e. `q₂`.
  have hS_ae_conv : ∀ᵐ q₂ ∂qMeasure ι₂,
      Tendsto (fun n => (S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂)
        atTop (𝓝 ((S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂)) := by
    have hmeas_n : ∀ n : ℕ, AEMeasurable (fun q₂ => ENNReal.ofReal
        (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
          (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2)) (qMeasure ι₂) := fun n => by
      simpa [Pi.pow_apply, Pi.sub_apply] using
        (((Lp.aestronglyMeasurable (S (v n))).sub (Lp.aestronglyMeasurable (S x₀))).norm.pow 2).aemeasurable.ennreal_ofReal
    have hmeas_sum : AEMeasurable (fun q₂ => ∑' n : ℕ, ENNReal.ofReal
        (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
          (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2)) (qMeasure ι₂) := by
      have hsup : (fun q₂ => ∑' n : ℕ, ENNReal.ofReal
          (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
            (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2)) =
          fun q₂ => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal
            (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
              (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) :=
        funext fun q₂ => ENNReal.tsum_eq_iSup_nat
      rw [hsup]
      exact AEMeasurable.iSup fun N => Finset.aemeasurable_fun_sum (Finset.range N) fun n _ => hmeas_n n
    have hlt : ∫⁻ q₂, ∑' n : ℕ, ENNReal.ofReal
        (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
          (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) ∂qMeasure ι₂ < ⊤ := by
      rw [lintegral_tsum hmeas_n]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hgeom_tsum_ne_top.lt_top
      have hsub_ae : (fun q₂ => ENNReal.ofReal
            (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
              (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2)) =ᵐ[qMeasure ι₂]
          fun q₂ => ENNReal.ofReal (‖(S (v n - x₀) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) := by
        filter_upwards [Lp.coeFn_sub (S (v n)) (S x₀)] with q₂ hq₂
        rw [map_sub, hq₂, Pi.sub_apply]
      rw [lintegral_congr_ae hsub_ae, ← lp_ofReal_norm_sq_eq_lintegral, S.norm_map]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖v n - x₀‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv_norm n).le 2
      have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rwa [hpow] at hsq
    filter_upwards [ae_lt_top' hmeas_sum hlt.ne] with q₂ hq₂
    have hsumm := ENNReal.summable_toReal hq₂.ne
    have hsumm' : Summable (fun n => ‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
        (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) := by
      refine hsumm.congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
    have ht_sq := hsumm'.tendsto_atTop_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_sqrt : Tendsto (fun n => Real.sqrt (‖(S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂ -
        (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp ht_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht_sqrt
  -- (B) `qSlice (wisEquiv (v n).val.1) q₂ → qSlice f q₂` for a.e. `q₂`.
  have hQ_ae_conv : ∀ᵐ q₂ ∂qMeasure ι₂,
      Tendsto (fun n => qSlice (wisEquiv J b hb (v n).val.1) q₂) atTop (𝓝 (qSlice f q₂)) := by
    let g : ℕ → Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)) := fun n => wisEquiv J b hb (v n).val.1 - f
    have hmeas_sum : AEMeasurable (fun q₂ => ∑' n : ℕ, ENNReal.ofReal (‖qSlice (g n) q₂‖ ^ 2)) (qMeasure ι₂) := by
      have hsup : (fun q₂ => ∑' n : ℕ, ENNReal.ofReal (‖qSlice (g n) q₂‖ ^ 2)) =
          fun q₂ => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (‖qSlice (g n) q₂‖ ^ 2) :=
        funext fun q₂ => ENNReal.tsum_eq_iSup_nat
      rw [hsup]
      exact AEMeasurable.iSup fun N => Finset.aemeasurable_fun_sum (Finset.range N) fun n _ => hae_qSlice_norm_sq (g n)
    have hlt : ∫⁻ q₂, ∑' n : ℕ, ENNReal.ofReal (‖qSlice (g n) q₂‖ ^ 2) ∂qMeasure ι₂ < ⊤ := by
      rw [lintegral_tsum fun n => hae_qSlice_norm_sq (g n)]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hgeom_tsum_ne_top.lt_top
      rw [lintegral_norm_sq_qSlice]
      refine ENNReal.ofReal_le_ofReal ?_
      have hg_norm : ‖g n‖ ^ 2 ≤ ‖v n - x₀‖ ^ 2 := by
        have hfg : g n = wisEquiv J b hb ((v n - x₀).val.1) := by
          dsimp only [g]
          rw [show (v n - x₀).val.1 = (v n).val.1 - ψ from rfl, map_sub,
            LinearIsometryEquiv.apply_symm_apply]
        rw [hfg, (wisEquiv J b hb).norm_map, SemiboundedForm.FormSpace.norm_sq_eq]
        have hnn := selfAdjoint_form_eval_nonneg (dGamma A) (dGamma_isSemiboundedBelow_zero A hT0)
          (dGamma_bddBelow_of_nonneg A hT0) (v n - x₀).val
        linarith
      have hsq : ‖v n - x₀‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv_norm n).le 2
      have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    have hsub_all : ∀ᵐ q₂ ∂qMeasure ι₂, ∀ n,
        qSlice (g n) q₂ = qSlice (wisEquiv J b hb (v n).val.1) q₂ - qSlice f q₂ :=
      ae_all_iff.2 fun n => qSlice_sub_ae (wisEquiv J b hb (v n).val.1) f
    filter_upwards [ae_lt_top' hmeas_sum hlt.ne, hsub_all] with q₂ hq₂ hsub
    have hsumm := ENNReal.summable_toReal hq₂.ne
    have hsumm' : Summable (fun n => ‖qSlice (wisEquiv J b hb (v n).val.1) q₂ - qSlice f q₂‖ ^ 2) := by
      refine hsumm.congr fun n => ?_
      rw [ENNReal.toReal_ofReal (sq_nonneg _), hsub n]
    have ht_sq := hsumm'.tendsto_atTop_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_sqrt : Tendsto (fun n => Real.sqrt (‖qSlice (wisEquiv J b hb (v n).val.1) q₂ - qSlice f q₂‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp ht_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht_sqrt
  -- (C) Combine (A), (B), and `hcore_ae (v n)` to obtain `ιH₁ ((S x₀) q₂) = qSlice f q₂` a.e.!
  have hslice_eq : ∀ᵐ q₂ ∂qMeasure ι₂,
      ιH₁ ((S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂) = qSlice f q₂ := by
    have hall := ae_all_iff.2 fun n => hcore_ae (v n) (hv_mem n)
    filter_upwards [hS_ae_conv, hQ_ae_conv, hall] with q₂ hS hQ hEq
    have ht1 : Tendsto (fun n => ιH₁ ((S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂))
        atTop (𝓝 (ιH₁ ((S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂))) :=
      (ιH₁.continuous.tendsto _).comp hS
    have hfun : (fun n => ιH₁ ((S (v n) : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂)) =
        fun n => qSlice (wisEquiv J b hb (v n).val.1) q₂ := funext hEq
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 hQ
  -- (D) Pointwise energy identity: `‖(S x₀) q₂‖² = dGammaQExt ... (qSlice f q₂) + ‖qSlice f q₂‖²` a.e.
  have hpt : ∀ᵐ q₂ ∂qMeasure ι₂,
      ENNReal.ofReal (‖(S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) =
        dGammaQExt J₁ b₁ hb₁ A₁ hT₁0 (qSlice f q₂) + ENNReal.ofReal (‖qSlice f q₂‖ ^ 2) := by
    filter_upwards [hslice_eq] with q₂ hq₂
    set y := (S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂
    have hsymm : (wisEquiv J₁ b₁ hb₁).symm (qSlice f q₂) = y.val.1 := by
      rw [← hq₂]
      exact (wisEquiv J₁ b₁ hb₁).symm_apply_apply y.val.1
    have hmem : (wisEquiv J₁ b₁ hb₁).symm (qSlice f q₂) ∈ q₁.domain := by
      rw [hsymm]; exact y.val.2
    have hdG : dGammaQExt J₁ b₁ hb₁ A₁ hT₁0 (qSlice f q₂) = ENNReal.ofReal (q₁.eval y.val) := by
      unfold dGammaQExt; split_ifs with h'
      · congr 1; congr 1; exact Subtype.ext hsymm
      · exact absurd hmem h'
    have hnorm_y : ‖y.val.1‖ = ‖qSlice f q₂‖ := by
      rw [← hsymm, (wisEquiv J₁ b₁ hb₁).symm.norm_map]
    have hq1_nn := selfAdjoint_form_eval_nonneg (dGamma A₁) (dGamma_isSemiboundedBelow_zero A₁ hT₁0)
      (dGamma_bddBelow_of_nonneg A₁ hT₁0) y.val
    rw [hdG, SemiboundedForm.FormSpace.norm_sq_eq, one_mul, hnorm_y,
      ENNReal.ofReal_add hq1_nn (sq_nonneg _)]
  have hmeas_S0 : AEMeasurable
      (fun q₂ => ENNReal.ofReal (‖(S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2))
      (qMeasure ι₂) := by
    simpa [Pi.pow_apply] using ((Lp.aestronglyMeasurable (S x₀)).norm.pow 2).aemeasurable.ennreal_ofReal
  have hmeas_dG : AEMeasurable (fun q₂ => dGammaQExt J₁ b₁ hb₁ A₁ hT₁0 (qSlice f q₂)) (qMeasure ι₂) := by
    refine (hmeas_S0.sub (hae_qSlice_norm_sq f)).congr ?_
    filter_upwards [hpt] with q₂ hq₂
    dsimp only [Pi.sub_apply]
    rw [hq₂, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  refine ⟨hmeas_dG, ?_⟩
  have hLHS : ∫⁻ q₂, ENNReal.ofReal (‖(S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) ∂qMeasure ι₂ =
      dGammaQExt J b hb A hT0 f + ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← lp_ofReal_norm_sq_eq_lintegral, S.norm_map, SemiboundedForm.FormSpace.norm_sq_eq, one_mul]
    have hnorm_ψ : ‖ψ‖ = ‖f‖ := (wisEquiv J b hb).symm.norm_map f
    have hq_nn := selfAdjoint_form_eval_nonneg (dGamma A) (dGamma_isSemiboundedBelow_zero A hT0)
      (dGamma_bddBelow_of_nonneg A hT0) ⟨ψ, hf⟩
    rw [hnorm_ψ, ENNReal.ofReal_add hq_nn (sq_nonneg _)]
    congr 1
    unfold dGammaQExt; split_ifs with h'
    · rfl
    · exact absurd hf h'
  have hRHS : ∫⁻ q₂, ENNReal.ofReal (‖(S x₀ : QSpace ι₂ → SemiboundedForm.FormSpace q₁ 1 hγ₁) q₂‖ ^ 2) ∂qMeasure ι₂ =
      (∫⁻ q₂, dGammaQExt J₁ b₁ hb₁ A₁ hT₁0 (qSlice f q₂) ∂qMeasure ι₂) + ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_congr_ae hpt, lintegral_add_right' _ (hae_qSlice_norm_sq f), lintegral_norm_sq_qSlice]
  have hEq : (∫⁻ q₂, dGammaQExt J₁ b₁ hb₁ A₁ hT₁0 (qSlice f q₂) ∂qMeasure ι₂) + ENNReal.ofReal (‖f‖ ^ 2) =
      dGammaQExt J b hb A hT0 f + ENNReal.ofReal (‖f‖ ^ 2) := hRHS.symm.trans hLHS
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 hEq

/-- **Scalar block-left Fubini inequality for `dΓ(T₁ ⊕ 0)` on `QSpace (ι₁ ⊕ ι₂)`** (unconditional
for all `f : Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂))`). -/
theorem dGammaQExt_blockLeft
    {H₁ H₂ ℌ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J₁ : Conjugation H₁) (b₁ : HilbertBasis ι₁ ℂ H₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation H₂) (b₂ : HilbertBasis ι₂ ℂ H₂) (hb₂ : ∀ j, J₂.toEquiv (b₂ j) = b₂ j)
    (J : Conjugation ℌ) (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ) (hb : ∀ x, J.toEquiv (b x) = b x)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j)))
    (T₁ : H₁ →L[ℂ] H₁) (hT₁_sa : IsSelfAdjoint T₁)
    (hT₁0 : (SelfAdjointOperator.ofCLM T₁ hT₁_sa).toPMap.IsSemiboundedBelow 0)
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T)
    (hT0 : (SelfAdjointOperator.ofCLM T hT_sa).toPMap.IsSemiboundedBelow 0)
    (hTE : ∀ (x₁ : H₁) (x₂ : H₂), T (E (WithLp.toLp 2 (x₁, x₂))) = E (WithLp.toLp 2 (T₁ x₁, 0)))
    (f : Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∫⁻ q₂, dGammaQExt J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0 (qSlice f q₂) ∂qMeasure ι₂ ≤
      dGammaQExt J b hb (SelfAdjointOperator.ofCLM T hT_sa) hT0 f := by
  by_cases hf : (wisEquiv J b hb).symm f ∈
      ((dGamma (SelfAdjointOperator.ofCLM T hT_sa)).form
        (dGamma_bddBelow_of_nonneg (SelfAdjointOperator.ofCLM T hT_sa) hT0)).domain
  · exact le_of_eq (dGammaQExt_blockLeft_of_mem J₁ b₁ hb₁ J₂ b₂ hb₂ J b hb E hE_inl hE_inr
      T₁ hT₁_sa hT₁0 T hT_sa hT0 hTE f hf).2
  · unfold dGammaQExt; split_ifs with h'
    · exact absurd h' hf
    · exact le_top

/-- Helper: for any `Ψ : Lp K 2 μ`, a single null set off which every coordinate outside the
countable support `S = {α | ⟪e_α, Ψ⟫ ≠ 0}` vanishes identically pointwise. -/
private lemma ae_inner_canonicalBasis_eq_zero_of_notMem_support
    {ι : Type*} {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Ψ : Lp K 2 (qMeasure ι)) :
    ∀ᵐ q ∂qMeasure ι,
      ∀ β : canonicalBasisIdx K,
        β ∉ {α : canonicalBasisIdx K | (innerSL ℂ (canonicalBasis K α)).compLp Ψ ≠ 0} →
          ⟪canonicalBasis K β, (Ψ : QSpace ι → K) q⟫_ℂ = 0 := by
  classical
  have hsupp := ae_norm_sq_eq_tsum_support (canonicalBasis K) Ψ
  let S : Set (canonicalBasisIdx K) :=
    {α : canonicalBasisIdx K | (innerSL ℂ (canonicalBasis K α)).compLp Ψ ≠ 0}
  have _ : Countable S := hsupp.1.to_subtype
  have hcoeff_all : ∀ᵐ q ∂qMeasure ι, ∀ α : S,
      ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ : QSpace ι → ℂ) q =
        ⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ :=
    ae_all_iff.2 fun α => (innerSL ℂ (canonicalBasis K α.1)).coeFn_compLp Ψ
  filter_upwards [hsupp.2, hcoeff_all] with q hq hcoeff β hβ
  have hparseval : HasSum (fun α : canonicalBasisIdx K =>
      ‖⟪canonicalBasis K α, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2)
      (‖(Ψ : QSpace ι → K) q‖ ^ 2) := by
    have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      ((canonicalBasis K).repr ((Ψ : QSpace ι → K) q))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply] at h1
    exact h1
  have hS_eq : (∑' α : S, ENNReal.ofReal (‖⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (‖(Ψ : QSpace ι → K) q‖ ^ 2) := by
    rw [hq]
    refine tsum_congr fun α => by rw [hcoeff α]
  have hS_summ : Summable (fun α : S => ‖⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2) :=
    hparseval.summable.comp_injective Subtype.val_injective
  have hS_tsum : ∑' α : S, ‖⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 =
      ‖(Ψ : QSpace ι → K) q‖ ^ 2 := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hS_summ
    rw [← h1] at hS_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).1 hS_eq
  have hle_total : ‖⟪canonicalBasis K β, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 +
      ∑' α : S, ‖⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 ≤
      ‖(Ψ : QSpace ι → K) q‖ ^ 2 := by
    have hfin_le : ∀ F : Finset S,
        ‖⟪canonicalBasis K β, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 +
          ∑ α ∈ F, ‖⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 ≤
          ‖(Ψ : QSpace ι → K) q‖ ^ 2 := fun F => by
      let G : Finset (canonicalBasisIdx K) := insert β (F.image Subtype.val)
      have hβ_not : β ∉ F.image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro α _ hval; exact hβ (hval ▸ α.2)
      have hsum_G : ∑ α ∈ G, ‖⟪canonicalBasis K α, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 =
          ‖⟪canonicalBasis K β, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 +
            ∑ α ∈ F, ‖⟪canonicalBasis K α.1, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_insert hβ_not, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      rw [← hsum_G]
      exact sum_le_hasSum G (fun _ _ => sq_nonneg _) hparseval
    exact le_of_tendsto (tendsto_const_nhds.add hS_summ.hasSum) (Eventually.of_forall hfin_le)
  have hsq0 : ‖⟪canonicalBasis K β, (Ψ : QSpace ι → K) q⟫_ℂ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖⟪canonicalBasis K β, (Ψ : QSpace ι → K) q⟫_ℂ‖]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)

/-- Abstract Tonelli identity for an uncountable `tsum` supported on a countable subset `S`. -/
private lemma lintegral_tsum_of_support {α : Type*} (S : Set α) [Countable S]
    (g : α → QSpace ι₂ → ℝ≥0∞) (c : α → ℝ≥0∞)
    (hg_zero : ∀ᵐ q₂ ∂qMeasure ι₂, ∀ a, a ∉ S → g a q₂ = 0)
    (hc_zero : ∀ a, a ∉ S → c a = 0)
    (hblock : ∀ a : S, AEMeasurable (g a.1) (qMeasure ι₂) ∧ ∫⁻ q₂, g a.1 q₂ ∂qMeasure ι₂ = c a.1) :
    ∫⁻ q₂, (∑' a : α, g a q₂) ∂qMeasure ι₂ = ∑' a : α, c a := by
  have hsub_g : (fun q₂ => ∑' a : α, g a q₂) =ᵐ[qMeasure ι₂] fun q₂ => ∑' a : S, g a.1 q₂ := by
    filter_upwards [hg_zero] with q₂ hq₂
    rw [tsum_subtype S (fun a => g a q₂)]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha, hq₂ a ha]
  rw [lintegral_congr_ae hsub_g, lintegral_tsum fun a => (hblock a).1]
  have hterm : (fun a : S => ∫⁻ q₂, g a.1 q₂ ∂qMeasure ι₂) = fun a : S => c a.1 :=
    funext fun a => (hblock a).2
  rw [hterm, tsum_subtype S c]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, hc_zero a ha]

/-- Abstract Fubini lemma for countable-support coordinate sums of `qSlice`: keeps `dGammaQExt`
completely abstract so `dGammaTensorForm_blockLeft` elaborates instantaneously. -/
private lemma lintegral_tsum_block_le
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (F₁ : Lp ℂ 2 (qMeasure ι₁) → ℝ≥0∞) (hF₁0 : F₁ 0 = 0)
    (F : Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)) → ℝ≥0∞) (hF0 : F 0 = 0)
    (hblock : ∀ f : Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)), F f ≠ ⊤ →
      AEMeasurable (fun q₂ => F₁ (qSlice f q₂)) (qMeasure ι₂) ∧
        ∫⁻ q₂, F₁ (qSlice f q₂) ∂qMeasure ι₂ = F f)
    (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∫⁻ q₂, (∑' α : canonicalBasisIdx K,
        F₁ ((innerSL ℂ (canonicalBasis K α)).compLp (qSlice Ψ q₂))) ∂qMeasure ι₂ ≤
      ∑' α : canonicalBasisIdx K, F ((innerSL ℂ (canonicalBasis K α)).compLp Ψ) := by
  by_cases htop : (∑' α : canonicalBasisIdx K, F ((innerSL ℂ (canonicalBasis K α)).compLp Ψ)) = ⊤
  · rw [htop]; exact le_top
  have hfin_all : ∀ α : canonicalBasisIdx K,
      F ((innerSL ℂ (canonicalBasis K α)).compLp Ψ) ≠ ⊤ := fun α hα_top => by
    have hle : (⊤ : ℝ≥0∞) ≤ ∑' β : canonicalBasisIdx K, F ((innerSL ℂ (canonicalBasis K β)).compLp Ψ) := by
      rw [← hα_top]
      exact ENNReal.le_tsum (f := fun β => F ((innerSL ℂ (canonicalBasis K β)).compLp Ψ)) α
    exact htop (top_unique hle)
  have hsupp := ae_norm_sq_eq_tsum_support (canonicalBasis K) Ψ
  let S : Set (canonicalBasisIdx K) :=
    {α : canonicalBasisIdx K | (innerSL ℂ (canonicalBasis K α)).compLp Ψ ≠ 0}
  have _ : Countable S := hsupp.1.to_subtype
  have hcompl_all := ae_inner_canonicalBasis_eq_zero_of_notMem_support Ψ
  have hmp := (measurePreserving_qSpaceSumEquiv ι₁ ι₂).symm
  have hprod_compl : ∀ᵐ p ∂((qMeasure ι₁).prod (qMeasure ι₂)),
      ∀ β : canonicalBasisIdx K, β ∉ S →
        ⟪canonicalBasis K β, (Ψ : QSpace (ι₁ ⊕ ι₂) → K) (Sum.elim p.1 p.2)⟫_ℂ = 0 :=
    hmp.quasiMeasurePreserving.ae hcompl_all
  have hcurry_compl := ae_ae_swap_of_ae_prod hprod_compl
  refine le_of_eq (lintegral_tsum_of_support S
    (fun α q₂ => F₁ ((innerSL ℂ (canonicalBasis K α)).compLp (qSlice Ψ q₂)))
    (fun α => F ((innerSL ℂ (canonicalBasis K α)).compLp Ψ)) ?_ ?_ ?_)
  · filter_upwards [qSlice_coeFn_ae Ψ, hcurry_compl] with q₂ hq₂ hcompl α hα
    have h0 : (innerSL ℂ (canonicalBasis K α)).compLp (qSlice Ψ q₂) = 0 := by
      apply Lp.ext
      filter_upwards [(innerSL ℂ (canonicalBasis K α)).coeFn_compLp (qSlice Ψ q₂),
        hq₂, hcompl, Lp.coeFn_zero ℂ 2 (qMeasure ι₁)] with q₁ ha hb hc hd
      rw [ha, hb, innerSL_apply_apply, hc α hα, hd]; rfl
    rw [h0, hF₁0]
  · intro α hα
    have h0 : (innerSL ℂ (canonicalBasis K α)).compLp Ψ = 0 := by by_contra hne; exact hα hne
    rw [h0, hF0]
  · intro α
    have hcomp := compLp_qSlice_ae (innerSL ℂ (canonicalBasis K α.1)) Ψ
    have hae : (fun q₂ => F₁ ((innerSL ℂ (canonicalBasis K α.1)).compLp (qSlice Ψ q₂))) =ᵐ[qMeasure ι₂]
        fun q₂ => F₁ (qSlice ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ) q₂) :=
      hcomp.mono fun q₂ hq₂ => congrArg F₁ hq₂
    have hb := hblock ((innerSL ℂ (canonicalBasis K α.1)).compLp Ψ) (hfin_all α.1)
    exact ⟨hb.1.congr hae.symm, (lintegral_congr_ae hae).trans hb.2⟩

/-- **Vector-valued block-left Fubini inequality for `dΓ(T₁ ⊕ 0) ⊗ 1_K` on `QSpace (ι₁ ⊕ ι₂)`**
for an arbitrary complete complex Hilbert space `K` (no separability assumption required). -/
theorem dGammaTensorForm_blockLeft
    {H₁ H₂ ℌ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J₁ : Conjugation H₁) (b₁ : HilbertBasis ι₁ ℂ H₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation H₂) (b₂ : HilbertBasis ι₂ ℂ H₂) (hb₂ : ∀ j, J₂.toEquiv (b₂ j) = b₂ j)
    (J : Conjugation ℌ) (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ) (hb : ∀ x, J.toEquiv (b x) = b x)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j)))
    (T₁ : H₁ →L[ℂ] H₁) (hT₁_sa : IsSelfAdjoint T₁)
    (hT₁0 : (SelfAdjointOperator.ofCLM T₁ hT₁_sa).toPMap.IsSemiboundedBelow 0)
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T)
    (hT0 : (SelfAdjointOperator.ofCLM T hT_sa).toPMap.IsSemiboundedBelow 0)
    (hTE : ∀ (x₁ : H₁) (x₂ : H₂), T (E (WithLp.toLp 2 (x₁, x₂))) = E (WithLp.toLp 2 (T₁ x₁, 0)))
    (Ψ : Lp K 2 (qMeasure (ι₁ ⊕ ι₂))) :
    ∫⁻ q₂, dGammaTensorForm J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0 (qSlice Ψ q₂) ∂qMeasure ι₂ ≤
      dGammaTensorForm J b hb (SelfAdjointOperator.ofCLM T hT_sa) hT0 Ψ := by
  refine lintegral_tsum_block_le
    (dGammaQExt J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0)
    (dGammaQExt_zero _ _ _ _ _)
    (dGammaQExt J b hb (SelfAdjointOperator.ofCLM T hT_sa) hT0)
    (dGammaQExt_zero _ _ _ _ _)
    (fun f hf => ?_) Ψ
  have hmem : (wisEquiv J b hb).symm f ∈
      ((dGamma (SelfAdjointOperator.ofCLM T hT_sa)).form
        (dGamma_bddBelow_of_nonneg (SelfAdjointOperator.ofCLM T hT_sa) hT0)).domain := by
    by_contra hnot
    apply hf
    unfold dGammaQExt
    exact dite_eq_right hnot
  exact dGammaQExt_blockLeft_of_mem J₁ b₁ hb₁ J₂ b₂ hb₂ J b hb E hE_inl hE_inr
    T₁ hT₁_sa hT₁0 T hT_sa hT0 hTE f hmem

/-- **Compressed vacuum-pullback bound for `dΓ(T)` on `Ψ₁ ⊗ Ω₂`** (scalar version):
for any orthogonal splitting `E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ` intertwining `J`-real bases
`b₁, b₂` with `b`, and any bounded nonnegative self-adjoint `T : ℌ →L[ℂ] ℌ` with compression
`T₁ : H₁ →L[ℂ] H₁` satisfying `⟪x₁, T₁ y₁⟫ = ⟪E (x₁, 0), T (E (y₁, 0))⟫`,
`dGammaQExt J b hb (ofCLM T) _ (qPullback φ₁) ≤ dGammaQExt J₁ b₁ hb₁ (ofCLM T₁) _ φ₁`
(with exact equality whenever the RHS is finite). -/
theorem dGammaQExt_pullback_le
    {H₁ H₂ ℌ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    (J₁ : Conjugation H₁) (b₁ : HilbertBasis ι₁ ℂ H₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation H₂) (b₂ : HilbertBasis ι₂ ℂ H₂) (_hb₂ : ∀ j, J₂.toEquiv (b₂ j) = b₂ j)
    (J : Conjugation ℌ) (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ) (hb : ∀ x, J.toEquiv (b x) = b x)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j)))
    (T₁ : H₁ →L[ℂ] H₁) (hT₁_sa : IsSelfAdjoint T₁)
    (hT₁0 : (SelfAdjointOperator.ofCLM T₁ hT₁_sa).toPMap.IsSemiboundedBelow 0)
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T)
    (hT0 : (SelfAdjointOperator.ofCLM T hT_sa).toPMap.IsSemiboundedBelow 0)
    (hTcomp : ∀ x₁ y₁ : H₁,
      ⟪x₁, T₁ y₁⟫_ℂ = ⟪E (WithLp.toLp 2 (x₁, 0)), T (E (WithLp.toLp 2 (y₁, 0)))⟫_ℂ)
    (φ₁ : Lp ℂ 2 (qMeasure ι₁)) :
    dGammaQExt J b hb (SelfAdjointOperator.ofCLM T hT_sa) hT0 (qPullback (ι₂ := ι₂) φ₁) ≤
      dGammaQExt J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0 φ₁ := by
  classical
  set A₁ := SelfAdjointOperator.ofCLM T₁ hT₁_sa
  set A := SelfAdjointOperator.ofCLM T hT_sa
  set q₁ := (dGamma A₁).form (dGamma_bddBelow_of_nonneg A₁ hT₁0)
  set q := (dGamma A).form (dGamma_bddBelow_of_nonneg A hT0)
  by_cases hφ₁ : (wisEquiv J₁ b₁ hb₁).symm φ₁ ∈ q₁.domain
  · set ψ₁ : FockSpace H₁ := (wisEquiv J₁ b₁ hb₁).symm φ₁
    have hγ₁ : q₁.IsCoerciveShift 1 := fun x => by
      have hnn := selfAdjoint_form_eval_nonneg (dGamma A₁) (dGamma_isSemiboundedBelow_zero A₁ hT₁0)
        (dGamma_bddBelow_of_nonneg A₁ hT₁0) x
      linarith
    have hγ : q.IsCoerciveShift 1 := fun x => by
      have hnn := selfAdjoint_form_eval_nonneg (dGamma A) (dGamma_isSemiboundedBelow_zero A hT0)
        (dGamma_bddBelow_of_nonneg A hT0) x
      linarith
    have _ : CompleteSpace (SemiboundedForm.FormSpace q₁ 1 hγ₁) :=
      ((dGamma A₁).form_isClosed _).completeSpace hγ₁
    have _ : CompleteSpace (SemiboundedForm.FormSpace q 1 hγ) :=
      ((dGamma A).form_isClosed _).completeSpace hγ
    let D_exp₁ : Submodule ℂ (FockSpace H₁) :=
      Submodule.span ℂ {φ : FockSpace H₁ | ∃ h : A₁.toPMap.domain, φ = expVec (h : H₁)}
    have hcore_q₁ : q₁.HasFormCore D_exp₁ :=
      hasFormCore_of_hasCore (dGamma A₁) (dGamma_bddBelow_of_nonneg A₁ hT₁0) (dGamma_hasCore_expVec A₁)
    let D_span₁ : Submodule ℂ (SemiboundedForm.FormSpace q₁ 1 hγ₁) :=
      Submodule.span ℂ (Set.range fun h : H₁ =>
        (⟨⟨expVec h, hcore_q₁.le_domain (Submodule.subset_span ⟨⟨h, mem_ofCLM_domain T₁ hT₁_sa h⟩, rfl⟩)⟩⟩ :
          SemiboundedForm.FormSpace q₁ 1 hγ₁))
    have hdense₁ : D_span₁.topologicalClosure = ⊤ := by
      have h1 := ((SemiboundedForm.hasFormCore_iff_of_shift hγ₁).1 hcore_q₁).2
      rw [Submodule.eq_top_iff']
      intro x
      change x ∈ closure _
      have hsub : {z : SemiboundedForm.FormSpace q₁ 1 hγ₁ | z.val.1 ∈ D_exp₁} ⊆ (D_span₁ : Set _) := by
        intro z hz
        change z ∈ D_span₁
        have hrec : ∀ w ∈ D_exp₁, ∀ (hw : w ∈ q₁.domain),
            (⟨⟨w, hw⟩⟩ : SemiboundedForm.FormSpace q₁ 1 hγ₁) ∈ D_span₁ := by
          intro w hwD
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hwD
          · rintro _ ⟨h, rfl⟩ hw; exact Submodule.subset_span ⟨h.1, rfl⟩
          · intro hw; exact Submodule.zero_mem _
          · intro a c haD hcD ha hc hac
            have haq := hcore_q₁.le_domain haD
            have hcq := hcore_q₁.le_domain hcD
            have heq : (⟨⟨a + c, hac⟩⟩ : SemiboundedForm.FormSpace q₁ 1 hγ₁) = ⟨⟨a, haq⟩⟩ + ⟨⟨c, hcq⟩⟩ := rfl
            rw [heq]; exact Submodule.add_mem _ (ha haq) (hc hcq)
          · intro r a haD ha hra
            have haq := hcore_q₁.le_domain haD
            have heq : (⟨⟨r • a, hra⟩⟩ : SemiboundedForm.FormSpace q₁ 1 hγ₁) = r • ⟨⟨a, haq⟩⟩ := rfl
            rw [heq]; exact Submodule.smul_mem _ r (ha haq)
        exact hrec z.val.1 hz z.val.2
      exact closure_mono hsub (h1 x)
    let expEmbed : H₁ → SemiboundedForm.FormSpace q 1 hγ := fun h =>
      ⟨⟨expVec (E (WithLp.toLp 2 (h, 0))),
        ((dGamma A).form_hasFormCore_domain _).le_domain
          (expVec_mem_dGamma A ⟨E (WithLp.toLp 2 (h, 0)), mem_ofCLM_domain T hT_sa _⟩)⟩⟩
    have hexpEmbed_inner : ∀ x₁ y₁ : H₁,
        ⟪expEmbed x₁, expEmbed y₁⟫_ℂ =
          ⟪(⟨⟨expVec x₁, hcore_q₁.le_domain (Submodule.subset_span ⟨⟨x₁, mem_ofCLM_domain T₁ hT₁_sa x₁⟩, rfl⟩)⟩⟩ :
              SemiboundedForm.FormSpace q₁ 1 hγ₁),
            ⟨⟨expVec y₁, hcore_q₁.le_domain (Submodule.subset_span ⟨⟨y₁, mem_ofCLM_domain T₁ hT₁_sa y₁⟩, rfl⟩)⟩⟩⟫_ℂ := fun x₁ y₁ => by
      have hsesq : q.toSesq (expEmbed x₁).val (expEmbed y₁).val =
          ⟪E (WithLp.toLp 2 (x₁, 0)), T (E (WithLp.toLp 2 (y₁, 0)))⟫_ℂ *
            Complex.exp ⟪E (WithLp.toLp 2 (x₁, 0)), E (WithLp.toLp 2 (y₁, 0))⟫_ℂ := by
        rw [selfAdjoint_form_sesq_domain (dGamma A) _
          ⟨expVec _, expVec_mem_dGamma A ⟨_, mem_ofCLM_domain T hT_sa _⟩⟩
          ⟨expVec _, expVec_mem_dGamma A ⟨_, mem_ofCLM_domain T hT_sa _⟩⟩]
        exact inner_expVec_dGamma_ofCLM T hT_sa _ _
      have hsesq1 : q₁.toSesq
          ⟨expVec x₁, hcore_q₁.le_domain (Submodule.subset_span ⟨⟨x₁, mem_ofCLM_domain T₁ hT₁_sa x₁⟩, rfl⟩)⟩
          ⟨expVec y₁, hcore_q₁.le_domain (Submodule.subset_span ⟨⟨y₁, mem_ofCLM_domain T₁ hT₁_sa y₁⟩, rfl⟩)⟩ =
          ⟪x₁, T₁ y₁⟫_ℂ * Complex.exp ⟪x₁, y₁⟫_ℂ := by
        rw [selfAdjoint_form_sesq_domain (dGamma A₁) _
          ⟨expVec x₁, expVec_mem_dGamma A₁ ⟨x₁, mem_ofCLM_domain T₁ hT₁_sa x₁⟩⟩
          ⟨expVec y₁, expVec_mem_dGamma A₁ ⟨y₁, mem_ofCLM_domain T₁ hT₁_sa y₁⟩⟩]
        exact inner_expVec_dGamma_ofCLM T₁ hT₁_sa x₁ y₁
      have hinner_E : ⟪E (WithLp.toLp 2 (x₁, 0)), E (WithLp.toLp 2 (y₁, 0))⟫_ℂ = ⟪x₁, y₁⟫_ℂ := by
        rw [LinearIsometryEquiv.inner_map_map]; simp [WithLp.prod_inner_apply]
      change q.toSesq _ _ + (1 : ℂ) * ⟪expVec (E (WithLp.toLp 2 (x₁, 0))), expVec (E (WithLp.toLp 2 (y₁, 0)))⟫_ℂ =
        q₁.toSesq _ _ + (1 : ℂ) * ⟪expVec x₁, expVec y₁⟫_ℂ
      rw [hsesq, hsesq1, inner_expVec, inner_expVec, hinner_E, ← hTcomp x₁ y₁]
    let P : SemiboundedForm.FormSpace q₁ 1 hγ₁ →ₗᵢ[ℂ] SemiboundedForm.FormSpace q 1 hγ :=
      linearIsometryOfInner
        (fun h : H₁ => (⟨⟨expVec h, hcore_q₁.le_domain (Submodule.subset_span ⟨⟨h, mem_ofCLM_domain T₁ hT₁_sa h⟩, rfl⟩)⟩⟩ :
          SemiboundedForm.FormSpace q₁ 1 hγ₁))
        expEmbed hdense₁ hexpEmbed_inner
    let L₁ : SemiboundedForm.FormSpace q₁ 1 hγ₁ →L[ℂ] Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)) :=
      ((wisEquiv J b hb).toLinearIsometry.toContinuousLinearMap.comp
        (SemiboundedForm.FormSpace.toHilbert q 1 hγ)).comp P.toContinuousLinearMap
    let L₂ : SemiboundedForm.FormSpace q₁ 1 hγ₁ →L[ℂ] Lp ℂ 2 (qMeasure (ι₁ ⊕ ι₂)) :=
      ((qPullbackIsometry (ι₁ := ι₁) (ι₂ := ι₂) ℂ).toContinuousLinearMap.comp
        (wisEquiv J₁ b₁ hb₁).toLinearIsometry.toContinuousLinearMap).comp
        (SemiboundedForm.FormSpace.toHilbert q₁ 1 hγ₁)
    have hL_eq : L₁ = L₂ := by
      have hdense_set : Dense (D_span₁ : Set (SemiboundedForm.FormSpace q₁ 1 hγ₁)) := by
        intro z; rw [← Submodule.topologicalClosure_coe, hdense₁]; trivial
      refine ContinuousLinearMap.ext fun z => congrFun (Continuous.ext_on hdense_set L₁.continuous L₂.continuous ?_) z
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨h, rfl⟩
        have hPh : P ⟨⟨expVec h, _⟩⟩ = expEmbed h :=
          linearIsometryOfInner_apply _ _ hdense₁ hexpEmbed_inner h
        change wisEquiv J b hb (P ⟨⟨expVec h, _⟩⟩).val.1 = qPullback (wisEquiv J₁ b₁ hb₁ (expVec h))
        rw [hPh]
        change wisEquiv J b hb (expVec (E (WithLp.toLp 2 (h, 0)))) =
          qPullback (wisEquiv J₁ b₁ hb₁ (expVec h))
        rw [wisEquiv_expVec, wisEquiv_expVec]
        have hrepr : b.repr (E (WithLp.toLp 2 (h, 0))) = lpSum (b₁.repr h) 0 := by
          ext k; rw [HilbertBasis.repr_apply_apply]
          cases k with
          | inl i =>
            rw [lpSum_inl, hE_inl i, LinearIsometryEquiv.inner_map_map, HilbertBasis.repr_apply_apply]
            simp [WithLp.prod_inner_apply]
          | inr j =>
            rw [lpSum_inr, hE_inr j, LinearIsometryEquiv.inner_map_map]
            simp [WithLp.prod_inner_apply]
        rw [hrepr]
        have hwick0 : (wickExp (0 : lp (fun _ : ι₂ => ℂ) 2) : QSpace ι₂ → ℂ) =ᵐ[qMeasure ι₂] fun _ => 1 := by
          have h0 : (0 : lp (fun _ : ι₂ => ℂ) 2) = ofFinsuppLp (0 : ι₂ →₀ ℂ) := by
            ext j; simp [ofFinsuppLp_apply]
          rw [h0, wickExp_ofFinsuppLp]
          filter_upwards [wickExpFin_coeFn (0 : ι₂ →₀ ℂ)] with q₂ hq₂
          rw [hq₂]; simp [wickExpFinFun]
        have hmp2 : MeasurePreserving (fun q : QSpace (ι₁ ⊕ ι₂) => fun j : ι₂ => q (Sum.inr j))
            (qMeasure (ι₁ ⊕ ι₂)) (qMeasure ι₂) :=
          (MeasureTheory.measurePreserving_snd (μ := qMeasure ι₁) (ν := qMeasure ι₂)).comp
            (measurePreserving_qSpaceSumEquiv ι₁ ι₂)
        apply Lp.ext
        filter_upwards [wickExp_lpSum_coeFn (b₁.repr h) (0 : lp (fun _ : ι₂ => ℂ) 2),
          qPullback_coeFn (ι₂ := ι₂) (wickExp (b₁.repr h)),
          hmp2.quasiMeasurePreserving.ae hwick0] with q h1 h2 h3
        rw [h1, h2, h3, mul_one]
      · simp [map_zero]
      · intro a c _ _ ha hc; rw [map_add, map_add, ha, hc]
      · intro r a _ ha; rw [map_smul, map_smul, ha]
    have hpull_eq : wisEquiv J b hb (P ⟨⟨ψ₁, hφ₁⟩⟩).val.1 = qPullback (ι₂ := ι₂) φ₁ := by
      have h := congrArg (fun M => M ⟨⟨ψ₁, hφ₁⟩⟩) hL_eq
      change wisEquiv J b hb (P ⟨⟨ψ₁, hφ₁⟩⟩).val.1 = qPullback (ι₂ := ι₂) (wisEquiv J₁ b₁ hb₁ ψ₁) at h
      rwa [(wisEquiv J₁ b₁ hb₁).apply_symm_apply] at h
    have hsymm : (wisEquiv J b hb).symm (qPullback (ι₂ := ι₂) φ₁) = (P ⟨⟨ψ₁, hφ₁⟩⟩).val.1 := by
      rw [← hpull_eq, (wisEquiv J b hb).symm_apply_apply]
    have hmem : (wisEquiv J b hb).symm (qPullback (ι₂ := ι₂) φ₁) ∈ q.domain := by
      rw [hsymm]; exact (P ⟨⟨ψ₁, hφ₁⟩⟩).val.2
    unfold dGammaQExt
    rw [dite_eq_left hmem, dite_eq_left hφ₁]
    have hval : q.eval ⟨(wisEquiv J b hb).symm (qPullback (ι₂ := ι₂) φ₁), hmem⟩ = q₁.eval ⟨ψ₁, hφ₁⟩ := by
      have h1' : q.eval ⟨(wisEquiv J b hb).symm (qPullback (ι₂ := ι₂) φ₁), hmem⟩ =
          q.eval (P ⟨⟨ψ₁, hφ₁⟩⟩).val := congrArg q.eval (Subtype.ext hsymm)
      have hnormP : ‖P ⟨⟨ψ₁, hφ₁⟩⟩‖ ^ 2 = ‖(⟨⟨ψ₁, hφ₁⟩⟩ : SemiboundedForm.FormSpace q₁ 1 hγ₁)‖ ^ 2 := by
        rw [P.norm_map]
      rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq, one_mul, one_mul] at hnormP
      have hnorm_v : ‖(P ⟨⟨ψ₁, hφ₁⟩⟩).val.1‖ = ‖ψ₁‖ := by
        rw [← hsymm, (wisEquiv J b hb).symm.norm_map, norm_qPullback,
          ← (wisEquiv J₁ b₁ hb₁).symm.norm_map φ₁]
      rw [hnorm_v] at hnormP
      linarith
    rw [hval]
  · unfold dGammaQExt
    rw [dite_eq_right hφ₁]
    exact le_top

/-- **Compressed vacuum-pullback bound for `dΓ(T) ⊗ 1_K` on `Ψ₁ ⊗ Ω₂`** for an arbitrary
complete complex Hilbert space `K`. -/
theorem dGammaTensorForm_pullback_le
    {H₁ H₂ ℌ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J₁ : Conjugation H₁) (b₁ : HilbertBasis ι₁ ℂ H₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation H₂) (b₂ : HilbertBasis ι₂ ℂ H₂) (hb₂ : ∀ j, J₂.toEquiv (b₂ j) = b₂ j)
    (J : Conjugation ℌ) (b : HilbertBasis (ι₁ ⊕ ι₂) ℂ ℌ) (hb : ∀ x, J.toEquiv (b x) = b x)
    (E : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] ℌ)
    (hE_inl : ∀ i : ι₁, b (Sum.inl i) = E (WithLp.toLp 2 (b₁ i, 0)))
    (hE_inr : ∀ j : ι₂, b (Sum.inr j) = E (WithLp.toLp 2 (0, b₂ j)))
    (T₁ : H₁ →L[ℂ] H₁) (hT₁_sa : IsSelfAdjoint T₁)
    (hT₁0 : (SelfAdjointOperator.ofCLM T₁ hT₁_sa).toPMap.IsSemiboundedBelow 0)
    (T : ℌ →L[ℂ] ℌ) (hT_sa : IsSelfAdjoint T)
    (hT0 : (SelfAdjointOperator.ofCLM T hT_sa).toPMap.IsSemiboundedBelow 0)
    (hTcomp : ∀ x₁ y₁ : H₁,
      ⟪x₁, T₁ y₁⟫_ℂ = ⟪E (WithLp.toLp 2 (x₁, 0)), T (E (WithLp.toLp 2 (y₁, 0)))⟫_ℂ)
    (Ψ₁ : Lp K 2 (qMeasure ι₁)) :
    dGammaTensorForm J b hb (SelfAdjointOperator.ofCLM T hT_sa) hT0 (qPullback (ι₂ := ι₂) Ψ₁) ≤
      dGammaTensorForm J₁ b₁ hb₁ (SelfAdjointOperator.ofCLM T₁ hT₁_sa) hT₁0 Ψ₁ := by
  unfold dGammaTensorForm
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [compLp_qPullback]
  exact dGammaQExt_pullback_le J₁ b₁ hb₁ J₂ b₂ hb₂ J b hb E hE_inl hE_inr
    T₁ hT₁_sa hT₁0 T hT_sa hT0 hTcomp _

/-- Push forward a Hilbert basis `b₁ : HilbertBasis ι₁ ℂ H₁` along a unitary `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def hilbertBasisMap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) : HilbertBasis ι₁ ℂ H₂ :=
  ⟨U.symm.trans b₁.repr⟩

@[simp]
lemma hilbertBasisMap_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) (i : ι₁) :
    hilbertBasisMap b₁ U i = U (b₁ i) := by
  classical
  rfl

/-- Pushing forward a `J₁`-real basis `b₁` along a `J`-intertwining unitary `U : H₁ ≃ₗᵢ[ℂ] H₂`
preserves `qField` identically on the same `QSpace ι₁`. -/
lemma qField_map_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (U : H₁ ≃ₗᵢ[ℂ] H₂) (h : H₁) :
    qField (hilbertBasisMap b₁ U) (U h) = qField b₁ h := by
  unfold qField
  congr 1
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    hilbertBasisMap_apply, LinearIsometryEquiv.inner_map_map]

/-- Pushing forward a `J₁`-real basis `b₁` along a `J`-intertwining unitary `U : H₁ ≃ₗᵢ[ℂ] H₂`
preserves `dGammaTensorForm` identically on the same `Lp K 2 (qMeasure ι₁)`. -/
lemma dGammaTensorForm_map_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J₁ : Conjugation H₁) (b₁ : HilbertBasis ι₁ ℂ H₁) (hb₁ : ∀ i, J₁.toEquiv (b₁ i) = b₁ i)
    (J₂ : Conjugation H₂) (U : H₁ ≃ₗᵢ[ℂ] H₂) (hJU : ∀ x, J₂.toEquiv (U x) = U (J₁.toEquiv x))
    (T : SelfAdjointOperator H₁) (hT0 : T.toPMap.IsSemiboundedBelow 0)
    (hUT0 : (SelfAdjointOperator.conjUnitary U T).toPMap.IsSemiboundedBelow 0)
    (Ψ : Lp K 2 (qMeasure ι₁)) :
    dGammaTensorForm J₂ (hilbertBasisMap b₁ U) (fun i => by rw [hilbertBasisMap_apply, hJU, hb₁ i])
        (SelfAdjointOperator.conjUnitary U T) hUT0 Ψ =
      dGammaTensorForm J₁ b₁ hb₁ T hT0 Ψ := by
  have hb₂ : ∀ i, J₂.toEquiv (hilbertBasisMap b₁ U i) = hilbertBasisMap b₁ U i := fun i => by
    rw [hilbertBasisMap_apply, hJU, hb₁ i]
  have hV_id : ((wisEquiv J₁ b₁ hb₁).symm.trans
      ((secondQuantUnitary U).trans (wisEquiv J₂ (hilbertBasisMap b₁ U) hb₂))) =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (qMeasure ι₁)) := by
    refine LinearIsometryEquiv.ext fun f => ?_
    have hclm : (wisEquiv J₂ (hilbertBasisMap b₁ U) hb₂).toLinearIsometry.toContinuousLinearMap.comp
          (secondQuantUnitary U).toLinearIsometry.toContinuousLinearMap =
        (wisEquiv J₁ b₁ hb₁).toLinearIsometry.toContinuousLinearMap := by
      refine ext_expVec fun h => ?_
      change wisEquiv J₂ (hilbertBasisMap b₁ U) hb₂ (secondQuantUnitary U (expVec h)) =
        wisEquiv J₁ b₁ hb₁ (expVec h)
      rw [expVec_apply_secondQuantUnitary, wisEquiv_expVec, wisEquiv_expVec]
      congr 1
      ext i
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        hilbertBasisMap_apply, LinearIsometryEquiv.inner_map_map]
    have h1 := congrArg (fun M => M ((wisEquiv J₁ b₁ hb₁).symm f)) hclm
    change wisEquiv J₂ (hilbertBasisMap b₁ U) hb₂ (secondQuantUnitary U ((wisEquiv J₁ b₁ hb₁).symm f)) = f
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] using h1
  have hL_id : lpTensorUnitary (K := K) ((wisEquiv J₁ b₁ hb₁).symm.trans
      ((secondQuantUnitary U).trans (wisEquiv J₂ (hilbertBasisMap b₁ U) hb₂))) Ψ = Ψ := by
    rw [hV_id]
    have hEq := Continuous.ext_on (dense_range_hilbertTensorToLpAlg (μ := qMeasure ι₁) (E := K))
      (lpTensorUnitary (K := K) (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (qMeasure ι₁)))).continuous
      continuous_id (by
        rintro _ ⟨t, rfl⟩
        induction t using TensorProduct.inductionOn with
        | tmul φ v =>
          change lpTensorUnitary (K := K) (LinearIsometryEquiv.refl ℂ _) (prodState φ v) = prodState φ v
          rw [lpTensorUnitary_prodState]; rfl
        | add a b ha hb =>
          change lpTensorUnitary (K := K) (LinearIsometryEquiv.refl ℂ _) (hilbertTensorToLpAlg (a + b)) =
            hilbertTensorToLpAlg (a + b)
          dsimp only [id_eq] at ha hb
          rw [map_add, map_add, ha, hb])
    exact congrFun hEq Ψ
  have h := dGammaTensorForm_conjUnitary (K := K) J₁ b₁ hb₁ J₂ (hilbertBasisMap b₁ U) hb₂ U T hT0 hUT0 Ψ
  dsimp only at h
  rwa [hL_id] at h

end QSpaceSplit

/-! ### Section 4: Basis Invariance of Q-Space Field Laws and Vector-Valued Form Integrals -/

section BasisInvariance

variable {ι₁ ι₂ ℌ : Type*}
  [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

private lemma aestronglyMeasurable_finSum_qField_re {ι B : Type*}
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (b : HilbertBasis ι ℂ ℌ) {k : ℕ} (h : Fin k → ℌ) (w : Fin k → B) :
    AEStronglyMeasurable
      (fun q : QSpace ι => ∑ j : Fin k, ((qField b (h j) : QSpace ι → ℂ) q).re • w j)
      (qMeasure ι) :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
    (Complex.continuous_re.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (qField b (h j)))).smul aestronglyMeasurable_const

private lemma aestronglyMeasurable_of_tendstoInMeasure_finSum {ι B : Type*}
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (b : HilbertBasis ι ℂ ℌ) (X : QSpace ι → B)
    (m : ℕ → ℕ) (h : ∀ n, Fin (m n) → ℌ) (w : ∀ n, Fin (m n) → B)
    (hX_lim : TendstoInMeasure (qMeasure ι)
      (fun n q => ∑ j : Fin (m n), ((qField b (h n j) : QSpace ι → ℂ) q).re • w n j)
      atTop X) :
    AEStronglyMeasurable X (qMeasure ι) := by
  obtain ⟨ns, _, hns⟩ := hX_lim.exists_seq_tendsto_ae
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => aestronglyMeasurable_finSum_qField_re b (h (ns k)) (w (ns k))) hns

private lemma charFunDual_map_qField_re_withDensity {ι : Type*}
    (J : Conjugation ℌ) (b : HilbertBasis ι ℂ ℌ) (hb : ∀ i, J.toEquiv (b i) = b i)
    (g : Lp ℂ 2 (qMeasure ι)) {m : ℕ} (h : Fin m → ℌ) (hh : ∀ j, J.IsReal (h j))
    (L : StrongDual ℝ (Fin m → ℝ)) :
    let μ : Measure (QSpace ι) :=
      (qMeasure ι).withDensity (fun q => ENNReal.ofReal (‖(g : QSpace ι → ℂ) q‖ ^ 2))
    let Φ : QSpace ι → (Fin m → ℝ) := fun q j => ((qField b (h j) : QSpace ι → ℂ) q).re
    let hL : ℌ := ∑ j : Fin m, (L (Pi.single j 1) : ℂ) • h j
    charFunDual (μ.map Φ) L =
      ⟪(wisEquiv J b hb).symm g, expField 1 hL ((wisEquiv J b hb).symm g)⟫_ℂ := by
  intro μ Φ hL
  let t : Fin m → ℝ := fun j => L (Pi.single j 1)
  have hL_eval : ∀ y : Fin m → ℝ, L y = ∑ j : Fin m, t j * y j := fun y => by
    have hy : y = ∑ j : Fin m, y j • Pi.single j (1 : ℝ) := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hhL : J.IsReal hL := by
    change J.toEquiv hL = hL
    dsimp only [hL]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, Complex.conj_ofReal, hh j]
  have hg_int : Integrable (fun q => ‖(g : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hΦm : AEMeasurable Φ μ :=
    (AEMeasurable.of_eval fun j =>
      (Complex.continuous_re.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (qField b (h j)))).aemeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmeas_c : AEStronglyMeasurable
      (fun y : Fin m → ℝ => Complex.exp ((L y : ℂ) * Complex.I)) (μ.map Φ) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
  rw [charFunDual_apply, integral_map hΦm hmeas_c]
  dsimp only [μ]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hg_int.aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hqF_sum : (qField b hL : QSpace ι → ℂ) =ᵐ[qMeasure ι]
      fun q => ∑ j : Fin m, (t j : ℂ) * (qField b (h j) : QSpace ι → ℂ) q := by
    have hlin : qField b hL = ∑ j : Fin m, (t j : ℂ) • qField b (h j) := by
      dsimp only [hL, t, qField]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]
    rw [hlin]
    have hsum_ae : ∀ s : Finset (Fin m),
        ((∑ j ∈ s, (t j : ℂ) • qField b (h j) : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) =ᵐ[qMeasure ι]
          fun q => ∑ j ∈ s, (t j : ℂ) * (qField b (h j) : QSpace ι → ℂ) q := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact (Lp.coeFn_zero ℂ 2 (qMeasure ι)).trans (ae_of_all _ fun _ => rfl)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add ((t a : ℂ) • qField b (h a)) (∑ j ∈ s, (t j : ℂ) • qField b (h j)),
          Lp.coeFn_smul (t a : ℂ) (qField b (h a)), ih] with q h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
    exact hsum_ae Finset.univ
  have him_all : ∀ᵐ q ∂qMeasure ι, ∀ j : Fin m, ((qField b (h j) : QSpace ι → ℂ) q).im = 0 :=
    ae_all_iff.2 fun j => qField_real_im_zero hb (hh j)
  have hexp_ae := wisEquiv_expField_real_coeFn J b hb 1 hhL ((wisEquiv J b hb).symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at hexp_ae
  have hinner_eq : ⟪(wisEquiv J b hb).symm g, expField 1 hL ((wisEquiv J b hb).symm g)⟫_ℂ =
      ⟪g, wisEquiv J b hb (expField 1 hL ((wisEquiv J b hb).symm g))⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (wisEquiv J b hb), LinearIsometryEquiv.apply_symm_apply]
  rw [hinner_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hqF_sum, him_all, hexp_ae] with q hsum him hexp
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, hexp, RCLike.inner_apply,
    show starRingEnd ℂ ((g : QSpace ι → ℂ) q) = conj ((g : QSpace ι → ℂ) q) from rfl]
  have hL_eq : ((L (Φ q) : ℂ) * Complex.I) = Complex.I * ((1 : ℝ) : ℂ) * (qField b hL : QSpace ι → ℂ) q := by
    rw [hsum, hL_eval, Complex.ofReal_sum]
    have hterms : (∑ j : Fin m, ((t j * Φ q j : ℝ) : ℂ)) =
        ∑ j : Fin m, (t j : ℂ) * (qField b (h j) : QSpace ι → ℂ) q := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul]
      congr 1
      dsimp only [Φ]
      exact Complex.ext (by simp) (by simp [him j])
    rw [hterms, Complex.ofReal_one]; ring
  rw [hL_eq]
  have hnormsq : ((‖(g : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) =
      conj ((g : QSpace ι → ℂ) q) * (g : QSpace ι → ℂ) q := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnormsq]; ring

private lemma integral_map_qField_re_withDensity {ι B : Type*}
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (b : HilbertBasis ι ℂ ℌ) (g : Lp ℂ 2 (qMeasure ι))
    {k : ℕ} (h : Fin k → ℌ) (w : Fin k → B)
    {φ : B → ℝ} (hφ_cont : Continuous φ) :
    let μ : Measure (QSpace ι) :=
      (qMeasure ι).withDensity (fun q => ENNReal.ofReal (‖(g : QSpace ι → ℂ) q‖ ^ 2))
    let Φ : QSpace ι → (Fin k → ℝ) := fun q j => ((qField b (h j) : QSpace ι → ℂ) q).re
    let L : (Fin k → ℝ) → B := fun y => ∑ j : Fin k, y j • w j
    ∫ y, φ (L y) ∂(μ.map Φ) =
      ∫ q, φ (L (Φ q)) * ‖(g : QSpace ι → ℂ) q‖ ^ 2 ∂qMeasure ι := by
  intro μ Φ L
  have hL_cont : Continuous L :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hg_int : Integrable (fun q => ‖(g : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hΦm : AEMeasurable Φ μ :=
    (AEMeasurable.of_eval fun j =>
      (Complex.continuous_re.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (qField b (h j)))).aemeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmap := integral_map hΦm (hφ_cont.comp hL_cont).aestronglyMeasurable
  change ∫ y, φ (L y) ∂(μ.map Φ) = ∫ q, φ (L (Φ q)) ∂μ at hmap
  rw [hmap]
  dsimp only [μ]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hg_int.aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

private lemma integral_bddCont_inner_polarize {ι B : Type*}
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (X : QSpace ι → B) (hX : AEStronglyMeasurable X (qMeasure ι))
    {φ : B → ℂ} (hφ_cont : Continuous φ) {M : ℝ} (hφ_bdd : ∀ x, ‖φ x‖ ≤ M)
    (u v : Lp ℂ 2 (qMeasure ι)) :
    ∫ q, φ (X q) * (conj ((u : QSpace ι → ℂ) q) * (v : QSpace ι → ℂ) q) ∂qMeasure ι =
      (1 / 4 : ℂ) *
        ((∫ q, φ (X q) * ((‖((u + v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι -
          ∫ q, φ (X q) * ((‖((u - v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι) -
        Complex.I *
          (∫ q, φ (X q) * ((‖((u + Complex.I • v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι -
           ∫ q, φ (X q) * ((‖((u - Complex.I • v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι)) := by
  have hpol : ∀ a b : ℂ,
      conj a * b = (1 / 4 : ℂ) *
        ((((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * (((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) - ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ))) := fun a b => by
    have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, hns, hns, hns]
    simp only [map_add, map_sub, map_mul, Complex.conj_I]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 2 : ℂ) * (conj a * b - conj b * a)) * hI2
  have hint : ∀ w : Lp ℂ 2 (qMeasure ι),
      Integrable (fun q => φ (X q) * ((‖(w : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ)) (qMeasure ι) := fun w => by
    have hdom := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)).const_mul M
    have hmeas : AEStronglyMeasurable (fun q => φ (X q) * ((‖(w : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ)) (qMeasure ι) := by
      have hsq : AEStronglyMeasurable (fun q => ‖(w : QSpace ι → ℂ) q‖ ^ 2) (qMeasure ι) :=
        (Lp.aestronglyMeasurable w).norm.pow 2
      exact (hφ_cont.comp_aestronglyMeasurable hX).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hsq)
    refine hdom.mono' hmeas (ae_of_all _ fun q => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hφ_bdd _) (sq_nonneg _)
  have hs1 : Integrable (fun q =>
      φ (X q) * ((‖((u + v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) -
      φ (X q) * ((‖((u - v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ)) (qMeasure ι) :=
    (hint (u + v)).sub (hint (u - v))
  have hs2 : Integrable (fun q =>
      Complex.I * (φ (X q) * ((‖((u + Complex.I • v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ) -
        φ (X q) * ((‖((u - Complex.I • v : Lp ℂ 2 (qMeasure ι)) : QSpace ι → ℂ) q‖ ^ 2 : ℝ) : ℂ))) (qMeasure ι) :=
    ((hint (u + Complex.I • v)).sub (hint (u - Complex.I • v))).const_mul Complex.I
  rw [← integral_sub (hint (u + v)) (hint (u - v)),
    ← integral_sub (hint (u + Complex.I • v)) (hint (u - Complex.I • v)),
    ← integral_const_mul Complex.I,
    ← integral_sub hs1 hs2,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub u v,
    Lp.coeFn_add u (Complex.I • v), Lp.coeFn_sub u (Complex.I • v),
    Lp.coeFn_smul Complex.I v] with q h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, Pi.add_apply, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, h5, Pi.smul_apply, smul_eq_mul,
    hpol ((u : QSpace ι → ℂ) q) ((v : QSpace ι → ℂ) q)]
  ring

/-- **Finite-dimensional pushforward invariance under `wisChangeBasis`**:
for any two `J`-real Hilbert bases `b₁, b₂` of `(ℌ, J)`, any `f : Lp ℂ 2 (qMeasure ι₁)`, and
any finite tuple `h : Fin m → ℌ` of `J`-real vectors, the weighted pushforward of `|f|² dμ₁`
along `q ↦ (Re φ_{b₁}(h_j)(q))_j` equals the weighted pushforward of `|V f|² dμ₂` along
`q' ↦ (Re φ_{b₂}(h_j)(q'))_j`, where `V := wisChangeBasis J b₁ hb₁ b₂ hb₂`. -/
theorem wisChangeBasis_pushforward_fin_eq
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (f : Lp ℂ 2 (qMeasure ι₁)) {m : ℕ} (h : Fin m → ℌ) (hh : ∀ j, J.IsReal (h j)) :
    let V := wisChangeBasis J b₁ hb₁ b₂ hb₂
    let μ₁ : Measure (QSpace ι₁) :=
      (qMeasure ι₁).withDensity (fun q => ENNReal.ofReal (‖(f : QSpace ι₁ → ℂ) q‖ ^ 2))
    let μ₂ : Measure (QSpace ι₂) :=
      (qMeasure ι₂).withDensity (fun q' => ENNReal.ofReal (‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2))
    μ₁.map (fun q (j : Fin m) => ((qField b₁ (h j) : QSpace ι₁ → ℂ) q).re) =
      μ₂.map (fun q' (j : Fin m) => ((qField b₂ (h j) : QSpace ι₂ → ℂ) q').re) := by
  intro V μ₁ μ₂
  have hf_int : Integrable (fun q => ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hVf_int : Integrable (fun q' => ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V f))).1 (Lp.memLp (V f))
  have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hf_int.2
  have _ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hVf_int.2
  let Φ₁ : QSpace ι₁ → (Fin m → ℝ) := fun q j => ((qField b₁ (h j) : QSpace ι₁ → ℂ) q).re
  let Φ₂ : QSpace ι₂ → (Fin m → ℝ) := fun q' j => ((qField b₂ (h j) : QSpace ι₂ → ℂ) q').re
  have hΦ₁_meas : AEMeasurable Φ₁ μ₁ := by
    have h1 : AEMeasurable Φ₁ (qMeasure ι₁) := AEMeasurable.of_eval fun j =>
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b₁ (h j)))).aemeasurable
    exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
  have hΦ₂_meas : AEMeasurable Φ₂ μ₂ := by
    have h2 : AEMeasurable Φ₂ (qMeasure ι₂) := AEMeasurable.of_eval fun j =>
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (qField b₂ (h j)))).aemeasurable
    exact h2.mono_ac (withDensity_absolutelyContinuous _ _)
  have _ : IsFiniteMeasure (μ₁.map Φ₁) := Measure.isFiniteMeasure_map _ _
  have _ : IsFiniteMeasure (μ₂.map Φ₂) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  dsimp only [μ₁, μ₂]
  rw [charFunDual_map_qField_re_withDensity J b₁ hb₁ f h hh L,
    charFunDual_map_qField_re_withDensity J b₂ hb₂ (V f) h hh L]
  have hsymm : (wisEquiv J b₂ hb₂).symm (V f) = (wisEquiv J b₁ hb₁).symm f := by
    simp [V, wisChangeBasis]
  rw [hsymm]

/-- **Basis invariance for bounded continuous functionals of `L²`-approximable `J`-real Banach-valued
fields**: if `X₁ : QSpace ι₁ → B` and `X₂ : QSpace ι₂ → B` are limits in measure of finite-rank
`J`-real linear combinations `∑ j, (Re φ_{b_k}(h n j)) • w n j`, then for every bounded continuous
`φ : B → ℝ` and `f : Lp ℂ 2 (qMeasure ι₁)`,
`∫ q, φ (X₁ q) * ‖f q‖² dμ₁ = ∫ q', φ (X₂ q') * ‖(V f) q'‖² dμ₂`. -/
theorem wisChangeBasis_integral_bddCont_eq
    {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (X₁ : QSpace ι₁ → B) (X₂ : QSpace ι₂ → B)
    (m : ℕ → ℕ) (h : ∀ n, Fin (m n) → ℌ) (hh : ∀ n j, J.IsReal (h n j))
    (w : ∀ n, Fin (m n) → B)
    (hX₁_lim : TendstoInMeasure (qMeasure ι₁)
      (fun n q => ∑ j : Fin (m n), ((qField b₁ (h n j) : QSpace ι₁ → ℂ) q).re • w n j)
      atTop X₁)
    (hX₂_lim : TendstoInMeasure (qMeasure ι₂)
      (fun n q' => ∑ j : Fin (m n), ((qField b₂ (h n j) : QSpace ι₂ → ℂ) q').re • w n j)
      atTop X₂)
    (f : Lp ℂ 2 (qMeasure ι₁))
    {φ : B → ℝ} (hφ_cont : Continuous φ) {M : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ M) :
    ∫ q, φ (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2 ∂qMeasure ι₁ =
      ∫ q', φ (X₂ q') * ‖(wisChangeBasis J b₁ hb₁ b₂ hb₂ f : QSpace ι₂ → ℂ) q'‖ ^ 2 ∂qMeasure ι₂ := by
  set V := wisChangeBasis J b₁ hb₁ b₂ hb₂
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hφ_bdd 0)
  let X₁n : ℕ → QSpace ι₁ → B := fun n q =>
    ∑ j : Fin (m n), ((qField b₁ (h n j) : QSpace ι₁ → ℂ) q).re • w n j
  let X₂n : ℕ → QSpace ι₂ → B := fun n q' =>
    ∑ j : Fin (m n), ((qField b₂ (h n j) : QSpace ι₂ → ℂ) q').re • w n j
  -- Exact equality at every finite rank `n`.
  have hfin_eq : ∀ n : ℕ,
      ∫ q, φ (X₁n n q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2 ∂qMeasure ι₁ =
        ∫ q', φ (X₂n n q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2 ∂qMeasure ι₂ := fun n => by
    let L : (Fin (m n) → ℝ) → B := fun y => ∑ j : Fin (m n), y j • w n j
    have hpush := wisChangeBasis_pushforward_fin_eq J b₁ hb₁ b₂ hb₂ f (h n) (hh n)
    dsimp only at hpush
    have h1 := integral_map_qField_re_withDensity b₁ f (h n) (w n) hφ_cont
    have h2 := integral_map_qField_re_withDensity b₂ (V f) (h n) (w n) hφ_cont
    dsimp only at h1 h2
    dsimp only [X₁n, X₂n]
    rw [← h1, ← h2]
    exact congrArg (fun ν => ∫ y, φ (L y) ∂ν) hpush
  -- Extract a common subsequence converging a.e. on both `QSpace ι₁` and `QSpace ι₂`.
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := hX₁_lim.exists_seq_tendsto_ae
  have hX₂_sub : TendstoInMeasure (qMeasure ι₂) (fun k => X₂n (ns₁ k)) atTop X₂ :=
    hX₂_lim.comp hns₁_mono.tendsto_atTop
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := hX₂_sub.exists_seq_tendsto_ae
  let ns : ℕ → ℕ := ns₁ ∘ ns₂
  have h1_ae : ∀ᵐ q ∂qMeasure ι₁, Tendsto (fun k => X₁n (ns k) q) atTop (𝓝 (X₁ q)) := by
    filter_upwards [hns₁_ae] with q hq
    exact hq.comp hns₂_mono.tendsto_atTop
  have h2_ae : ∀ᵐ q' ∂qMeasure ι₂, Tendsto (fun k => X₂n (ns k) q') atTop (𝓝 (X₂ q')) := hns₂_ae
  -- Pass to the limit on both sides by Dominated Convergence.
  have hdom₁ : Integrable (fun q => M * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).const_mul M
  have hdom₂ : Integrable (fun q' => M * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V f))).1 (Lp.memLp (V f))).const_mul M
  have haesm₁ : ∀ k, AEStronglyMeasurable (fun q => φ (X₁n (ns k) q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) := fun k => by
    have hsq : AEStronglyMeasurable (fun q => ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) :=
      (Lp.aestronglyMeasurable f).norm.pow 2
    exact (hφ_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_finSum_qField_re b₁ (h (ns k)) (w (ns k)))).mul hsq
  have haesm₂ : ∀ k, AEStronglyMeasurable (fun q' => φ (X₂n (ns k) q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) := fun k => by
    have hsq : AEStronglyMeasurable (fun q' => ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) :=
      (Lp.aestronglyMeasurable (V f)).norm.pow 2
    exact (hφ_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_finSum_qField_re b₂ (h (ns k)) (w (ns k)))).mul hsq
  have ht₁ : Tendsto (fun k => ∫ q, φ (X₁n (ns k) q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2 ∂qMeasure ι₁)
      atTop (𝓝 (∫ q, φ (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2 ∂qMeasure ι₁)) :=
    tendsto_integral_of_dominated_convergence (fun q => M * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2)
      haesm₁ hdom₁
      (fun k => ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(f : QSpace ι₁ → ℂ) q‖)]
        exact mul_le_mul_of_nonneg_right (hφ_bdd _) (sq_nonneg _))
      (by filter_upwards [h1_ae] with q hq; exact ((hφ_cont.tendsto _).comp hq).mul tendsto_const_nhds)
  have ht₂ : Tendsto (fun k => ∫ q', φ (X₂n (ns k) q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2 ∂qMeasure ι₂)
      atTop (𝓝 (∫ q', φ (X₂ q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2 ∂qMeasure ι₂)) :=
    tendsto_integral_of_dominated_convergence (fun q' => M * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2)
      haesm₂ hdom₂
      (fun k => ae_of_all _ fun q' => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(V f : QSpace ι₂ → ℂ) q'‖)]
        exact mul_le_mul_of_nonneg_right (hφ_bdd _) (sq_nonneg _))
      (by filter_upwards [h2_ae] with q' hq'; exact ((hφ_cont.tendsto _).comp hq').mul tendsto_const_nhds)
  have hfun : (fun k => ∫ q, φ (X₁n (ns k) q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2 ∂qMeasure ι₁) =
      fun k => ∫ q', φ (X₂n (ns k) q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2 ∂qMeasure ι₂ :=
    funext fun k => hfin_eq (ns k)
  rw [hfun] at ht₁
  exact tendsto_nhds_unique ht₁ ht₂

/-- Polarized complex version of `wisChangeBasis_integral_bddCont_eq` for `f, g : Lp ℂ 2` and
bounded continuous `φ : B → ℂ`. -/
theorem wisChangeBasis_integral_bddCont_inner_eq
    {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (X₁ : QSpace ι₁ → B) (X₂ : QSpace ι₂ → B)
    (m : ℕ → ℕ) (h : ∀ n, Fin (m n) → ℌ) (hh : ∀ n j, J.IsReal (h n j))
    (w : ∀ n, Fin (m n) → B)
    (hX₁_lim : TendstoInMeasure (qMeasure ι₁)
      (fun n q => ∑ j : Fin (m n), ((qField b₁ (h n j) : QSpace ι₁ → ℂ) q).re • w n j)
      atTop X₁)
    (hX₂_lim : TendstoInMeasure (qMeasure ι₂)
      (fun n q' => ∑ j : Fin (m n), ((qField b₂ (h n j) : QSpace ι₂ → ℂ) q').re • w n j)
      atTop X₂)
    (f g : Lp ℂ 2 (qMeasure ι₁))
    {φ : B → ℂ} (hφ_cont : Continuous φ) {M : ℝ} (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) :
    ∫ q, φ (X₁ q) * (conj ((f : QSpace ι₁ → ℂ) q) * (g : QSpace ι₁ → ℂ) q) ∂qMeasure ι₁ =
      ∫ q', φ (X₂ q') * (conj ((wisChangeBasis J b₁ hb₁ b₂ hb₂ f : QSpace ι₂ → ℂ) q') *
        (wisChangeBasis J b₁ hb₁ b₂ hb₂ g : QSpace ι₂ → ℂ) q') ∂qMeasure ι₂ := by
  set V := wisChangeBasis J b₁ hb₁ b₂ hb₂
  -- Helper: complex-valued bounded continuous `ψ : B → ℂ` against `‖u‖²`.
  have hdiag : ∀ (u : Lp ℂ 2 (qMeasure ι₁)),
      ∫ q, φ (X₁ q) * ((‖(u : QSpace ι₁ → ℂ) q‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι₁ =
        ∫ q', φ (X₂ q') * ((‖(V u : QSpace ι₂ → ℂ) q'‖ ^ 2 : ℝ) : ℂ) ∂qMeasure ι₂ := fun u => by
    have hre := wisChangeBasis_integral_bddCont_eq J b₁ hb₁ b₂ hb₂ X₁ X₂ m h hh w hX₁_lim hX₂_lim u
      (Complex.continuous_re.comp hφ_cont) (M := M) (fun x => (Complex.abs_re_le_norm (φ x)).trans (hφ_bdd x))
    have him := wisChangeBasis_integral_bddCont_eq J b₁ hb₁ b₂ hb₂ X₁ X₂ m h hh w hX₁_lim hX₂_lim u
      (Complex.continuous_im.comp hφ_cont) (M := M) (fun x => (Complex.abs_im_le_norm (φ x)).trans (hφ_bdd x))
    have hX₁_meas : AEStronglyMeasurable X₁ (qMeasure ι₁) :=
      aestronglyMeasurable_of_tendstoInMeasure_finSum b₁ X₁ m h w hX₁_lim
    have hX₂_meas : AEStronglyMeasurable X₂ (qMeasure ι₂) :=
      aestronglyMeasurable_of_tendstoInMeasure_finSum b₂ X₂ m h w hX₂_lim
    have hint1 : Integrable (fun q => φ (X₁ q) * ((‖(u : QSpace ι₁ → ℂ) q‖ ^ 2 : ℝ) : ℂ)) (qMeasure ι₁) := by
      have hdom := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)).const_mul M
      have hsq : AEStronglyMeasurable (fun q => ‖(u : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) :=
        (Lp.aestronglyMeasurable u).norm.pow 2
      refine hdom.mono' ((hφ_cont.comp_aestronglyMeasurable hX₁_meas).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hsq))
        (ae_of_all _ fun q => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hφ_bdd _) (sq_nonneg _)
    have hint2 : Integrable (fun q' => φ (X₂ q') * ((‖(V u : QSpace ι₂ → ℂ) q'‖ ^ 2 : ℝ) : ℂ)) (qMeasure ι₂) := by
      have hdom := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V u))).1 (Lp.memLp (V u))).const_mul M
      have hsq : AEStronglyMeasurable (fun q' => ‖(V u : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) :=
        (Lp.aestronglyMeasurable (V u)).norm.pow 2
      refine hdom.mono' ((hφ_cont.comp_aestronglyMeasurable hX₂_meas).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hsq))
        (ae_of_all _ fun q' => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hφ_bdd _) (sq_nonneg _)
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm _ hint1, ← ContinuousLinearMap.integral_comp_comm _ hint2]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact hre
    · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm _ hint1, ← ContinuousLinearMap.integral_comp_comm _ hint2]
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
      exact him
  have hX₁_meas : AEStronglyMeasurable X₁ (qMeasure ι₁) :=
    aestronglyMeasurable_of_tendstoInMeasure_finSum b₁ X₁ m h w hX₁_lim
  have hX₂_meas : AEStronglyMeasurable X₂ (qMeasure ι₂) :=
    aestronglyMeasurable_of_tendstoInMeasure_finSum b₂ X₂ m h w hX₂_lim
  rw [integral_bddCont_inner_polarize X₁ hX₁_meas hφ_cont hφ_bdd f g,
    integral_bddCont_inner_polarize X₂ hX₂_meas hφ_cont hφ_bdd (V f) (V g)]
  have h1 := hdiag (f + g)
  have h2 := hdiag (f - g)
  have h3 := hdiag (f + Complex.I • g)
  have h4 := hdiag (f - Complex.I • g)
  simp only [map_add, map_sub, map_smul] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Nonnegative continuous `ℝ≥0∞` version of `wisChangeBasis_integral_bddCont_eq` via Monotone
Convergence. -/
theorem wisChangeBasis_lintegral_ofReal_eq
    {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (X₁ : QSpace ι₁ → B) (X₂ : QSpace ι₂ → B)
    (m : ℕ → ℕ) (h : ∀ n, Fin (m n) → ℌ) (hh : ∀ n j, J.IsReal (h n j))
    (w : ∀ n, Fin (m n) → B)
    (hX₁_lim : TendstoInMeasure (qMeasure ι₁)
      (fun n q => ∑ j : Fin (m n), ((qField b₁ (h n j) : QSpace ι₁ → ℂ) q).re • w n j)
      atTop X₁)
    (hX₂_lim : TendstoInMeasure (qMeasure ι₂)
      (fun n q' => ∑ j : Fin (m n), ((qField b₂ (h n j) : QSpace ι₂ → ℂ) q').re • w n j)
      atTop X₂)
    (f : Lp ℂ 2 (qMeasure ι₁))
    {G : B → ℝ} (hG_cont : Continuous G) (hG_nn : ∀ x, 0 ≤ G x) :
    ∫⁻ q, ENNReal.ofReal (G (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) ∂qMeasure ι₁ =
      ∫⁻ q', ENNReal.ofReal (G (X₂ q') * ‖(wisChangeBasis J b₁ hb₁ b₂ hb₂ f : QSpace ι₂ → ℂ) q'‖ ^ 2)
        ∂qMeasure ι₂ := by
  set V := wisChangeBasis J b₁ hb₁ b₂ hb₂
  have hX₁_meas : AEStronglyMeasurable X₁ (qMeasure ι₁) :=
    aestronglyMeasurable_of_tendstoInMeasure_finSum b₁ X₁ m h w hX₁_lim
  have hX₂_meas : AEStronglyMeasurable X₂ (qMeasure ι₂) :=
    aestronglyMeasurable_of_tendstoInMeasure_finSum b₂ X₂ m h w hX₂_lim
  let Gn : ℕ → B → ℝ := fun n x => min (G x) (n : ℝ)
  have hGn_sup : ∀ x : B, ∀ r : ℝ, 0 ≤ r →
      (⨆ n : ℕ, ENNReal.ofReal (Gn n x * r)) = ENNReal.ofReal (G x * r) := fun x r hr => by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr)
    · obtain ⟨N, hN⟩ := exists_nat_ge (G x)
      refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (Gn n x * r)) N)
      dsimp only [Gn]; rw [min_eq_left hN]
  have hGn_mono : ∀ x : B, ∀ r : ℝ, 0 ≤ r → Monotone (fun n : ℕ => ENNReal.ofReal (Gn n x * r)) :=
    fun x r hr a b hab => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.2 hab)) hr)
  have h1 : ∫⁻ q, ENNReal.ofReal (G (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) ∂qMeasure ι₁ =
      ⨆ n : ℕ, ∫⁻ q, ENNReal.ofReal (Gn n (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) ∂qMeasure ι₁ := by
    have hm1 : ∀ n : ℕ, AEMeasurable (fun q => ENNReal.ofReal (Gn n (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2)) (qMeasure ι₁) := fun n => by
      have hsq : AEStronglyMeasurable (fun q => ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) :=
        (Lp.aestronglyMeasurable f).norm.pow 2
      exact (((hG_cont.min continuous_const).comp_aestronglyMeasurable hX₁_meas).mul hsq).aemeasurable.ennreal_ofReal
    rw [← lintegral_iSup' hm1 (ae_of_all _ fun q => hGn_mono (X₁ q) _ (sq_nonneg _))]
    exact lintegral_congr_ae (ae_of_all _ fun q => (hGn_sup (X₁ q) _ (sq_nonneg _)).symm)
  have h2 : ∫⁻ q', ENNReal.ofReal (G (X₂ q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) ∂qMeasure ι₂ =
      ⨆ n : ℕ, ∫⁻ q', ENNReal.ofReal (Gn n (X₂ q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) ∂qMeasure ι₂ := by
    have hm2 : ∀ n : ℕ, AEMeasurable (fun q' => ENNReal.ofReal (Gn n (X₂ q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2)) (qMeasure ι₂) := fun n => by
      have hsq : AEStronglyMeasurable (fun q' => ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) :=
        (Lp.aestronglyMeasurable (V f)).norm.pow 2
      exact (((hG_cont.min continuous_const).comp_aestronglyMeasurable hX₂_meas).mul hsq).aemeasurable.ennreal_ofReal
    rw [← lintegral_iSup' hm2 (ae_of_all _ fun q' => hGn_mono (X₂ q') _ (sq_nonneg _))]
    exact lintegral_congr_ae (ae_of_all _ fun q' => (hGn_sup (X₂ q') _ (sq_nonneg _)).symm)
  rw [h1, h2]
  refine iSup_congr fun n => ?_
  have hGn_nn : ∀ x, 0 ≤ Gn n x := fun x => le_min (hG_nn x) (Nat.cast_nonneg n)
  have hGn_bdd : ∀ x, |Gn n x| ≤ (n : ℝ) := fun x => by
    rw [abs_of_nonneg (hGn_nn x)]; exact min_le_right _ _
  have hint1 : Integrable (fun q => Gn n (X₁ q) * ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) := by
    have hsq : AEStronglyMeasurable (fun q => ‖(f : QSpace ι₁ → ℂ) q‖ ^ 2) (qMeasure ι₁) :=
      (Lp.aestronglyMeasurable f).norm.pow 2
    refine (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).const_mul (n : ℝ)).mono'
      (((hG_cont.min continuous_const).comp_aestronglyMeasurable hX₁_meas).mul hsq)
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(f : QSpace ι₁ → ℂ) q‖)]
    exact mul_le_mul_of_nonneg_right (hGn_bdd _) (sq_nonneg _)
  have hint2 : Integrable (fun q' => Gn n (X₂ q') * ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) := by
    have hsq : AEStronglyMeasurable (fun q' => ‖(V f : QSpace ι₂ → ℂ) q'‖ ^ 2) (qMeasure ι₂) :=
      (Lp.aestronglyMeasurable (V f)).norm.pow 2
    refine (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V f))).1 (Lp.memLp (V f))).const_mul (n : ℝ)).mono'
      (((hG_cont.min continuous_const).comp_aestronglyMeasurable hX₂_meas).mul hsq)
      (ae_of_all _ fun q' => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(V f : QSpace ι₂ → ℂ) q'‖)]
    exact mul_le_mul_of_nonneg_right (hGn_bdd _) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun q => mul_nonneg (hGn_nn _) (sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun q' => mul_nonneg (hGn_nn _) (sq_nonneg _)),
    wisChangeBasis_integral_bddCont_eq J b₁ hb₁ b₂ hb₂ X₁ X₂ m h hh w hX₁_lim hX₂_lim f
      (hG_cont.min continuous_const) hGn_bdd]

/-- **Hilbert-space Pettis lift for an injective continuous linear map**: if `ι : H →L[ℂ] K` is an
injective continuous linear map between complete complex Hilbert spaces and `Φ : Ω → H` satisfies
`AEStronglyMeasurable (ι ∘ Φ) μ`, then `Φ` is `AEStronglyMeasurable` into `H` (with NO separability
assumption on `K` or `H`). -/
theorem aestronglyMeasurable_lift_of_injective_clm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ι : H →L[ℂ] K) (hι_inj : Function.Injective ι)
    {Φ : Ω → H} (hΦ : AEStronglyMeasurable (fun ω => ι (Φ ω)) μ) :
    AEStronglyMeasurable Φ μ := by
  classical
  -- Step 1: essential separable closed subspace `M_K ⊆ K` containing `ι (Φ ω)` a.e.
  obtain ⟨S, hS_sep, hS_ae⟩ := hΦ.isSeparable_ae_range
  let M_K : Submodule ℂ K := (Submodule.span ℂ S).topologicalClosure
  have hMK_closed : IsClosed (M_K : Set K) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace M_K := hMK_closed.completeSpace_coe
  have hMK_sep : TopologicalSpace.SeparableSpace M_K := by
    have hspan_sep : TopologicalSpace.IsSeparable (Submodule.span ℂ S : Set K) :=
      hS_sep.span
    have hcl_sep : TopologicalSpace.IsSeparable (M_K : Set K) := hspan_sep.closure
    exact hcl_sep.separableSpace
  -- Step 2: closed preimage `H₁ := ι⁻¹(M_K) ⊆ H` is AUTOMATICALLY separable via the adjoint of `ι|_{H₁}`!
  let H₁ : Submodule ℂ H := M_K.comap ι.toLinearMap
  have hH₁_closed : IsClosed (H₁ : Set H) := hMK_closed.preimage ι.continuous
  have _ : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
  let T : H₁ →L[ℂ] M_K :=
    { toLinearMap :=
        { toFun := fun x => ⟨ι x.1, x.2⟩
          map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul ι c x.1) }
      cont := (ι.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hT_inj : Function.Injective T := fun x y hxy =>
    Subtype.ext (hι_inj (congrArg Subtype.val hxy))
  let Tadj : M_K →L[ℂ] H₁ := ContinuousLinearMap.adjoint T
  have hrange_dense : Dense (Set.range Tadj) := by
    have horth : (LinearMap.range Tadj.toLinearMap)ᗮ = ⊥ := by
      ext u
      simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
      constructor
      · intro hu
        have hTu : T u = 0 := by
          apply (inner_self_eq_zero (𝕜 := ℂ)).1
          have h1 := hu (Tadj (T u)) ⟨T u, rfl⟩
          rw [ContinuousLinearMap.adjoint_inner_left] at h1
          exact h1
        exact hT_inj (by rw [hTu, map_zero])
      · rintro rfl _ _; exact inner_zero_right _
    have hcl_top : (LinearMap.range Tadj.toLinearMap).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
    intro u
    have hu : u ∈ (LinearMap.range Tadj.toLinearMap).topologicalClosure := by rw [hcl_top]; trivial
    exact hu
  have hH₁_sep : TopologicalSpace.SeparableSpace H₁ := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M_K
    refine ⟨⟨Tadj '' D, hD_cnt.image Tadj, ?_⟩⟩
    intro u
    have h1 : closure (Set.range Tadj) ⊆ closure (Tadj '' D) := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨v, rfl⟩
      have hv : v ∈ closure D := hD_dense v
      exact image_closure_subset_closure_image Tadj.continuous ⟨v, hv, rfl⟩
    exact h1 (hrange_dense u)
  -- Step 3: countable Hilbert basis of `H₁` + weak measurability of `Φ₁` via dense `range Tadj`!
  let Φ₁ : Ω → H₁ := fun ω => if h : ι (Φ ω) ∈ M_K then ⟨Φ ω, h⟩ else 0
  have hΦ_eq_ae : (fun ω => (Φ₁ ω : H)) =ᵐ[μ] Φ := by
    filter_upwards [hS_ae] with ω hω
    have hmem : ι (Φ ω) ∈ M_K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span hω)
    dsimp only [Φ₁]; rw [dite_eq_left hmem]
  have hweak_range : ∀ v : M_K, AEStronglyMeasurable (fun ω => ⟪Tadj v, Φ₁ ω⟫_ℂ) μ := fun v => by
    have h1 : AEStronglyMeasurable (fun ω => ⟪(v : K), ι (Φ ω)⟫_ℂ) μ :=
      (innerSL ℂ (v : K)).continuous.comp_aestronglyMeasurable hΦ
    refine h1.congr ?_
    filter_upwards [hS_ae] with ω hω
    have hmem : ι (Φ ω) ∈ M_K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span hω)
    dsimp only [Φ₁]; rw [dite_eq_left hmem, ContinuousLinearMap.adjoint_inner_left]; rfl
  have hweak_all : ∀ u : H₁, AEStronglyMeasurable (fun ω => ⟪u, Φ₁ ω⟫_ℂ) μ := fun u => by
    have hmem : u ∈ closure (Set.range Tadj) := hrange_dense u
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨w, hw_range, hw_lim⟩ := hmem
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := fun n ω => ⟪w n, Φ₁ ω⟫_ℂ)
      (fun n => ?_) (ae_of_all _ fun ω => ?_)
    · obtain ⟨v, hv⟩ := hw_range n
      have hfun : (fun ω => ⟪w n, Φ₁ ω⟫_ℂ) = fun ω => ⟪Tadj v, Φ₁ ω⟫_ℂ := funext fun ω => by rw [hv]
      rw [hfun]; exact hweak_range v
    · exact ((continuous_id.inner continuous_const).tendsto u).comp hw_lim
  -- Expand `Φ₁ ω` in a countable Hilbert basis `e : ι_H → H₁` of the separable space `H₁`.
  obtain ⟨ι_H, e, _⟩ := exists_hilbertBasis ℂ H₁
  have hι_cnt : Countable ι_H := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H₁
    have hpick : ∀ i : ι_H, ∃ d ∈ D, dist (e i) d < 1 / 2 := fun i => by
      have hmem : e i ∈ closure D := hD_dense (e i)
      rw [Metric.mem_closure_iff] at hmem
      exact hmem (1 / 2) (by norm_num)
    choose d hdD hd_lt using hpick
    let f : ι_H → D := fun i => ⟨d i, hdD i⟩
    have hf_inj : Function.Injective f := fun i j hij => by
      by_contra hne
      have hd_eq : d i = d j := congrArg Subtype.val hij
      have htri : dist (e i) (e j) < 1 := by
        calc dist (e i) (e j) ≤ dist (e i) (d i) + dist (d i) (e j) := dist_triangle _ _ _
          _ = dist (e i) (d i) + dist (e j) (d j) := by rw [hd_eq, dist_comm (d j) (e j)]
          _ < 1 / 2 + 1 / 2 := add_lt_add (hd_lt i) (hd_lt j)
          _ = 1 := by norm_num
      have hsq : ‖e i - e j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hne,
          map_zero]
        norm_num
      rw [dist_eq_norm] at htri
      nlinarith [norm_nonneg (e i - e j)]
    have _ : Countable D := hD_cnt.to_subtype
    exact hf_inj.countable
  by_cases hne : Nonempty ι_H
  · obtain ⟨f_surj, hf_surj⟩ := exists_surjective_nat ι_H
    let F : ℕ → Finset ι_H := fun n => (Finset.range n).image f_surj
    have hF_mono : Monotone F := fun a b hab => Finset.image_subset_image (Finset.range_mono hab)
    have hF_cover : ∀ i : ι_H, ∃ n : ℕ, i ∈ F n := fun i => by
      obtain ⟨k, rfl⟩ := hf_surj i
      exact ⟨k + 1, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), rfl⟩⟩
    have hF_tend : Tendsto F atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      have hex : ∀ i ∈ s, ∃ n : ℕ, i ∈ F n := fun i _ => hF_cover i
      choose g hg using hex
      refine ⟨s.attach.sup (fun x => g x.1 x.2), fun n hn i hi => ?_⟩
      exact hF_mono (le_trans (Finset.le_sup (f := fun x : s => g x.1 x.2) (Finset.mem_attach s ⟨i, hi⟩)) hn)
        (hg i hi)
    have hconv : ∀ ω : Ω,
        Tendsto (fun n => ∑ i ∈ F n, ⟪e i, Φ₁ ω⟫_ℂ • (e i : H)) atTop (𝓝 (Φ₁ ω : H)) := fun ω => by
      have hhs : HasSum (fun i : ι_H => ⟪e i, Φ₁ ω⟫_ℂ • e i) (Φ₁ ω) := by
        simpa [HilbertBasis.repr_apply_apply] using e.hasSum_repr (Φ₁ ω)
      have ht_F : Tendsto (fun n => ∑ i ∈ F n, ⟪e i, Φ₁ ω⟫_ℂ • e i) atTop (𝓝 (Φ₁ ω)) :=
        hhs.comp hF_tend
      have hsub := (continuous_subtype_val.tendsto (Φ₁ ω)).comp ht_F
      simpa [Function.comp_def, Submodule.coe_sum] using hsub
    have hmeas_Φ₁ : AEStronglyMeasurable (fun ω => (Φ₁ ω : H)) μ :=
      aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun n =>
        Finset.aestronglyMeasurable_fun_sum (F n) fun i _ =>
          (hweak_all (e i)).smul aestronglyMeasurable_const)
        (ae_of_all _ hconv)
    exact hmeas_Φ₁.congr hΦ_eq_ae
  · have hzero : ∀ ω, (Φ₁ ω : H) = 0 := fun ω => by
      have h0 : Φ₁ ω = 0 := by
        have _ : IsEmpty ι_H := not_nonempty_iff.mp hne
        rw [← (e.hasSum_repr (Φ₁ ω)).tsum_eq]
        exact tsum_empty
      rw [h0]; rfl
    have hmeas_Φ₁ : AEStronglyMeasurable (fun ω => (Φ₁ ω : H)) μ := by
      simp_rw [hzero]; exact aestronglyMeasurable_const
    exact hmeas_Φ₁.congr hΦ_eq_ae

private lemma continuous_integral_cutoff_form {ι B H : Type*}
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : QSpace ι → B) (hX : AEStronglyMeasurable X (qMeasure ι))
    (s : B → H → H → ℂ)
    (hs_add_left : ∀ A u₁ u₂ v, s A (u₁ + u₂) v = s A u₁ v + s A u₂ v)
    (hs_add_right : ∀ A u v₁ v₂, s A u (v₁ + v₂) = s A u v₁ + s A u v₂)
    (hs_nn : ∀ A u, 0 ≤ (s A u u).re)
    (hs_cs : ∀ A u v, ‖s A u v‖ ^ 2 ≤ (s A u u).re * (s A v v).re)
    (hs_joint_cont : Continuous (fun p : B × H => (s p.1 p.2 p.2).re))
    (χR : B → ℝ) (hχ_cont : Continuous χR) (hχ_nn : ∀ A, 0 ≤ χR A)
    {M : ℝ} (hM : 0 ≤ M) (hχs_bdd : ∀ A u, χR A * (s A u u).re ≤ M * ‖u‖ ^ 2) :
    Continuous (fun Ψ : Lp H 2 (qMeasure ι) =>
      ∫ q, χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re ∂qMeasure ι) := by
  have hint : ∀ Ψ : Lp H 2 (qMeasure ι),
      Integrable (fun q => χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re) (qMeasure ι) := fun Ψ => by
    have hdom := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ)).1 (Lp.memLp Ψ)).const_mul M
    refine hdom.mono' ((hχ_cont.comp_aestronglyMeasurable hX).mul
      (hs_joint_cont.comp_aestronglyMeasurable (hX.prodMk (Lp.aestronglyMeasurable Ψ))))
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_nn _) (hs_nn _ _))]
    exact hχs_bdd _ _
  rw [Metric.continuous_iff]
  intro Ψ₀ ε hε
  set δ : ℝ := min 1 (ε / (2 * (M + 1) * (2 * ‖Ψ₀‖ + 1) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun Ψ hΨ => ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint Ψ) (hint Ψ₀)]
  have hdiff_pt : ∀ᵐ q ∂qMeasure ι,
      |χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re -
        χR (X q) * (s (X q) ((Ψ₀ : QSpace ι → H) q) ((Ψ₀ : QSpace ι → H) q)).re| ≤
        M * ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
          (‖(Ψ : QSpace ι → H) q‖ + ‖(Ψ₀ : QSpace ι → H) q‖) := by
    filter_upwards [Lp.coeFn_sub Ψ Ψ₀] with q hq
    rw [hq, Pi.sub_apply]
    set A := X q; set u := (Ψ : QSpace ι → H) q; set u₀ := (Ψ₀ : QSpace ι → H) q
    have hdecomp : s A u u - s A u₀ u₀ = s A (u - u₀) u + s A u₀ (u - u₀) := by
      have hu : u - u₀ + u₀ = u := by abel
      have h1 : s A u u = s A (u - u₀) u + s A u₀ u := by
        simpa [hu] using hs_add_left A (u - u₀) u₀ u
      have h2 : s A u₀ u = s A u₀ (u - u₀) + s A u₀ u₀ := by
        simpa [hu] using hs_add_right A u₀ (u - u₀) u₀
      rw [h1, h2]; ring
    have hre_diff : (s A u u).re - (s A u₀ u₀).re = (s A (u - u₀) u).re + (s A u₀ (u - u₀)).re := by
      simpa [Complex.sub_re, Complex.add_re] using congrArg Complex.re hdecomp
    have hcs1 : χR A * |(s A (u - u₀) u).re| ≤ M * ‖u - u₀‖ * ‖u‖ := by
      have hsq : (χR A * |(s A (u - u₀) u).re|) ^ 2 ≤ (M * ‖u - u₀‖ * ‖u‖) ^ 2 := by
        calc (χR A * |(s A (u - u₀) u).re|) ^ 2
            = χR A * χR A * |(s A (u - u₀) u).re| ^ 2 := by ring
          _ ≤ χR A * χR A * ‖s A (u - u₀) u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
                (mul_nonneg (hχ_nn A) (hχ_nn A))
          _ ≤ χR A * χR A * ((s A (u - u₀) (u - u₀)).re * (s A u u).re) :=
              mul_le_mul_of_nonneg_left (hs_cs A (u - u₀) u) (mul_nonneg (hχ_nn A) (hχ_nn A))
          _ = (χR A * (s A (u - u₀) (u - u₀)).re) * (χR A * (s A u u).re) := by ring
          _ ≤ (M * ‖u - u₀‖ ^ 2) * (M * ‖u‖ ^ 2) :=
              mul_le_mul (hχs_bdd A (u - u₀)) (hχs_bdd A u) (mul_nonneg (hχ_nn A) (hs_nn A u))
                (by positivity)
          _ = (M * ‖u - u₀‖ * ‖u‖) ^ 2 := by ring
      nlinarith [mul_nonneg (hχ_nn A) (abs_nonneg (s A (u - u₀) u).re),
        mul_nonneg (mul_nonneg hM (norm_nonneg (u - u₀))) (norm_nonneg u)]
    have hcs2 : χR A * |(s A u₀ (u - u₀)).re| ≤ M * ‖u - u₀‖ * ‖u₀‖ := by
      have hsq : (χR A * |(s A u₀ (u - u₀)).re|) ^ 2 ≤ (M * ‖u - u₀‖ * ‖u₀‖) ^ 2 := by
        calc (χR A * |(s A u₀ (u - u₀)).re|) ^ 2
            = χR A * χR A * |(s A u₀ (u - u₀)).re| ^ 2 := by ring
          _ ≤ χR A * χR A * ‖s A u₀ (u - u₀)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
                (mul_nonneg (hχ_nn A) (hχ_nn A))
          _ ≤ χR A * χR A * ((s A u₀ u₀).re * (s A (u - u₀) (u - u₀)).re) :=
              mul_le_mul_of_nonneg_left (hs_cs A u₀ (u - u₀)) (mul_nonneg (hχ_nn A) (hχ_nn A))
          _ = (χR A * (s A u₀ u₀).re) * (χR A * (s A (u - u₀) (u - u₀)).re) := by ring
          _ ≤ (M * ‖u₀‖ ^ 2) * (M * ‖u - u₀‖ ^ 2) :=
              mul_le_mul (hχs_bdd A u₀) (hχs_bdd A (u - u₀)) (mul_nonneg (hχ_nn A) (hs_nn A (u - u₀)))
                (by positivity)
          _ = (M * ‖u - u₀‖ * ‖u₀‖) ^ 2 := by ring
      nlinarith [mul_nonneg (hχ_nn A) (abs_nonneg (s A u₀ (u - u₀)).re),
        mul_nonneg (mul_nonneg hM (norm_nonneg (u - u₀))) (norm_nonneg u₀)]
    calc |χR A * (s A u u).re - χR A * (s A u₀ u₀).re|
        = χR A * |(s A u u).re - (s A u₀ u₀).re| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hχ_nn A)]
      _ = χR A * |(s A (u - u₀) u).re + (s A u₀ (u - u₀)).re| := by rw [hre_diff]
      _ ≤ χR A * (|(s A (u - u₀) u).re| + |(s A u₀ (u - u₀)).re|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (hχ_nn A)
      _ = χR A * |(s A (u - u₀) u).re| + χR A * |(s A u₀ (u - u₀)).re| := mul_add _ _ _
      _ ≤ M * ‖u - u₀‖ * ‖u‖ + M * ‖u - u₀‖ * ‖u₀‖ := add_le_add hcs1 hcs2
      _ = M * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) := by ring
  have hcs_lp : ∀ (a b : Lp H 2 (qMeasure ι)),
      ∫ q, ‖(a : QSpace ι → H) q‖ * ‖(b : QSpace ι → H) q‖ ∂qMeasure ι ≤ ‖a‖ * ‖b‖ := fun a b => by
    have hia : MemLp (fun q => ‖(a : QSpace ι → H) q‖) 2 (qMeasure ι) := (Lp.memLp a).norm
    have hib : MemLp (fun q => ‖(b : QSpace ι → H) q‖) 2 (qMeasure ι) := (Lp.memLp b).norm
    have hinner : ∫ q, ‖(a : QSpace ι → H) q‖ * ‖(b : QSpace ι → H) q‖ ∂qMeasure ι =
        ⟪hia.toLp _, hib.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hia.coeFn_toLp, hib.coeFn_toLp] with q ha hb
      rw [ha, hb, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
    rw [hinner]
    calc ⟪hia.toLp _, hib.toLp _⟫_ℝ ≤ |⟪hia.toLp _, hib.toLp _⟫_ℝ| := le_abs_self _
      _ ≤ ‖hia.toLp _‖ * ‖hib.toLp _‖ := abs_real_inner_le_norm _ _
      _ = ‖a‖ * ‖b‖ := by
          have hnorm_eq : ∀ (x : Lp H 2 (qMeasure ι)) (hx : MemLp (fun q => ‖(x : QSpace ι → H) q‖) 2 (qMeasure ι)),
              ‖hx.toLp _‖ = ‖x‖ := fun x hx => by
            have hsq : ‖hx.toLp _‖ ^ 2 = ‖x‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              have hx_sq : ‖x‖ ^ 2 = ∫ q, ‖(x : QSpace ι → H) q‖ ^ 2 ∂qMeasure ι := by
                have hin := L2.inner_def (𝕜 := ℂ) x x
                rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hin
                have hcast : (RCLike.ofReal ‖x‖ : ℂ) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp
                rw [hcast] at hin
                have hc : (fun q => ⟪(x : QSpace ι → H) q, (x : QSpace ι → H) q⟫_ℂ) =
                    fun q => ((‖(x : QSpace ι → H) q‖ ^ 2 : ℝ) : ℂ) :=
                  funext fun q => by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
                rw [hc, integral_complex_ofReal] at hin
                exact Complex.ofReal_injective hin
              rw [hx_sq]
              refine integral_congr_ae ?_
              filter_upwards [hx.coeFn_toLp] with q hq
              rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (hx.toLp _), norm_nonneg x]
          rw [hnorm_eq a hia, hnorm_eq b hib]
  have hdom_int : Integrable (fun q => M * ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
      (‖(Ψ : QSpace ι → H) q‖ + ‖(Ψ₀ : QSpace ι → H) q‖)) (qMeasure ι) := by
    have h1 : Integrable (fun q => ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
        ‖(Ψ : QSpace ι → H) q‖) (qMeasure ι) :=
      ((Lp.memLp (Ψ - Ψ₀)).norm).integrable_mul ((Lp.memLp Ψ).norm)
    have h2 : Integrable (fun q => ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
        ‖(Ψ₀ : QSpace ι → H) q‖) (qMeasure ι) :=
      ((Lp.memLp (Ψ - Ψ₀)).norm).integrable_mul ((Lp.memLp Ψ₀).norm)
    exact ((h1.add h2).const_mul M).congr (ae_of_all _ fun q => by dsimp only [Pi.add_apply]; ring)
  have hbd_int : |∫ q, (χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re -
      χR (X q) * (s (X q) ((Ψ₀ : QSpace ι → H) q) ((Ψ₀ : QSpace ι → H) q)).re) ∂qMeasure ι| ≤
      M * ‖Ψ - Ψ₀‖ * (‖Ψ‖ + ‖Ψ₀‖) := by
    have hi1 : Integrable (fun q => ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
        ‖(Ψ : QSpace ι → H) q‖) (qMeasure ι) :=
      ((Lp.memLp (Ψ - Ψ₀)).norm).integrable_mul ((Lp.memLp Ψ).norm)
    have hi2 : Integrable (fun q => ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
        ‖(Ψ₀ : QSpace ι → H) q‖) (qMeasure ι) :=
      ((Lp.memLp (Ψ - Ψ₀)).norm).integrable_mul ((Lp.memLp Ψ₀).norm)
    calc |∫ q, (χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re -
          χR (X q) * (s (X q) ((Ψ₀ : QSpace ι → H) q) ((Ψ₀ : QSpace ι → H) q)).re) ∂qMeasure ι|
        ≤ ∫ q, |χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re -
          χR (X q) * (s (X q) ((Ψ₀ : QSpace ι → H) q) ((Ψ₀ : QSpace ι → H) q)).re| ∂qMeasure ι :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q, M * ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ *
          (‖(Ψ : QSpace ι → H) q‖ + ‖(Ψ₀ : QSpace ι → H) q‖) ∂qMeasure ι :=
          integral_mono_ae ((hint Ψ).sub (hint Ψ₀)).norm hdom_int hdiff_pt
      _ = M * ((∫ q, ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ * ‖(Ψ : QSpace ι → H) q‖ ∂qMeasure ι) +
          (∫ q, ‖((Ψ - Ψ₀ : Lp H 2 (qMeasure ι)) : QSpace ι → H) q‖ * ‖(Ψ₀ : QSpace ι → H) q‖ ∂qMeasure ι)) := by
          rw [← integral_add hi1 hi2, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun q => by ring)
      _ ≤ M * (‖Ψ - Ψ₀‖ * ‖Ψ‖ + ‖Ψ - Ψ₀‖ * ‖Ψ₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hcs_lp (Ψ - Ψ₀) Ψ) (hcs_lp (Ψ - Ψ₀) Ψ₀)) hM
      _ = M * ‖Ψ - Ψ₀‖ * (‖Ψ‖ + ‖Ψ₀‖) := by ring
  have hdist_le : ‖Ψ - Ψ₀‖ < δ := by rwa [← dist_eq_norm]
  have hΨ_norm : ‖Ψ‖ + ‖Ψ₀‖ ≤ 2 * ‖Ψ₀‖ + 1 := by
    have h1 : ‖Ψ‖ ≤ ‖Ψ - Ψ₀‖ + ‖Ψ₀‖ := by simpa using norm_add_le (Ψ - Ψ₀) Ψ₀
    have h2 : ‖Ψ - Ψ₀‖ < 1 := hdist_le.trans_le (min_le_left _ _)
    linarith
  have hden_pos : 0 < 2 * (M + 1) * (2 * ‖Ψ₀‖ + 1) + 1 := by positivity
  calc |∫ q, (χR (X q) * (s (X q) ((Ψ : QSpace ι → H) q) ((Ψ : QSpace ι → H) q)).re -
        χR (X q) * (s (X q) ((Ψ₀ : QSpace ι → H) q) ((Ψ₀ : QSpace ι → H) q)).re) ∂qMeasure ι|
      ≤ M * ‖Ψ - Ψ₀‖ * (‖Ψ‖ + ‖Ψ₀‖) := hbd_int
    _ ≤ M * ‖Ψ - Ψ₀‖ * (2 * ‖Ψ₀‖ + 1) :=
        mul_le_mul_of_nonneg_left hΨ_norm (mul_nonneg hM (norm_nonneg _))
    _ ≤ (2 * (M + 1) * (2 * ‖Ψ₀‖ + 1) + 1) * ‖Ψ - Ψ₀‖ := by
        nlinarith [hM, norm_nonneg (Ψ - Ψ₀), norm_nonneg Ψ₀]
    _ < (2 * (M + 1) * (2 * ‖Ψ₀‖ + 1) + 1) * (ε / (2 * (M + 1) * (2 * ‖Ψ₀‖ + 1) + 1)) :=
        mul_lt_mul_of_pos_left (hdist_le.trans_le (min_le_right _ _)) hden_pos
    _ = ε := by field_simp [hden_pos.ne']

private lemma integral_cutoff_form_finSum_prodState {ι B H : Type*}
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : QSpace ι → B) (hX : AEStronglyMeasurable X (qMeasure ι))
    (s : B → H → H → ℂ)
    (hs_add_left : ∀ A u₁ u₂ v, s A (u₁ + u₂) v = s A u₁ v + s A u₂ v)
    (hs_smul_left : ∀ A (c : ℂ) u v, s A (c • u) v = conj c * s A u v)
    (hs_add_right : ∀ A u v₁ v₂, s A u (v₁ + v₂) = s A u v₁ + s A u v₂)
    (hs_smul_right : ∀ A (c : ℂ) u v, s A u (c • v) = c * s A u v)
    (hs_nn : ∀ A u, 0 ≤ (s A u u).re)
    (hs_cont : ∀ u v, Continuous (fun A : B => s A u v))
    (hs_cs : ∀ A u v, ‖s A u v‖ ^ 2 ≤ (s A u u).re * (s A v v).re)
    (χR : B → ℝ) (hχ_cont : Continuous χR) (hχ_nn : ∀ A, 0 ≤ χR A)
    {M : ℝ} (hM : 0 ≤ M) (hχs_bdd : ∀ A u, χR A * (s A u u).re ≤ M * ‖u‖ ^ 2)
    {k : ℕ} (ur : Fin k → H) (gr : Fin k → Lp ℂ 2 (qMeasure ι)) :
    ∫ q, χR (X q) * (s (X q)
        (((∑ r : Fin k, prodState (gr r) (ur r) : Lp H 2 (qMeasure ι)) : QSpace ι → H) q)
        (((∑ r : Fin k, prodState (gr r) (ur r) : Lp H 2 (qMeasure ι)) : QSpace ι → H) q)).re ∂qMeasure ι =
      (∑ r : Fin k, ∑ t : Fin k,
        ∫ q, ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
          (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q) ∂qMeasure ι).re := by
  have hsum_ae : ∀ S : Finset (Fin k),
      ((∑ r ∈ S, prodState (gr r) (ur r) : Lp H 2 (qMeasure ι)) : QSpace ι → H) =ᵐ[qMeasure ι]
        fun q => ∑ r ∈ S, (gr r : QSpace ι → ℂ) q • ur r := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero H 2 (qMeasure ι)).trans (ae_of_all _ fun _ => rfl)
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (prodState (gr a) (ur a)) (∑ r ∈ S, prodState (gr r) (ur r)),
        prodState_coeFn (gr a) (ur a), ih] with q h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
  have hs_sum_left : ∀ (A : B) (S : Finset (Fin k)) (c : Fin k → ℂ) (v : H),
      s A (∑ r ∈ S, c r • ur r) v = ∑ r ∈ S, conj (c r) * s A (ur r) v := fun A S c v => by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : s A 0 v = 0 := by
        have := hs_smul_left A 0 0 v; simpa using this
      simpa using h0
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, hs_add_left, hs_smul_left, ih, Finset.sum_insert ha]
  have hs_sum_right : ∀ (A : B) (S : Finset (Fin k)) (c : Fin k → ℂ) (u : H),
      s A u (∑ t ∈ S, c t • ur t) = ∑ t ∈ S, c t * s A u (ur t) := fun A S c u => by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : s A u 0 = 0 := by
        have := hs_smul_right A 0 u 0; simpa using this
      simpa using h0
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, hs_add_right, hs_smul_right, ih, Finset.sum_insert ha]
  have hterm_bdd : ∀ r t : Fin k, ∀ A : B,
      ‖(χR A : ℂ) * s A (ur r) (ur t)‖ ≤ M * ‖ur r‖ * ‖ur t‖ := fun r t A => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn A)]
    have hsq : (χR A * ‖s A (ur r) (ur t)‖) ^ 2 ≤ (M * ‖ur r‖ * ‖ur t‖) ^ 2 := by
      calc (χR A * ‖s A (ur r) (ur t)‖) ^ 2
          = χR A * χR A * ‖s A (ur r) (ur t)‖ ^ 2 := by ring
        _ ≤ χR A * χR A * ((s A (ur r) (ur r)).re * (s A (ur t) (ur t)).re) :=
            mul_le_mul_of_nonneg_left (hs_cs A (ur r) (ur t)) (mul_nonneg (hχ_nn A) (hχ_nn A))
        _ = (χR A * (s A (ur r) (ur r)).re) * (χR A * (s A (ur t) (ur t)).re) := by ring
        _ ≤ (M * ‖ur r‖ ^ 2) * (M * ‖ur t‖ ^ 2) :=
            mul_le_mul (hχs_bdd A (ur r)) (hχs_bdd A (ur t))
              (mul_nonneg (hχ_nn A) (hs_nn A (ur t))) (by positivity)
        _ = (M * ‖ur r‖ * ‖ur t‖) ^ 2 := by ring
    nlinarith [mul_nonneg (hχ_nn A) (norm_nonneg (s A (ur r) (ur t))),
      mul_nonneg (mul_nonneg hM (norm_nonneg (ur r))) (norm_nonneg (ur t))]
  have hint_rt : ∀ r t : Fin k,
      Integrable (fun q => ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
        (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q)) (qMeasure ι) := fun r t => by
    have hdom := (((Lp.memLp (gr r)).norm).integrable_mul ((Lp.memLp (gr t)).norm)).const_mul
      (M * ‖ur r‖ * ‖ur t‖)
    refine hdom.mono' ((((Complex.continuous_ofReal.comp hχ_cont).mul (hs_cont (ur r) (ur t))).comp_aestronglyMeasurable hX).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (gr r))).mul
        (Lp.aestronglyMeasurable (gr t)))) (ae_of_all _ fun q => ?_)
    rw [norm_mul, norm_mul (starRingEnd ℂ _), Complex.norm_conj]
    dsimp only [Pi.mul_apply]
    exact mul_le_mul_of_nonneg_right (hterm_bdd r t (X q)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum_int : Integrable (fun q => ∑ r : Fin k, ∑ t : Fin k,
      ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
        (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q)) (qMeasure ι) :=
    integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hint_rt r t
  have hpull' : (∑ r : Fin k, ∑ t : Fin k,
        ∫ q, ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
          (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q) ∂qMeasure ι).re =
      ∫ q, (∑ r : Fin k, ∑ t : Fin k,
        ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
          (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q)).re ∂qMeasure ι := by
    have h1 : (∑ r : Fin k, ∑ t : Fin k,
        ∫ q, ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
          (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q) ∂qMeasure ι) =
        ∫ q, ∑ r : Fin k, ∑ t : Fin k,
          ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
            (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q) ∂qMeasure ι := by
      rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun t _ => hint_rt r t]
      refine Finset.sum_congr rfl fun r _ => (integral_finsetSum _ fun t _ => hint_rt r t).symm
    rw [h1, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hsum_int]
    rfl
  rw [hpull']
  refine integral_congr_ae ?_
  filter_upwards [hsum_ae Finset.univ] with q hq
  rw [hq, hs_sum_left]
  have hinner_sum : (∑ r : Fin k, conj ((gr r : QSpace ι → ℂ) q) *
      s (X q) (ur r) (∑ t : Fin k, (gr t : QSpace ι → ℂ) q • ur t)) =
      ∑ r : Fin k, ∑ t : Fin k, s (X q) (ur r) (ur t) *
        (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hs_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hinner_sum]
  have hmul : ((χR (X q) : ℂ) *
      ∑ r : Fin k, ∑ t : Fin k, s (X q) (ur r) (ur t) *
        (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q)) =
      ∑ r : Fin k, ∑ t : Fin k, ((χR (X q) : ℂ) * s (X q) (ur r) (ur t)) *
        (conj ((gr r : QSpace ι → ℂ) q) * (gr t : QSpace ι → ℂ) q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [← hmul]
  simp [Complex.mul_re]

/-- **Full `Lp H 2` basis-invariance theorem for continuous nonnegative sesquilinear forms**
(designed for `H = FormSpace (E.form 0) 1` in `Periodization.lean`):
given a family of sesquilinear forms `s : B → H → H → ℂ` whose diagonal `(s A u u).re ≥ 0`
satisfies `0 ≤ (s A u u).re ≤ C (1 + ‖A‖²) ‖u‖²` and `A ↦ s A u v` is continuous for all
`u, v : H`, changing the `J`-real basis via `V := wisChangeBasis J b₁ hb₁ b₂ hb₂` preserves
`∫⁻ q, ENNReal.ofReal ((s (X q) (Φ q) (Φ q)).re) ∂μ` identically on all `Φ : Lp H 2 (qMeasure ι₁)`. -/
theorem wisChangeBasis_lintegral_form_eq
    {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : Conjugation ℌ)
    (b₁ : HilbertBasis ι₁ ℂ ℌ) (hb₁ : ∀ i, J.toEquiv (b₁ i) = b₁ i)
    (b₂ : HilbertBasis ι₂ ℂ ℌ) (hb₂ : ∀ i, J.toEquiv (b₂ i) = b₂ i)
    (X₁ : QSpace ι₁ → B) (X₂ : QSpace ι₂ → B)
    (m : ℕ → ℕ) (h : ∀ n, Fin (m n) → ℌ) (hh : ∀ n j, J.IsReal (h n j))
    (w : ∀ n, Fin (m n) → B)
    (hX₁_lim : TendstoInMeasure (qMeasure ι₁)
      (fun n q => ∑ j : Fin (m n), ((qField b₁ (h n j) : QSpace ι₁ → ℂ) q).re • w n j)
      atTop X₁)
    (hX₂_lim : TendstoInMeasure (qMeasure ι₂)
      (fun n q' => ∑ j : Fin (m n), ((qField b₂ (h n j) : QSpace ι₂ → ℂ) q').re • w n j)
      atTop X₂)
    (s : B → H → H → ℂ)
    (hs_add_left : ∀ A u₁ u₂ v, s A (u₁ + u₂) v = s A u₁ v + s A u₂ v)
    (hs_smul_left : ∀ A (c : ℂ) u v, s A (c • u) v = conj c * s A u v)
    (hs_add_right : ∀ A u v₁ v₂, s A u (v₁ + v₂) = s A u v₁ + s A u v₂)
    (hs_smul_right : ∀ A (c : ℂ) u v, s A u (c • v) = c * s A u v)
    (hs_symm : ∀ A u v, s A v u = conj (s A u v))
    (hs_nn : ∀ A u, 0 ≤ (s A u u).re)
    (hs_cont : ∀ u v, Continuous (fun A : B => s A u v))
    {C : ℝ} (hC : 0 ≤ C) (hs_bdd : ∀ A u, (s A u u).re ≤ C * (1 + ‖A‖ ^ 2) * ‖u‖ ^ 2)
    (Φ : Lp H 2 (qMeasure ι₁)) :
    ∫⁻ q, ENNReal.ofReal ((s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re) ∂qMeasure ι₁ =
      ∫⁻ q', ENNReal.ofReal ((s (X₂ q')
        ((lpTensorUnitary (K := H) (wisChangeBasis J b₁ hb₁ b₂ hb₂) Φ : QSpace ι₂ → H) q')
        ((lpTensorUnitary (K := H) (wisChangeBasis J b₁ hb₁ b₂ hb₂) Φ : QSpace ι₂ → H) q')).re) ∂qMeasure ι₂ := by
  set V := wisChangeBasis J b₁ hb₁ b₂ hb₂
  have hX₁_meas : AEStronglyMeasurable X₁ (qMeasure ι₁) :=
    aestronglyMeasurable_of_tendstoInMeasure_finSum b₁ X₁ m h w hX₁_lim
  have hX₂_meas : AEStronglyMeasurable X₂ (qMeasure ι₂) :=
    aestronglyMeasurable_of_tendstoInMeasure_finSum b₂ X₂ m h w hX₂_lim
  -- Cauchy–Schwarz for the positive semidefinite sesquilinear form `s A`.
  have hs_cs : ∀ A u v, ‖s A u v‖ ^ 2 ≤ (s A u u).re * (s A v v).re := fun A u v => by
    by_cases hv : (s A v v).re = 0
    · by_cases hne : s A u v = 0
      · simp [hne, hv]
      · exfalso
        -- Take `u + t • v` with `t = - r * conj (s A u v) / ‖s A u v‖` for large `r > 0`.
        set c : ℂ := conj (s A u v)
        have hc_prod : c * s A u v = ((‖s A u v‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [c]; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsv_zero : s A v v = 0 := by
          have him : (s A v v).im = 0 := by
            have h := congrArg Complex.im (hs_symm A v v); simp at h; linarith
          exact Complex.ext hv him
        have hpos_r : 0 < ‖s A u v‖ ^ 2 := by positivity
        set r : ℝ := ((s A u u).re + 1) / (2 * ‖s A u v‖ ^ 2)
        have hexp : (s A (u + (-(r : ℂ) * c) • v) (u + (-(r : ℂ) * c) • v)).re =
            (s A u u).re - 2 * r * ‖s A u v‖ ^ 2 := by
          rw [hs_add_left, hs_add_right, hs_add_right, hs_smul_left, hs_smul_right, hs_smul_left, hs_smul_right,
            hsv_zero, mul_zero, mul_zero, add_zero, hs_symm A u v]
          have h1 : conj (-(r : ℂ) * c) * s A v u = -((r * ‖s A u v‖ ^ 2 : ℝ) : ℂ) := by
            rw [map_mul, map_neg, Complex.conj_ofReal, hs_symm A u v]
            dsimp only [c]; rw [starRingEnd_self_apply]
            have hprod : s A u v * conj (s A u v) = ((‖s A u v‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc -(r : ℂ) * s A u v * conj (s A u v)
                = -(r : ℂ) * (s A u v * conj (s A u v)) := by ring
              _ = -(r : ℂ) * ((‖s A u v‖ ^ 2 : ℝ) : ℂ) := by rw [hprod]
              _ = -((r * ‖s A u v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          have h2 : -(r : ℂ) * c * s A u v = -((r * ‖s A u v‖ ^ 2 : ℝ) : ℂ) := by
            calc -(r : ℂ) * c * s A u v = -(r : ℂ) * (c * s A u v) := by ring
              _ = -(r : ℂ) * ((‖s A u v‖ ^ 2 : ℝ) : ℂ) := by rw [hc_prod]
              _ = -((r * ‖s A u v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [← hs_symm A u v, h1, h2]
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
          ring
        have hnn := hs_nn A (u + (-(r : ℂ) * c) • v)
        rw [hexp] at hnn
        have hr_val : 2 * r * ‖s A u v‖ ^ 2 = (s A u u).re + 1 := by
          dsimp only [r]; field_simp [hpos_r.ne']
        linarith
    · have hv_pos : 0 < (s A v v).re := lt_of_le_of_ne (hs_nn A v) (Ne.symm hv)
      have hsv_real : s A v v = (((s A v v).re : ℝ) : ℂ) := by
        have him : (s A v v).im = 0 := by
          have h := congrArg Complex.im (hs_symm A v v); simp at h; linarith
        exact Complex.ext rfl him
      set α : ℂ := -conj (s A u v) / (((s A v v).re : ℝ) : ℂ)
      have hnn := hs_nn A (u + α • v)
      rw [hs_add_left, hs_add_right, hs_add_right, hs_smul_left, hs_smul_right, hs_smul_left, hs_smul_right,
        hs_symm A u v, hsv_real] at hnn
      have hprod : conj (s A u v) * s A u v = ((‖s A u v‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hprod' : s A u v * conj (s A u v) = ((‖s A u v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hα_conj : conj α = -(s A u v) / (((s A v v).re : ℝ) : ℂ) := by
        dsimp only [α]; rw [map_div₀, map_neg, starRingEnd_self_apply, Complex.conj_ofReal]
      have hcalc : (s A u u + α * s A u v + (conj α * conj (s A u v) + conj α * (α * ((s A v v).re : ℂ)))).re =
          (s A u u).re - ‖s A u v‖ ^ 2 / (s A v v).re := by
        have hneC : (((s A v v).re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv_pos.ne'
        have h1 : α * s A u v = -((‖s A u v‖ ^ 2 / (s A v v).re : ℝ) : ℂ) := by
          dsimp only [α]; rw [neg_div, neg_mul, div_mul_eq_mul_div, hprod]; push_cast; ring
        have h2 : conj α * conj (s A u v) = -((‖s A u v‖ ^ 2 / (s A v v).re : ℝ) : ℂ) := by
          rw [hα_conj, neg_div, neg_mul, div_mul_eq_mul_div, hprod']; push_cast; ring
        have h3 : conj α * (α * ((s A v v).re : ℂ)) = ((‖s A u v‖ ^ 2 / (s A v v).re : ℝ) : ℂ) := by
          rw [hα_conj]; dsimp only [α]
          calc (-(s A u v) / ((s A v v).re : ℂ)) * ((-conj (s A u v) / ((s A v v).re : ℂ)) * ((s A v v).re : ℂ))
              = (s A u v * conj (s A u v)) / ((s A v v).re : ℂ) := by field_simp [hneC]
            _ = ((‖s A u v‖ ^ 2 / (s A v v).re : ℝ) : ℂ) := by rw [hprod', ← Complex.ofReal_div]
        rw [h1, h2, h3]
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
        ring
      rw [hcalc] at hnn
      have hdiv : ‖s A u v‖ ^ 2 / (s A v v).re ≤ (s A u u).re := by linarith
      exact (div_le_iff₀ hv_pos).1 hdiv
  -- Joint continuity of `(A, u) ↦ (s A u u).re` on `B × H` (gives `AEStronglyMeasurable` of composition!).
  have hs_joint_cont : Continuous (fun p : B × H => (s p.1 p.2 p.2).re) := by
    rw [Metric.continuous_iff]
    rintro ⟨A₀, u₀⟩ ε hε
    -- Bound `(s A u u).re - (s A₀ u₀ u₀).re` via triangle inequality.
    have hcontA := (Complex.continuous_re.comp (hs_cont u₀ u₀)).continuousAt (x := A₀)
    rw [Metric.continuousAt_iff] at hcontA
    obtain ⟨δ₁, hδ₁, hA⟩ := hcontA (ε / 2) (by positivity)
    set M_A : ℝ := C * (1 + (‖A₀‖ + 1) ^ 2) + 1
    have hMA : 0 < M_A := by positivity
    set δ₂ : ℝ := min 1 (min δ₁ (ε / (4 * M_A * (2 * ‖u₀‖ + 1) + 1)))
    have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨δ₂, hδ₂, ?_⟩
    rintro ⟨A, u⟩ hdist
    have hdistA : dist A A₀ < δ₂ := (le_max_left _ _).trans_lt hdist
    have hdistu : dist u u₀ < δ₂ := (le_max_right _ _).trans_lt hdist
    have hdA1 : ‖A - A₀‖ < 1 := by rw [← dist_eq_norm]; exact hdistA.trans_le (min_le_left _ _)
    have hdA_norm : ‖A‖ ≤ ‖A₀‖ + 1 := by
      calc ‖A‖ = ‖(A - A₀) + A₀‖ := by abel_nf
        _ ≤ ‖A - A₀‖ + ‖A₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖A₀‖ := by linarith
        _ = ‖A₀‖ + 1 := add_comm _ _
    have hboundA : ∀ w : H, (s A w w).re ≤ M_A * ‖w‖ ^ 2 := fun w => by
      have h1 := hs_bdd A w
      have h2 : 1 + ‖A‖ ^ 2 ≤ 1 + (‖A₀‖ + 1) ^ 2 := by
        nlinarith [norm_nonneg A, norm_nonneg A₀]
      calc (s A w w).re ≤ C * (1 + ‖A‖ ^ 2) * ‖w‖ ^ 2 := h1
        _ ≤ C * (1 + (‖A₀‖ + 1) ^ 2) * ‖w‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) (sq_nonneg _)
        _ ≤ M_A * ‖w‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right (by dsimp only [M_A]; linarith) (sq_nonneg _)
    have hdiff_u : |(s A u u).re - (s A u₀ u₀).re| ≤ M_A * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) := by
      have hdecomp : s A u u - s A u₀ u₀ = s A (u - u₀) u + s A u₀ (u - u₀) := by
        have hu : u - u₀ + u₀ = u := by abel
        have h1 : s A u u = s A (u - u₀) u + s A u₀ u := by
          simpa [hu] using hs_add_left A (u - u₀) u₀ u
        have h2 : s A u₀ u = s A u₀ (u - u₀) + s A u₀ u₀ := by
          simpa [hu] using hs_add_right A u₀ (u - u₀) u₀
        rw [h1, h2]; ring
      have hre_diff : (s A u u).re - (s A u₀ u₀).re = (s A (u - u₀) u).re + (s A u₀ (u - u₀)).re := by
        have h := congrArg Complex.re hdecomp
        simpa [Complex.sub_re, Complex.add_re] using h
      have hcs1 : |(s A (u - u₀) u).re| ≤ M_A * ‖u - u₀‖ * ‖u‖ := by
        have h1 : |(s A (u - u₀) u).re| ^ 2 ≤ (M_A * ‖u - u₀‖ * ‖u‖) ^ 2 := by
          calc |(s A (u - u₀) u).re| ^ 2 ≤ ‖s A (u - u₀) u‖ ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
            _ ≤ (s A (u - u₀) (u - u₀)).re * (s A u u).re := hs_cs A (u - u₀) u
            _ ≤ (M_A * ‖u - u₀‖ ^ 2) * (M_A * ‖u‖ ^ 2) :=
                mul_le_mul (hboundA (u - u₀)) (hboundA u) (hs_nn A u) (by positivity)
            _ = (M_A * ‖u - u₀‖ * ‖u‖) ^ 2 := by ring
        nlinarith [abs_nonneg (s A (u - u₀) u).re, mul_nonneg (mul_nonneg hMA.le (norm_nonneg (u - u₀))) (norm_nonneg u)]
      have hcs2 : |(s A u₀ (u - u₀)).re| ≤ M_A * ‖u - u₀‖ * ‖u₀‖ := by
        have h1 : |(s A u₀ (u - u₀)).re| ^ 2 ≤ (M_A * ‖u - u₀‖ * ‖u₀‖) ^ 2 := by
          calc |(s A u₀ (u - u₀)).re| ^ 2 ≤ ‖s A u₀ (u - u₀)‖ ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
            _ ≤ (s A u₀ u₀).re * (s A (u - u₀) (u - u₀)).re := hs_cs A u₀ (u - u₀)
            _ ≤ (M_A * ‖u₀‖ ^ 2) * (M_A * ‖u - u₀‖ ^ 2) :=
                mul_le_mul (hboundA u₀) (hboundA (u - u₀)) (hs_nn A (u - u₀)) (by positivity)
            _ = (M_A * ‖u - u₀‖ * ‖u₀‖) ^ 2 := by ring
        nlinarith [abs_nonneg (s A u₀ (u - u₀)).re, mul_nonneg (mul_nonneg hMA.le (norm_nonneg (u - u₀))) (norm_nonneg u₀)]
      rw [hre_diff]
      calc |(s A (u - u₀) u).re + (s A u₀ (u - u₀)).re|
          ≤ |(s A (u - u₀) u).re| + |(s A u₀ (u - u₀)).re| := abs_add_le _ _
        _ ≤ M_A * ‖u - u₀‖ * ‖u‖ + M_A * ‖u - u₀‖ * ‖u₀‖ := add_le_add hcs1 hcs2
        _ = M_A * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) := by ring
    have hdu1 : ‖u - u₀‖ < 1 := by rw [← dist_eq_norm]; exact hdistu.trans_le (min_le_left _ _)
    have hdu_norm : ‖u‖ + ‖u₀‖ ≤ 2 * ‖u₀‖ + 1 := by
      have : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by simpa using norm_add_le (u - u₀) u₀
      linarith
    have hdu_eps2 : M_A * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) < ε / 2 := by
      have hle_d : ‖u - u₀‖ < ε / (4 * M_A * (2 * ‖u₀‖ + 1) + 1) := by
        rw [← dist_eq_norm]
        exact hdistu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hpos_den : 0 < 4 * M_A * (2 * ‖u₀‖ + 1) + 1 := by positivity
      have h2le : 2 * (M_A * (2 * ‖u₀‖ + 1)) ≤ 4 * M_A * (2 * ‖u₀‖ + 1) + 1 := by
        nlinarith [hMA, norm_nonneg u₀]
      have hmul : 2 * (M_A * ‖u - u₀‖ * (‖u‖ + ‖u₀‖)) < ε := by
        calc 2 * (M_A * ‖u - u₀‖ * (‖u‖ + ‖u₀‖))
            ≤ 2 * (M_A * (2 * ‖u₀‖ + 1)) * ‖u - u₀‖ := by
              have h1 : M_A * ‖u - u₀‖ * (‖u‖ + ‖u₀‖) ≤ M_A * ‖u - u₀‖ * (2 * ‖u₀‖ + 1) :=
                mul_le_mul_of_nonneg_left hdu_norm (mul_nonneg hMA.le (norm_nonneg _))
              linarith
          _ ≤ (4 * M_A * (2 * ‖u₀‖ + 1) + 1) * ‖u - u₀‖ :=
              mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
          _ < (4 * M_A * (2 * ‖u₀‖ + 1) + 1) * (ε / (4 * M_A * (2 * ‖u₀‖ + 1) + 1)) :=
              mul_lt_mul_of_pos_left hle_d hpos_den
          _ = ε := by field_simp [hpos_den.ne']
      linarith
    have hdA_eps : |(s A u₀ u₀).re - (s A₀ u₀ u₀).re| < ε / 2 := by
      have h := hA (hdistA.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      simpa [Real.dist_eq] using h
    rw [Real.dist_eq]
    calc |(s A u u).re - (s A₀ u₀ u₀).re|
        = |((s A u u).re - (s A u₀ u₀).re) + ((s A u₀ u₀).re - (s A₀ u₀ u₀).re)| := by ring_nf
      _ ≤ |(s A u u).re - (s A u₀ u₀).re| + |(s A u₀ u₀).re - (s A₀ u₀ u₀).re| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdiff_u.trans_lt hdu_eps2) hdA_eps
      _ = ε := add_halves ε
  -- Step 1: Continuous cutoff `χ_R A := max 0 (min 1 (R + 1 - ‖A‖))` for each `R : ℕ`.
  let χ : ℕ → B → ℝ := fun R A => max 0 (min 1 ((R : ℝ) + 1 - ‖A‖))
  have hχ_cont : ∀ R, Continuous (χ R) := fun R =>
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_nn : ∀ R A, 0 ≤ χ R A := fun R A => le_max_left _ _
  have hχ_le1 : ∀ R A, χ R A ≤ 1 := fun R A => max_le (by norm_num) (min_le_left _ _)
  have hχ_mono : ∀ A, Monotone (fun R => χ R A) := fun A a b hab =>
    max_le_max_left 0 (min_le_min_left 1 (by have : (a : ℝ) ≤ b := Nat.cast_le.2 hab; linarith))
  have hχ_sup : ∀ A, (⨆ R : ℕ, ENNReal.ofReal (χ R A)) = 1 := fun A => by
    apply le_antisymm
    · exact iSup_le fun R => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le1 R A)
    · obtain ⟨R, hR⟩ := exists_nat_ge ‖A‖
      refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (χ n A)) R)
      dsimp only [χ]
      have h1 : (1 : ℝ) ≤ (R : ℝ) + 1 - ‖A‖ := by linarith
      rw [min_eq_left h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), ENNReal.ofReal_one]
  -- Uniform bound of `χ R A * (s A u u).re ≤ M_R * ‖u‖²`.
  let M_R : ℕ → ℝ := fun R => C * (1 + ((R : ℝ) + 1) ^ 2)
  have hMR_nn : ∀ R, 0 ≤ M_R R := fun R => by positivity
  have hχs_bdd : ∀ R A u, χ R A * (s A u u).re ≤ M_R R * ‖u‖ ^ 2 := fun R A u => by
    by_cases hA : ‖A‖ ≤ (R : ℝ) + 1
    · have h1 : 1 + ‖A‖ ^ 2 ≤ 1 + ((R : ℝ) + 1) ^ 2 := by nlinarith [norm_nonneg A]
      calc χ R A * (s A u u).re ≤ 1 * (s A u u).re := mul_le_mul_of_nonneg_right (hχ_le1 R A) (hs_nn A u)
        _ = (s A u u).re := one_mul _
        _ ≤ C * (1 + ‖A‖ ^ 2) * ‖u‖ ^ 2 := hs_bdd A u
        _ ≤ M_R R * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (sq_nonneg _)
    · push Not at hA
      have h0 : χ R A = 0 := by
        dsimp only [χ]
        have hmin : min 1 ((R : ℝ) + 1 - ‖A‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
        exact max_eq_left hmin
      rw [h0, zero_mul]; positivity
  -- Step 2: For each fixed `R : ℕ`, prove exact real-integral equality for ALL `Ψ : Lp H 2 (qMeasure ι₁)`
  -- by continuity + density of finite sums of `prodState f u`!
  have hcut_eq : ∀ R : ℕ,
      ∫ q, χ R (X₁ q) * (s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re ∂qMeasure ι₁ =
        ∫ q', χ R (X₂ q') * (s (X₂ q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re ∂qMeasure ι₂ := fun R => by
    have hcont1 := continuous_integral_cutoff_form X₁ hX₁_meas s hs_add_left hs_add_right hs_nn
      hs_cs hs_joint_cont (χ R) (hχ_cont R) (hχ_nn R) (hMR_nn R) (hχs_bdd R)
    have hcont2 := continuous_integral_cutoff_form X₂ hX₂_meas s hs_add_left hs_add_right hs_nn
      hs_cs hs_joint_cont (χ R) (hχ_cont R) (hχ_nn R) (hMR_nn R) (hχs_bdd R)
    have hEq := Continuous.ext_on (dense_range_hilbertTensorToLpAlg (μ := qMeasure ι₁) (E := H))
      hcont1 (hcont2.comp (lpTensorUnitary (K := H) V).continuous)
      (by
        rintro _ ⟨t, rfl⟩
        have hfin_rep : ∃ (k : ℕ) (fr : Fin k → Lp ℂ 2 (qMeasure ι₁)) (ur : Fin k → H),
            hilbertTensorToLpAlg (μ := qMeasure ι₁) (K := H) t = ∑ r : Fin k, prodState (fr r) (ur r) := by
          induction t using TensorProduct.inductionOn with
          | tmul f u =>
            refine ⟨1, fun _ => f, fun _ => u, ?_⟩
            simp [hilbertTensorToLpAlg, prodStateBilin]
          | add a b ha hb =>
            rcases ha with ⟨k₁, f₁, u₁, ha⟩
            rcases hb with ⟨k₂, f₂, u₂, hb⟩
            refine ⟨k₁ + k₂, Fin.append f₁ f₂, Fin.append u₁ u₂, ?_⟩
            rw [map_add, ha, hb, Fin.sum_univ_add]
            congr 1 <;> refine Finset.sum_congr rfl fun r _ => by
              simp [Fin.append_left, Fin.append_right]
        rcases hfin_rep with ⟨k, fr, ur, hrep⟩
        dsimp only [Function.comp_apply]
        rw [hrep, map_sum]
        have hV_sum : (∑ r : Fin k, (lpTensorUnitary (K := H) V) (prodState (fr r) (ur r))) =
            ∑ r : Fin k, prodState (V (fr r)) (ur r) :=
          Finset.sum_congr rfl fun r _ => lpTensorUnitary_prodState V (fr r) (ur r)
        rw [hV_sum,
          integral_cutoff_form_finSum_prodState X₁ hX₁_meas s hs_add_left hs_smul_left
            hs_add_right hs_smul_right hs_nn hs_cont hs_cs (χ R) (hχ_cont R) (hχ_nn R)
            (hMR_nn R) (hχs_bdd R) ur fr,
          integral_cutoff_form_finSum_prodState X₂ hX₂_meas s hs_add_left hs_smul_left
            hs_add_right hs_smul_right hs_nn hs_cont hs_cs (χ R) (hχ_cont R) (hχ_nn R)
            (hMR_nn R) (hχs_bdd R) ur (fun r => V (fr r))]
        congr 1
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
        have hterm_bdd : ∀ A : B, ‖(χ R A : ℂ) * s A (ur r) (ur t)‖ ≤ M_R R * ‖ur r‖ * ‖ur t‖ := fun A => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn R A)]
          have hsq : (χ R A * ‖s A (ur r) (ur t)‖) ^ 2 ≤ (M_R R * ‖ur r‖ * ‖ur t‖) ^ 2 := by
            calc (χ R A * ‖s A (ur r) (ur t)‖) ^ 2
                = χ R A * χ R A * ‖s A (ur r) (ur t)‖ ^ 2 := by ring
              _ ≤ χ R A * χ R A * ((s A (ur r) (ur r)).re * (s A (ur t) (ur t)).re) :=
                  mul_le_mul_of_nonneg_left (hs_cs A (ur r) (ur t)) (mul_nonneg (hχ_nn R A) (hχ_nn R A))
              _ = (χ R A * (s A (ur r) (ur r)).re) * (χ R A * (s A (ur t) (ur t)).re) := by ring
              _ ≤ (M_R R * ‖ur r‖ ^ 2) * (M_R R * ‖ur t‖ ^ 2) :=
                  mul_le_mul (hχs_bdd R A (ur r)) (hχs_bdd R A (ur t))
                    (mul_nonneg (hχ_nn R A) (hs_nn A (ur t))) (by positivity)
              _ = (M_R R * ‖ur r‖ * ‖ur t‖) ^ 2 := by ring
          nlinarith [mul_nonneg (hχ_nn R A) (norm_nonneg (s A (ur r) (ur t))),
            mul_nonneg (mul_nonneg (hMR_nn R) (norm_nonneg (ur r))) (norm_nonneg (ur t))]
        exact wisChangeBasis_integral_bddCont_inner_eq J b₁ hb₁ b₂ hb₂ X₁ X₂ m h hh w hX₁_lim hX₂_lim
          (fr r) (fr t) ((Complex.continuous_ofReal.comp (hχ_cont R)).mul (hs_cont (ur r) (ur t))) hterm_bdd)
    exact congrFun hEq Φ
  -- Step 3: Pass `R → ∞` by Monotone Convergence (`lintegral_iSup'`).
  have h1 : ∫⁻ q, ENNReal.ofReal ((s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re) ∂qMeasure ι₁ =
      ⨆ R : ℕ, ∫⁻ q, ENNReal.ofReal (χ R (X₁ q) * (s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re)
        ∂qMeasure ι₁ := by
    have hm1 : ∀ R : ℕ, AEMeasurable (fun q => ENNReal.ofReal
        (χ R (X₁ q) * (s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re)) (qMeasure ι₁) := fun R =>
      (((hχ_cont R).comp_aestronglyMeasurable hX₁_meas).mul
        (hs_joint_cont.comp_aestronglyMeasurable (hX₁_meas.prodMk (Lp.aestronglyMeasurable Φ)))).aemeasurable.ennreal_ofReal
    rw [← lintegral_iSup' hm1
      (ae_of_all _ fun q a b hab => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hχ_mono (X₁ q) hab) (hs_nn _ _)))]
    refine lintegral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    have hmul : (fun R => ENNReal.ofReal (χ R (X₁ q) * (s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re)) =
        fun R => ENNReal.ofReal (χ R (X₁ q)) *
          ENNReal.ofReal ((s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re) :=
      funext fun R => ENNReal.ofReal_mul (hχ_nn R _)
    rw [hmul, ← ENNReal.iSup_mul, hχ_sup, one_mul]
  have h2 : ∫⁻ q', ENNReal.ofReal ((s (X₂ q')
        ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
        ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re) ∂qMeasure ι₂ =
      ⨆ R : ℕ, ∫⁻ q', ENNReal.ofReal (χ R (X₂ q') * (s (X₂ q')
        ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
        ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re) ∂qMeasure ι₂ := by
    have hm2 : ∀ R : ℕ, AEMeasurable (fun q' => ENNReal.ofReal
        (χ R (X₂ q') * (s (X₂ q') ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re)) (qMeasure ι₂) := fun R =>
      (((hχ_cont R).comp_aestronglyMeasurable hX₂_meas).mul
        (hs_joint_cont.comp_aestronglyMeasurable
          (hX₂_meas.prodMk (Lp.aestronglyMeasurable (lpTensorUnitary (K := H) V Φ))))).aemeasurable.ennreal_ofReal
    rw [← lintegral_iSup' hm2
      (ae_of_all _ fun q' a b hab => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hχ_mono (X₂ q') hab) (hs_nn _ _)))]
    refine lintegral_congr_ae (ae_of_all _ fun q' => ?_)
    dsimp only
    have hmul : (fun R => ENNReal.ofReal (χ R (X₂ q') * (s (X₂ q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re)) =
        fun R => ENNReal.ofReal (χ R (X₂ q')) * ENNReal.ofReal ((s (X₂ q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
          ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re) :=
      funext fun R => ENNReal.ofReal_mul (hχ_nn R _)
    rw [hmul, ← ENNReal.iSup_mul, hχ_sup, one_mul]
  rw [h1, h2]
  refine iSup_congr fun R => ?_
  have hint1 : Integrable (fun q => χ R (X₁ q) *
      (s (X₁ q) ((Φ : QSpace ι₁ → H) q) ((Φ : QSpace ι₁ → H) q)).re) (qMeasure ι₁) :=
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).1 (Lp.memLp Φ)).const_mul (M_R R)).mono'
      (((hχ_cont R).comp_aestronglyMeasurable hX₁_meas).mul
        (hs_joint_cont.comp_aestronglyMeasurable (hX₁_meas.prodMk (Lp.aestronglyMeasurable Φ))))
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_nn R _) (hs_nn _ _))]
        exact hχs_bdd R _ _)
  have hint2 : Integrable (fun q' => χ R (X₂ q') *
      (s (X₂ q') ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')
        ((lpTensorUnitary (K := H) V Φ : QSpace ι₂ → H) q')).re) (qMeasure ι₂) :=
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (lpTensorUnitary (K := H) V Φ))).1
      (Lp.memLp (lpTensorUnitary (K := H) V Φ))).const_mul (M_R R)).mono'
      (((hχ_cont R).comp_aestronglyMeasurable hX₂_meas).mul
        (hs_joint_cont.comp_aestronglyMeasurable
          (hX₂_meas.prodMk (Lp.aestronglyMeasurable (lpTensorUnitary (K := H) V Φ)))))
      (ae_of_all _ fun q' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_nn R _) (hs_nn _ _))]
        exact hχs_bdd R _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun q => mul_nonneg (hχ_nn R _) (hs_nn _ _)),
    ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun q' => mul_nonneg (hχ_nn R _) (hs_nn _ _)),
    hcut_eq R]

end BasisInvariance

end PauliFierzUV.PaperI
