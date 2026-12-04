import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Completed Hilbert Space Tensor Product and Vector-Valued `L²` Identification

This file defines the completed Hilbert space tensor product
`HilbertTensor E F := UniformSpace.Completion (TensorProduct ℂ E F)` together with its functorial
operations on bounded operators and linear isometries, the product-state map
`prodState : Lp ℂ 2 μ → K → Lp K 2 μ`, and the canonical unitary equivalence
`lpEquivHilbertTensor : Lp K 2 μ ≃ₗᵢ[ℂ] HilbertTensor (Lp ℂ 2 μ) K`.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace ENNReal
open MeasureTheory UniformSpace

namespace PauliFierzUV.Foundations.Operators

section HilbertTensor

variable {E F G H E₁ E₂ F₁ F₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]

/-- Completed Hilbert space tensor product `E ⊗̂ F`. -/
abbrev HilbertTensor (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  UniformSpace.Completion (TensorProduct ℂ E F)

/-- Canonical pure tensor `x ⊗̂ y` inside the completed Hilbert tensor product. -/
def tmulHilbert (x : E) (y : F) : HilbertTensor E F :=
  ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : HilbertTensor E F)

@[simp]
theorem inner_tmulHilbert (x₁ x₂ : E) (y₁ y₂ : F) :
    ⟪tmulHilbert x₁ y₁, tmulHilbert x₂ y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  simp [tmulHilbert, Completion.inner_coe]

@[simp]
theorem norm_tmulHilbert (x : E) (y : F) :
    ‖tmulHilbert x y‖ = ‖x‖ * ‖y‖ := by
  simp [tmulHilbert, Completion.norm_coe]

namespace HilbertTensor

/-- Tensor product of two bounded operators lifted to the completed Hilbert tensor product. -/
def mapCLM (f : E₁ →L[ℂ] E₂) (g : F₁ →L[ℂ] F₂) :
    HilbertTensor E₁ F₁ →L[ℂ] HilbertTensor E₂ F₂ :=
  (TensorProduct.mapL f g).completion

@[simp]
theorem mapCLM_tmulHilbert (f : E₁ →L[ℂ] E₂) (g : F₁ →L[ℂ] F₂) (x : E₁) (y : F₁) :
    mapCLM f g (tmulHilbert x y) = tmulHilbert (f x) (g y) := by
  simp [mapCLM, tmulHilbert]

/-- Norm bound `‖f ⊗̂ g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_mapCLM_le (f : E₁ →L[ℂ] E₂) (g : F₁ →L[ℂ] F₂) :
    ‖mapCLM f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (mapCLM f g).continuous)
      (continuous_const.mul continuous_norm)
  | ih w =>
    rw [mapCLM, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact (TensorProduct.mapL f g).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le f g) (norm_nonneg w))

/-- Left tensor `1 ⊗̂ g` on the completed Hilbert tensor product. -/
def lTensor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : F₁ →L[ℂ] F₂) : HilbertTensor E F₁ →L[ℂ] HilbertTensor E F₂ :=
  mapCLM (ContinuousLinearMap.id ℂ E) g

/-- Right tensor `f ⊗̂ 1` on the completed Hilbert tensor product. -/
def rTensor (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f : E₁ →L[ℂ] E₂) : HilbertTensor E₁ F →L[ℂ] HilbertTensor E₂ F :=
  mapCLM f (ContinuousLinearMap.id ℂ F)

@[simp]
theorem lTensor_tmulHilbert (g : F₁ →L[ℂ] F₂) (x : E) (y : F₁) :
    lTensor E g (tmulHilbert x y) = tmulHilbert x (g y) := by
  simp [lTensor]

@[simp]
theorem rTensor_tmulHilbert (f : E₁ →L[ℂ] E₂) (x : E₁) (y : F) :
    rTensor F f (tmulHilbert x y) = tmulHilbert (f x) y := by
  simp [rTensor]

/-- Lift a linear isometry `E₁ ⊗ F₁ →ₗᵢ E₂ ⊗ F₂` to the completions. -/
def mapIsometry (f : E₁ →ₗᵢ[ℂ] E₂) (g : F₁ →ₗᵢ[ℂ] F₂) :
    HilbertTensor E₁ F₁ →ₗᵢ[ℂ] HilbertTensor E₂ F₂ where
  toLinearMap := (mapCLM f.toContinuousLinearMap g.toContinuousLinearMap).toLinearMap
  norm_map' z := by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (continuous_norm.comp (mapCLM f.toContinuousLinearMap g.toContinuousLinearMap).continuous)
        continuous_norm
    | ih w =>
      change ‖(TensorProduct.mapL f.toContinuousLinearMap g.toContinuousLinearMap).completion w‖ =
        ‖(w : HilbertTensor E₁ F₁)‖
      rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
      simp

@[simp]
theorem mapIsometry_tmulHilbert (f : E₁ →ₗᵢ[ℂ] E₂) (g : F₁ →ₗᵢ[ℂ] F₂) (x : E₁) (y : F₁) :
    mapIsometry f g (tmulHilbert x y) = tmulHilbert (f x) (g y) :=
  mapCLM_tmulHilbert f.toContinuousLinearMap g.toContinuousLinearMap x y

/-- Unitary equivalence `f ⊗̂ g` on completed Hilbert tensor products. -/
def congrIsometry (f : E₁ ≃ₗᵢ[ℂ] E₂) (g : F₁ ≃ₗᵢ[ℂ] F₂) :
    HilbertTensor E₁ F₁ ≃ₗᵢ[ℂ] HilbertTensor E₂ F₂ :=
  LinearIsometryEquiv.ofLinearIsometry
    (mapIsometry f.toLinearIsometry g.toLinearIsometry)
    (mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry)
    (by
      apply LinearMap.ext
      intro z
      change mapIsometry f.toLinearIsometry g.toLinearIsometry
        (mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry z) = z
      induction z using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((mapIsometry f.toLinearIsometry g.toLinearIsometry).continuous.comp
            (mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry).continuous)
          continuous_id
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul x y =>
          change mapIsometry f.toLinearIsometry g.toLinearIsometry
            (mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry (tmulHilbert x y)) =
            tmulHilbert x y
          simp
        | add u v hu hv =>
          simp only [Completion.coe_add, map_add] at hu hv ⊢
          rw [hu, hv])
    (by
      apply LinearMap.ext
      intro z
      change mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry
        (mapIsometry f.toLinearIsometry g.toLinearIsometry z) = z
      induction z using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry).continuous.comp
            (mapIsometry f.toLinearIsometry g.toLinearIsometry).continuous)
          continuous_id
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul x y =>
          change mapIsometry f.symm.toLinearIsometry g.symm.toLinearIsometry
            (mapIsometry f.toLinearIsometry g.toLinearIsometry (tmulHilbert x y)) =
            tmulHilbert x y
          simp
        | add u v hu hv =>
          simp only [Completion.coe_add, map_add] at hu hv ⊢
          rw [hu, hv])

@[simp]
theorem congrIsometry_tmulHilbert (f : E₁ ≃ₗᵢ[ℂ] E₂) (g : F₁ ≃ₗᵢ[ℂ] F₂) (x : E₁) (y : F₁) :
    congrIsometry f g (tmulHilbert x y) = tmulHilbert (f x) (g y) :=
  mapIsometry_tmulHilbert f.toLinearIsometry g.toLinearIsometry x y

/-- Lift a bounded linear map `T : E ⊗ F →L[ℂ] G` to `HilbertTensor E F →L[ℂ] G` when `G` is
complete. -/
def liftCLM [CompleteSpace G] (T : (E ⊗[ℂ] F) →L[ℂ] G) : HilbertTensor E F →L[ℂ] G :=
  T.fromCompletion

@[simp]
theorem liftCLM_tmulHilbert [CompleteSpace G] (T : (E ⊗[ℂ] F) →L[ℂ] G) (x : E) (y : F) :
    liftCLM T (tmulHilbert x y) = T (x ⊗ₜ[ℂ] y) :=
  ContinuousLinearMap.fromCompletion_apply_coe T (x ⊗ₜ[ℂ] y)

end HilbertTensor

end HilbertTensor

section ProdStateAndLpEquiv

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Product state `φ ⊗ v ∈ Lp K 2 μ` acting pointwise as `x ↦ φ x • v`. -/
def prodState (φ : Lp ℂ 2 μ) (v : K) : Lp K 2 μ :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).compLpL 2 μ φ

theorem prodState_coeFn (φ : Lp ℂ 2 μ) (v : K) :
    (prodState φ v : X → K) =ᵐ[μ] fun x => φ x • v := by
  exact ContinuousLinearMap.coeFn_compLp
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v) φ

theorem prodState_add_left (φ₁ φ₂ : Lp ℂ 2 μ) (v : K) :
    prodState (φ₁ + φ₂) v = prodState φ₁ v + prodState φ₂ v := by
  simp [prodState]

theorem prodState_smul_left (c : ℂ) (φ : Lp ℂ 2 μ) (v : K) :
    prodState (c • φ) v = c • prodState φ v := by
  simp [prodState]

theorem prodState_add_right (φ : Lp ℂ 2 μ) (v₁ v₂ : K) :
    prodState φ (v₁ + v₂) = prodState φ v₁ + prodState φ v₂ := by
  apply Lp.ext
  filter_upwards [prodState_coeFn φ (v₁ + v₂), prodState_coeFn φ v₁, prodState_coeFn φ v₂,
    Lp.coeFn_add (prodState φ v₁) (prodState φ v₂)] with x h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2, smul_add]

theorem prodState_smul_right (φ : Lp ℂ 2 μ) (c : ℂ) (v : K) :
    prodState φ (c • v) = c • prodState φ v := by
  apply Lp.ext
  filter_upwards [prodState_coeFn φ (c • v), prodState_coeFn φ v,
    Lp.coeFn_smul c (prodState φ v)] with x hc hv hsmul
  rw [hc, hsmul, Pi.smul_apply, hv, smul_comm]

theorem inner_prodState (φ₁ φ₂ : Lp ℂ 2 μ) (v₁ v₂ : K) :
    ⟪prodState φ₁ v₁, prodState φ₂ v₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h_ae : (fun x => ⟪(prodState φ₁ v₁) x, (prodState φ₂ v₂) x⟫_ℂ) =ᵐ[μ]
      fun x => ⟪φ₁ x, φ₂ x⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
    filter_upwards [prodState_coeFn φ₁ v₁, prodState_coeFn φ₂ v₂] with x h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  rw [integral_congr_ae h_ae, integral_mul_const]

theorem norm_prodState (φ : Lp ℂ 2 μ) (v : K) :
    ‖prodState φ v‖ = ‖φ‖ * ‖v‖ := by
  have hsq : ‖prodState φ v‖ ^ 2 = (‖φ‖ * ‖v‖) ^ 2 := by
    have h1 := inner_prodState φ φ v v
    have h2 : (⟪prodState φ v, prodState φ v⟫_ℂ).re =
        (⟪φ, φ⟫_ℂ * ⟪v, v⟫_ℂ).re := congrArg Complex.re h1
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h2
    nlinarith
  nlinarith [norm_nonneg (prodState φ v), mul_nonneg (norm_nonneg φ) (norm_nonneg v)]

theorem prodState_indicatorConstLp {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (v : K) :
    prodState (indicatorConstLp 2 hs hμs (1 : ℂ)) v = indicatorConstLp 2 hs hμs v := by
  apply Lp.ext
  filter_upwards [prodState_coeFn (indicatorConstLp 2 hs hμs (1 : ℂ)) v,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := v)] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases hx : x ∈ s <;> simp [hx]

/-- Bilinear map `(φ, v) ↦ prodState φ v` on `Lp ℂ 2 μ × K`. -/
def prodStateBilin : Lp ℂ 2 μ →ₗ[ℂ] K →ₗ[ℂ] Lp K 2 μ where
  toFun φ :=
    { toFun := prodState φ
      map_add' := prodState_add_right φ
      map_smul' := fun c v => prodState_smul_right φ c v }
  map_add' φ₁ φ₂ := LinearMap.ext fun v => prodState_add_left φ₁ φ₂ v
  map_smul' c φ := LinearMap.ext fun v => prodState_smul_left c φ v

/-- Algebraic tensor-product map `(Lp ℂ 2 μ) ⊗[ℂ] K →ₗᵢ[ℂ] Lp K 2 μ`. -/
def hilbertTensorToLpAlg : (Lp ℂ 2 μ ⊗[ℂ] K) →ₗᵢ[ℂ] Lp K 2 μ :=
  (TensorProduct.lift (prodStateBilin (μ := μ) (K := K))).isometryOfInner fun u w => by
    induction u using TensorProduct.inductionOn with
    | tmul φ₁ v₁ =>
      induction w using TensorProduct.inductionOn with
      | tmul φ₂ v₂ =>
        simp only [TensorProduct.lift.tmul, prodStateBilin, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.inner_tmul]
        exact inner_prodState φ₁ φ₂ v₁ v₂
      | add w₁ w₂ h1 h2 =>
        simp only [map_add, inner_add_right, h1, h2]
    | add u₁ u₂ h1 h2 =>
      simp only [map_add, inner_add_left, h1, h2]

variable [CompleteSpace K]

/-- Continuous extension of `hilbertTensorToLpAlg` to `HilbertTensor (Lp ℂ 2 μ) K →ₗᵢ[ℂ] Lp K 2 μ`. -/
def hilbertTensorToLp : HilbertTensor (Lp ℂ 2 μ) K →ₗᵢ[ℂ] Lp K 2 μ where
  toLinearMap := (hilbertTensorToLpAlg (μ := μ) (K := K)).toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' z := by
    let F : HilbertTensor (Lp ℂ 2 μ) K →L[ℂ] Lp K 2 μ :=
      (hilbertTensorToLpAlg (μ := μ) (K := K)).toContinuousLinearMap.fromCompletion
    change ‖F z‖ = ‖z‖
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_norm.comp F.continuous) continuous_norm
    | ih w =>
      dsimp only [F]
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]
      exact (hilbertTensorToLpAlg (μ := μ) (K := K)).norm_map w

@[simp]
theorem hilbertTensorToLp_tmulHilbert (φ : Lp ℂ 2 μ) (v : K) :
    hilbertTensorToLp (tmulHilbert φ v) = prodState φ v := by
  change (hilbertTensorToLpAlg (μ := μ) (K := K)).toContinuousLinearMap.fromCompletion (φ ⊗ₜ[ℂ] v) =
    prodState φ v
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem hilbertTensorToLp_surjective :
    Function.Surjective (hilbertTensorToLp (μ := μ) (K := K)) := by
  intro f
  refine Lp.induction (E := K) (p := 2) (μ := μ) (by simp)
    (motive := fun g => g ∈ Set.range (hilbertTensorToLp (μ := μ) (K := K)))
    ?_ ?_ ?_ f
  · intro c s hs hμs
    refine ⟨tmulHilbert (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) c, ?_⟩
    rw [hilbertTensorToLp_tmulHilbert, prodState_indicatorConstLp]
    rfl
  · rintro g₁ g₂ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
  · exact ((hilbertTensorToLp (μ := μ) (K := K)).isometry.isUniformInducing.isComplete_range).isClosed

/-- Canonical unitary equivalence `Lp K 2 μ ≃ₗᵢ[ℂ] HilbertTensor (Lp ℂ 2 μ) K`. -/
def lpEquivHilbertTensor : Lp K 2 μ ≃ₗᵢ[ℂ] HilbertTensor (Lp ℂ 2 μ) K :=
  (LinearIsometryEquiv.ofSurjective
    (hilbertTensorToLp (μ := μ) (K := K))
    (hilbertTensorToLp_surjective (μ := μ) (K := K))).symm

@[simp]
theorem lpEquivHilbertTensor_symm_tmulHilbert (φ : Lp ℂ 2 μ) (v : K) :
    lpEquivHilbertTensor.symm (tmulHilbert φ v) = prodState φ v :=
  hilbertTensorToLp_tmulHilbert φ v

@[simp]
theorem lpEquivHilbertTensor_prodState (φ : Lp ℂ 2 μ) (v : K) :
    lpEquivHilbertTensor (prodState φ v) = tmulHilbert φ v := by
  rw [← lpEquivHilbertTensor_symm_tmulHilbert, LinearIsometryEquiv.apply_symm_apply]

end ProdStateAndLpEquiv

end PauliFierzUV.Foundations.Operators
