import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import PauliFierzUV.Foundations.Operators.HilbertTensor

/-!
# Symmetric Hilbert Tensor Powers

This module constructs the completed `n`-particle Hilbert tensor power `TensorPowerHilbert n ℌ`
and the closed symmetric `n`-particle subspace `SymHilbert n ℌ` over an arbitrary complex inner
product space `ℌ`, together with:

* The permutation unitary representation `permUnitary` of `Equiv.Perm (Fin n)`.
* The orthogonal symmetrization projection `symProj`.
* Canonical isometries for `n = 0` (`SymHilbert 0 ℌ ≃ₗᵢ[ℂ] ℂ`), `n = 1`
  (`SymHilbert 1 ℌ ≃ₗᵢ[ℂ] ℌ`), head splitting (`splitHead`), and left insertion (`insertLeft`).
* Functorial lifts `TensorPowerHilbert.map` / `SymHilbert.map` for arbitrary bounded linear maps
  (satisfying `‖SymHilbert.map n T‖ ≤ ‖T‖ ^ n`), linear isometries, and unitaries.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace BigOperators
open UniformSpace PauliFierzUV.Foundations.Operators

universe u v

namespace PauliFierzUV.Foundations.Fock

/-! ### Helper lifts to `UniformSpace.Completion` -/

section CompletionHelpers

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Lift a linear isometry `E →ₗᵢ[ℂ] F` to a linear isometry between completions. -/
def linearIsometryCompletion (f : E →ₗᵢ[ℂ] F) :
    Completion E →ₗᵢ[ℂ] Completion F where
  toLinearMap := f.toContinuousLinearMap.completion.toLinearMap
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (continuous_norm.comp f.toContinuousLinearMap.completion.continuous)
        continuous_norm
    | ih a =>
      change ‖f.toContinuousLinearMap.completion (a : Completion E)‖ = ‖(a : Completion E)‖
      rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe,
        LinearIsometry.coe_toContinuousLinearMap, f.norm_map]

@[simp]
lemma linearIsometryCompletion_coe (f : E →ₗᵢ[ℂ] F) (x : E) :
    linearIsometryCompletion f (x : Completion E) = (f x : Completion F) :=
  ContinuousLinearMap.completion_apply_coe f.toContinuousLinearMap x

@[simp]
lemma linearIsometryCompletion_toContinuousLinearMap (f : E →ₗᵢ[ℂ] F) :
    (linearIsometryCompletion f).toContinuousLinearMap = f.toContinuousLinearMap.completion :=
  rfl

/-- Lift a linear isometry equivalence `E ≃ₗᵢ[ℂ] F` to completions. -/
def linearIsometryEquivCompletion (f : E ≃ₗᵢ[ℂ] F) :
    Completion E ≃ₗᵢ[ℂ] Completion F :=
  LinearIsometryEquiv.ofLinearIsometry
    (linearIsometryCompletion f.toLinearIsometry)
    (linearIsometryCompletion f.symm.toLinearIsometry)
    (by
      ext x
      induction x using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((linearIsometryCompletion f.toLinearIsometry).continuous.comp
            (linearIsometryCompletion f.symm.toLinearIsometry).continuous)
          continuous_id
      | ih a =>
        change linearIsometryCompletion f.toLinearIsometry
          (linearIsometryCompletion f.symm.toLinearIsometry (a : Completion F)) = (a : Completion F)
        rw [linearIsometryCompletion_coe, linearIsometryCompletion_coe]
        simp)
    (by
      ext x
      induction x using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((linearIsometryCompletion f.symm.toLinearIsometry).continuous.comp
            (linearIsometryCompletion f.toLinearIsometry).continuous)
          continuous_id
      | ih a =>
        change linearIsometryCompletion f.symm.toLinearIsometry
          (linearIsometryCompletion f.toLinearIsometry (a : Completion E)) = (a : Completion E)
        rw [linearIsometryCompletion_coe, linearIsometryCompletion_coe]
        simp)

@[simp]
lemma linearIsometryEquivCompletion_coe (f : E ≃ₗᵢ[ℂ] F) (x : E) :
    linearIsometryEquivCompletion f (x : Completion E) = (f x : Completion F) :=
  linearIsometryCompletion_coe f.toLinearIsometry x

@[simp]
lemma linearIsometryEquivCompletion_symm (f : E ≃ₗᵢ[ℂ] F) :
    (linearIsometryEquivCompletion f).symm = linearIsometryEquivCompletion f.symm :=
  rfl

lemma norm_completion_le (f : E →L[ℂ] F) : ‖f.completion‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp f.completion.continuous)
      (continuous_const.mul continuous_norm)
  | ih a =>
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact f.le_opNorm a

lemma completion_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (g : F →L[ℂ] G) (f : E →L[ℂ] F) :
    (g.comp f).completion = g.completion.comp f.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (g.comp f).completion.continuous (g.completion.comp f.completion).continuous
  | ih a => simp

lemma completion_id :
    (ContinuousLinearMap.id ℂ E).completion = ContinuousLinearMap.id ℂ (Completion E) := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.id ℂ E).completion.continuous continuous_id
  | ih a => simp

/-- Extend a linear isometry `f : E →ₗᵢ[ℂ] F` into a complete space `F` from `Completion E`. -/
def linearIsometryFromCompletion [CompleteSpace F] (f : E →ₗᵢ[ℂ] F) :
    Completion E →ₗᵢ[ℂ] F where
  toLinearMap := f.toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (continuous_norm.comp f.toContinuousLinearMap.fromCompletion.continuous)
        continuous_norm
    | ih a =>
      change ‖f.toContinuousLinearMap.fromCompletion (a : Completion E)‖ = ‖(a : Completion E)‖
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe,
        LinearIsometry.coe_toContinuousLinearMap, f.norm_map]

@[simp]
lemma linearIsometryFromCompletion_coe [CompleteSpace F] (f : E →ₗᵢ[ℂ] F) (x : E) :
    linearIsometryFromCompletion f (x : Completion E) = f x :=
  ContinuousLinearMap.fromCompletion_apply_coe f.toContinuousLinearMap x

end CompletionHelpers

/-! ### Algebraic `n`-fold tensor power with Hilbert inner product -/

/-- Wrapper around `⨂[ℂ] (_ : Fin n), ℌ` carrying the Hilbert-tensor inner product
`⟪⨂ₜ i, x i, ⨂ₜ i, y i⟫ = ∏ i, ⟪x i, y i⟫`, avoiding any global typeclass diamond
on `PiTensorProduct`. -/
def TensorPowerPre (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] : Type u :=
  PiTensorProduct ℂ (fun _ : Fin n => ℌ)

namespace TensorPowerPre

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

instance (n : ℕ) : AddCommGroup (TensorPowerPre n ℌ) :=
  inferInstanceAs (AddCommGroup (PiTensorProduct ℂ (fun _ : Fin n => ℌ)))

instance (n : ℕ) : Module ℂ (TensorPowerPre n ℌ) :=
  inferInstanceAs (Module ℂ (PiTensorProduct ℂ (fun _ : Fin n => ℌ)))

/-- Pure tensor constructor in `TensorPowerPre n ℌ`. -/
def tprod {n : ℕ} : MultilinearMap ℂ (fun _ : Fin n => ℌ) (TensorPowerPre n ℌ) :=
  PiTensorProduct.tprod ℂ

/-- Induction principle on `TensorPowerPre n ℌ` (keeping the wrapper type intact). -/
@[elab_as_elim]
theorem induction_on {n : ℕ} {motive : TensorPowerPre n ℌ → Prop} (x : TensorPowerPre n ℌ)
    (smul_tprod : ∀ (r : ℂ) (f : Fin n → ℌ), motive (r • tprod f))
    (add : ∀ x y : TensorPowerPre n ℌ, motive x → motive y → motive (x + y)) :
    motive x :=
  PiTensorProduct.induction_on x smul_tprod add

/-- Equivalence `Fin (n + 1) ≃ Unit ⊕ Fin n` splitting off index `0`. -/
def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ => rfl) i
  right_inv s := by cases s with | inl u => cases u; rfl | inr j => rfl

@[simp] lemma finSuccSumEquiv_zero (n : ℕ) : finSuccSumEquiv n 0 = Sum.inl () := rfl
@[simp] lemma finSuccSumEquiv_succ (n : ℕ) (i : Fin n) :
    finSuccSumEquiv n i.succ = Sum.inr i := rfl
@[simp] lemma finSuccSumEquiv_symm_inl (n : ℕ) :
    (finSuccSumEquiv n).symm (Sum.inl ()) = 0 := rfl
@[simp] lemma finSuccSumEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (finSuccSumEquiv n).symm (Sum.inr i) = i.succ := rfl

/-- Linear equivalence `TensorPowerPre 0 ℌ ≃ₗ[ℂ] ℂ`. -/
def equivZero (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerPre 0 ℌ ≃ₗ[ℂ] ℂ :=
  PiTensorProduct.isEmptyEquiv (Fin 0)

@[simp] lemma equivZero_tprod (x : Fin 0 → ℌ) : equivZero ℌ (tprod x) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) x

/-- Linear equivalence `TensorPowerPre 1 ℌ ≃ₗ[ℂ] ℌ`. -/
def equivOne (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerPre 1 ℌ ≃ₗ[ℂ] ℌ :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

@[simp] lemma equivOne_tprod (x : Fin 1 → ℌ) : equivOne ℌ (tprod x) = x 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) x

/-- Explicit algebraic equivalence `⨂[ℂ] (_ : Fin n), ℌ ≃ₗ[ℂ] TensorPowerPre n ℌ`. -/
private def ofPiEquiv (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    (⨂[ℂ] (_ : Fin n), ℌ) ≃ₗ[ℂ] TensorPowerPre n ℌ :=
  LinearEquiv.refl ℂ _

/-- Algebraic head-splitting equivalence `TensorPowerPre (n + 1) ℌ ≃ₗ[ℂ] ℌ ⊗[ℂ] TensorPowerPre n ℌ`. -/
def splitHeadAlg (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerPre (n + 1) ℌ ≃ₗ[ℂ] ℌ ⊗[ℂ] TensorPowerPre n ℌ :=
  ((ofPiEquiv (n + 1) ℌ).symm.trans
    ((PiTensorProduct.reindex ℂ (fun _ => ℌ) (finSuccSumEquiv n)).trans
      (PiTensorProduct.tmulEquiv ℂ ℌ).symm)).trans
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv ()) (ofPiEquiv n ℌ))

@[simp]
lemma splitHeadAlg_tprod (n : ℕ) (x : Fin (n + 1) → ℌ) :
    splitHeadAlg n ℌ (tprod x) = x 0 ⊗ₜ[ℂ] tprod (fun i : Fin n => x i.succ) := by
  change TensorProduct.congr (PiTensorProduct.subsingletonEquiv ()) (ofPiEquiv n ℌ)
    ((PiTensorProduct.tmulEquiv ℂ ℌ).symm
      (PiTensorProduct.reindex ℂ (fun _ => ℌ) (finSuccSumEquiv n) (PiTensorProduct.tprod ℂ x))) = _
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquiv_symm_apply,
    TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

@[simp]
lemma splitHeadAlg_symm_tmul_tprod (n : ℕ) (v : ℌ) (x : Fin n → ℌ) :
    (splitHeadAlg n ℌ).symm (v ⊗ₜ[ℂ] tprod x) = tprod (Fin.cons v x) := by
  apply (splitHeadAlg n ℌ).injective
  rw [LinearEquiv.apply_symm_apply, splitHeadAlg_tprod]
  simp

/-- Pull back an `InnerProductSpace.Core ℂ` along a `LinearEquiv` (across universes). -/
@[instance_reducible]
def coreOfLinearEquiv {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₗ[ℂ] F) : InnerProductSpace.Core ℂ E where
  inner x y := ⟪e x, e y⟫_ℂ
  conj_inner_symm x y := inner_conj_symm (e x) (e y)
  re_inner_nonneg x := inner_self_nonneg (𝕜 := ℂ) (x := e x)
  definite x hx := e.injective ((inner_self_eq_zero.mp hx).trans (map_zero e).symm)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]

/-- Recursive `InnerProductSpace.Core ℂ` on `TensorPowerPre n ℌ`. -/
@[instance_reducible]
def innerCore : ∀ n : ℕ, InnerProductSpace.Core ℂ (TensorPowerPre n ℌ)
  | 0 => coreOfLinearEquiv (equivZero ℌ)
  | n + 1 =>
    letI : NormedAddCommGroup (TensorPowerPre n ℌ) := (innerCore n).toNormedAddCommGroup
    letI : InnerProductSpace ℂ (TensorPowerPre n ℌ) := InnerProductSpace.ofCore (innerCore n).toCore
    coreOfLinearEquiv (splitHeadAlg n ℌ)

instance instNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (TensorPowerPre n ℌ) :=
  (innerCore n).toNormedAddCommGroup

instance instInnerProductSpace (n : ℕ) : InnerProductSpace ℂ (TensorPowerPre n ℌ) :=
  InnerProductSpace.ofCore (innerCore n).toCore

lemma inner_zero_def (x y : TensorPowerPre 0 ℌ) :
    ⟪x, y⟫_ℂ = ⟪equivZero ℌ x, equivZero ℌ y⟫_ℂ :=
  rfl

lemma inner_succ_def {n : ℕ} (x y : TensorPowerPre (n + 1) ℌ) :
    ⟪x, y⟫_ℂ = ⟪splitHeadAlg n ℌ x, splitHeadAlg n ℌ y⟫_ℂ :=
  rfl

/-- The inner product on pure tensors is the product of coordinate inner products. -/
@[simp]
theorem inner_tprod {n : ℕ} (x y : Fin n → ℌ) :
    ⟪(tprod x : TensorPowerPre n ℌ), tprod y⟫_ℂ = ∏ i : Fin n, ⟪x i, y i⟫_ℂ := by
  induction n with
  | zero =>
    rw [inner_zero_def, equivZero_tprod, equivZero_tprod]
    simp
  | succ n ih =>
    rw [inner_succ_def, splitHeadAlg_tprod, splitHeadAlg_tprod, TensorProduct.inner_tmul,
      ih (fun i => x i.succ) (fun i => y i.succ), Fin.prod_univ_succ]

@[simp]
theorem norm_tprod {n : ℕ} (x : Fin n → ℌ) :
    ‖(tprod x : TensorPowerPre n ℌ)‖ = ∏ i : Fin n, ‖x i‖ := by
  have h1 : ‖(tprod x : TensorPowerPre n ℌ)‖ ^ 2 = (∏ i : Fin n, ‖x i‖) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_tprod]
    have hprod : (∏ i : Fin n, ⟪x i, x i⟫_ℂ) = (((∏ i : Fin n, ‖x i‖) ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.prod_pow, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hprod]
    exact Complex.ofReal_re _
  nlinarith [norm_nonneg (tprod x : TensorPowerPre n ℌ),
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (x i))]

/-- `equivZero` promoted to a `LinearIsometryEquiv`. -/
def equivZeroₗᵢ (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerPre 0 ℌ ≃ₗᵢ[ℂ] ℂ :=
  (equivZero ℌ).isometryOfInner fun _ _ => rfl

/-- `equivOne` promoted to a `LinearIsometryEquiv`. -/
def equivOneₗᵢ (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerPre 1 ℌ ≃ₗᵢ[ℂ] ℌ :=
  (equivOne ℌ).isometryOfInner fun x y => by
    induction x using TensorPowerPre.induction_on with
    | smul_tprod r a =>
      induction y using TensorPowerPre.induction_on with
      | smul_tprod s b =>
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          equivOne_tprod, equivOne_tprod, inner_tprod]
        simp
      | add y₁ y₂ h₁ h₂ =>
        rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, inner_add_left, inner_add_left, h₁, h₂]

/-- `splitHeadAlg` promoted to a `LinearIsometryEquiv`. -/
def splitHeadPre (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerPre (n + 1) ℌ ≃ₗᵢ[ℂ] ℌ ⊗[ℂ] TensorPowerPre n ℌ :=
  (splitHeadAlg n ℌ).isometryOfInner fun _ _ => rfl

@[simp]
lemma splitHeadPre_tprod (n : ℕ) (x : Fin (n + 1) → ℌ) :
    splitHeadPre n ℌ (tprod x) = x 0 ⊗ₜ[ℂ] tprod (fun i : Fin n => x i.succ) :=
  splitHeadAlg_tprod n x

@[simp]
lemma splitHeadPre_symm_tmul_tprod (n : ℕ) (v : ℌ) (x : Fin n → ℌ) :
    (splitHeadPre n ℌ).symm (v ⊗ₜ[ℂ] tprod x) = tprod (Fin.cons v x) :=
  splitHeadAlg_symm_tmul_tprod n v x

/-- Left insertion `x ↦ f ⊗ x` on `TensorPowerPre`. -/
def insertLeftPre (n : ℕ) (f : ℌ) :
    TensorPowerPre n ℌ →L[ℂ] TensorPowerPre (n + 1) ℌ :=
  (splitHeadPre n ℌ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (TensorProduct.mkL ℂ ℌ (TensorPowerPre n ℌ) f)

@[simp]
lemma insertLeftPre_tprod (n : ℕ) (f : ℌ) (x : Fin n → ℌ) :
    insertLeftPre n f (tprod x) = tprod (Fin.cons f x) := by
  simp [insertLeftPre, TensorProduct.mkL_apply_apply]

lemma norm_insertLeftPre_apply (n : ℕ) (f : ℌ) (x : TensorPowerPre n ℌ) :
    ‖insertLeftPre n f x‖ = ‖f‖ * ‖x‖ := by
  simp [insertLeftPre, TensorProduct.mkL_apply_apply]

lemma norm_insertLeftPre_le (n : ℕ) (f : ℌ) : ‖insertLeftPre n f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => by
    rw [norm_insertLeftPre_apply]

/-- Permutation linear equivalence on `TensorPowerPre n ℌ`. -/
def permAlg (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (σ : Equiv.Perm (Fin n)) : TensorPowerPre n ℌ ≃ₗ[ℂ] TensorPowerPre n ℌ :=
  ((ofPiEquiv n ℌ).symm.trans (PiTensorProduct.reindex ℂ (fun _ => ℌ) σ)).trans (ofPiEquiv n ℌ)

@[simp]
lemma permAlg_tprod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℌ) :
    permAlg n ℌ σ (tprod x) = tprod (x ∘ σ.symm) :=
  PiTensorProduct.reindex_tprod σ x

/-- Permutation unitary on `TensorPowerPre n ℌ`. -/
def permPre (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (σ : Equiv.Perm (Fin n)) : TensorPowerPre n ℌ ≃ₗᵢ[ℂ] TensorPowerPre n ℌ :=
  (permAlg n ℌ σ).isometryOfInner fun x y => by
    induction x using TensorPowerPre.induction_on with
    | smul_tprod r a =>
      induction y using TensorPowerPre.induction_on with
      | smul_tprod s b =>
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          permAlg_tprod, permAlg_tprod, inner_tprod, inner_tprod]
        congr 2
        exact Equiv.prod_comp σ.symm (fun i => ⟪a i, b i⟫_ℂ)
      | add y₁ y₂ h₁ h₂ =>
        rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, inner_add_left, inner_add_left, h₁, h₂]

@[simp]
lemma permPre_tprod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℌ) :
    permPre n ℌ σ (tprod x) = tprod (x ∘ σ.symm) :=
  permAlg_tprod σ x

/-- Functorial action of a bounded linear map `T : ℌ₁ →L[ℂ] ℌ₂` on `TensorPowerPre n`. -/
def mapPre {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] :
    ∀ (n : ℕ) (_T : ℌ₁ →L[ℂ] ℌ₂), TensorPowerPre n ℌ₁ →L[ℂ] TensorPowerPre n ℌ₂
  | 0, _ =>
    (equivZeroₗᵢ ℌ₂).symm.toLinearIsometry.toContinuousLinearMap.comp
      (equivZeroₗᵢ ℌ₁).toLinearIsometry.toContinuousLinearMap
  | n + 1, T =>
    (splitHeadPre n ℌ₂).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((TensorProduct.mapL T (mapPre n T)).comp
        (splitHeadPre n ℌ₁).toLinearIsometry.toContinuousLinearMap)

@[simp]
lemma mapPre_tprod {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (x : Fin n → ℌ₁) :
    mapPre n T (tprod x) = tprod (fun i => T (x i)) := by
  induction n with
  | zero =>
    apply (equivZeroₗᵢ ℌ₂).injective
    simp only [mapPre, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
    change equivZero ℌ₁ (tprod x) = equivZero ℌ₂ (tprod fun i => T (x i))
    rw [equivZero_tprod, equivZero_tprod]
  | succ n ih =>
    apply (splitHeadPre n ℌ₂).injective
    simp only [mapPre, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, splitHeadPre_tprod]
    change T (x 0) ⊗ₜ[ℂ] mapPre n T (tprod (fun i : Fin n => x i.succ)) =
      T (x 0) ⊗ₜ[ℂ] tprod (fun i : Fin n => T (x i.succ))
    rw [ih]

theorem norm_mapPre_le {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    ‖mapPre n T‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp [mapPre]
  | succ n ih =>
    rw [pow_succ']
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [mapPre, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    calc ‖TensorProduct.mapL T (mapPre n T) (splitHeadPre n ℌ₁ x)‖
        ≤ ‖TensorProduct.mapL T (mapPre n T)‖ * ‖splitHeadPre n ℌ₁ x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖T‖ * ‖mapPre n T‖) * ‖x‖ := by
          rw [LinearIsometryEquiv.norm_map]
          gcongr
          exact TensorProduct.norm_mapL_le T (mapPre n T)
      _ ≤ (‖T‖ * ‖T‖ ^ n) * ‖x‖ := by
          gcongr

lemma mapPre_id (n : ℕ) :
    mapPre n (ContinuousLinearMap.id ℂ ℌ) = ContinuousLinearMap.id ℂ (TensorPowerPre n ℌ) := by
  ext x
  induction x using TensorPowerPre.induction_on with
  | smul_tprod r a =>
    rw [map_smul, mapPre_tprod]
    rfl
  | add x₁ x₂ h₁ h₂ =>
    simp only [ContinuousLinearMap.id_apply] at h₁ h₂ ⊢
    rw [map_add, h₁, h₂]

lemma mapPre_comp {ℌ₁ : Type u} {ℌ₂ : Type v} {ℌ₃ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    [NormedAddCommGroup ℌ₃] [InnerProductSpace ℂ ℌ₃]
    (n : ℕ) (S : ℌ₂ →L[ℂ] ℌ₃) (T : ℌ₁ →L[ℂ] ℌ₂) :
    mapPre n (S.comp T) = (mapPre n S).comp (mapPre n T) := by
  ext x
  induction x using TensorPowerPre.induction_on with
  | smul_tprod r a =>
    simp only [ContinuousLinearMap.comp_apply, map_smul, mapPre_tprod]
  | add x₁ x₂ h₁ h₂ =>
    simp only [ContinuousLinearMap.comp_apply] at h₁ h₂ ⊢
    rw [map_add, map_add, map_add, h₁, h₂]

lemma mapPre_smul {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (c : ℂ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    mapPre n (c • T) = (c ^ n) • mapPre n T := by
  ext x
  induction x using TensorPowerPre.induction_on with
  | smul_tprod r a =>
    simp only [smul_apply, map_smul, mapPre_tprod]
    rw [tprod.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_comm]
  | add x₁ x₂ h₁ h₂ =>
    simp only [smul_apply] at h₁ h₂ ⊢
    rw [map_add, map_add, smul_add, h₁, h₂]

lemma mapPre_permPre {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (σ : Equiv.Perm (Fin n)) :
    (mapPre n T).comp (permPre n ℌ₁ σ).toLinearIsometry.toContinuousLinearMap =
      (permPre n ℌ₂ σ).toLinearIsometry.toContinuousLinearMap.comp (mapPre n T) := by
  ext x
  induction x using TensorPowerPre.induction_on with
  | smul_tprod r a =>
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul, permPre_tprod, mapPre_tprod]
    rfl
  | add x₁ x₂ h₁ h₂ =>
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] at h₁ h₂ ⊢
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- Linear isometry lift on `TensorPowerPre n`. -/
def isometryPre {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) :
    TensorPowerPre n ℌ₁ →ₗᵢ[ℂ] TensorPowerPre n ℌ₂ where
  toLinearMap := (mapPre n U.toContinuousLinearMap).toLinearMap
  norm_map' x := by
    change ‖mapPre n U.toContinuousLinearMap x‖ = ‖x‖
    have hinner : ∀ a b : TensorPowerPre n ℌ₁,
        ⟪mapPre n U.toContinuousLinearMap a, mapPre n U.toContinuousLinearMap b⟫_ℂ = ⟪a, b⟫_ℂ := by
      intro a b
      induction a using TensorPowerPre.induction_on with
      | smul_tprod r fa =>
        induction b using TensorPowerPre.induction_on with
        | smul_tprod s fb =>
          rw [map_smul, map_smul, mapPre_tprod, mapPre_tprod,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_tprod, inner_tprod]
          congr 2
          refine Finset.prod_congr rfl fun i _ => ?_
          exact U.inner_map_map (fa i) (fb i)
        | add b₁ b₂ h₁ h₂ =>
          rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
      | add a₁ a₂ h₁ h₂ =>
        rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
    have hsq : ‖mapPre n U.toContinuousLinearMap x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner x x, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    nlinarith [norm_nonneg (mapPre n U.toContinuousLinearMap x), norm_nonneg x]

end TensorPowerPre

/-! ### Completed `n`-particle Hilbert space `TensorPowerHilbert n ℌ` -/

/-- Completed `n`-particle Hilbert space `ℌ^{⊗ n}`. -/
def TensorPowerHilbert (n : ℕ) (ℌ : Type u)
    [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] : Type u :=
  Completion (TensorPowerPre n ℌ)

namespace TensorPowerHilbert

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

instance (n : ℕ) : NormedAddCommGroup (TensorPowerHilbert n ℌ) :=
  inferInstanceAs (NormedAddCommGroup (Completion (TensorPowerPre n ℌ)))

instance (n : ℕ) : InnerProductSpace ℂ (TensorPowerHilbert n ℌ) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (TensorPowerPre n ℌ)))

instance (n : ℕ) : CompleteSpace (TensorPowerHilbert n ℌ) :=
  inferInstanceAs (CompleteSpace (Completion (TensorPowerPre n ℌ)))

/-- Embedding of `TensorPowerPre n ℌ` into `TensorPowerHilbert n ℌ`. -/
def ofPre (n : ℕ) : TensorPowerPre n ℌ →ₗᵢ[ℂ] TensorPowerHilbert n ℌ :=
  Completion.toComplₗᵢ

/-- Pure tensor in `TensorPowerHilbert n ℌ`. -/
def tprodH {n : ℕ} (x : Fin n → ℌ) : TensorPowerHilbert n ℌ :=
  ofPre n (TensorPowerPre.tprod x)

@[simp]
lemma inner_tprodH {n : ℕ} (x y : Fin n → ℌ) :
    ⟪tprodH x, tprodH y⟫_ℂ = ∏ i : Fin n, ⟪x i, y i⟫_ℂ := by
  change ⟪(TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ)),
          (TensorPowerPre.tprod y : Completion (TensorPowerPre n ℌ))⟫_ℂ = _
  rw [Completion.inner_coe, TensorPowerPre.inner_tprod]

@[simp]
lemma norm_tprodH {n : ℕ} (x : Fin n → ℌ) :
    ‖tprodH x‖ = ∏ i : Fin n, ‖x i‖ := by
  change ‖(TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ))‖ = _
  rw [Completion.norm_coe, TensorPowerPre.norm_tprod]

lemma denseRange_ofPre (n : ℕ) : DenseRange (ofPre n (ℌ := ℌ)) :=
  Completion.denseRange_coe

/-- Two continuous linear maps out of `TensorPowerHilbert n ℌ` agree if they agree on all pure
tensors `tprodH x`. -/
theorem ext_tprodH {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : TensorPowerHilbert n ℌ →L[ℂ] E}
    (h : ∀ x : Fin n → ℌ, f (tprodH x) = g (tprodH x)) : f = g := by
  ext z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    change f (ofPre n a) = g (ofPre n a)
    induction a using TensorPowerPre.induction_on with
    | smul_tprod r v =>
      rw [map_smul, map_smul, map_smul]
      exact congrArg (r • ·) (h v)
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂]

/-- `TensorPowerHilbert 0 ℌ ≃ₗᵢ[ℂ] ℂ`. -/
def equivZero (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerHilbert 0 ℌ ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.ofSurjective
    (linearIsometryFromCompletion (TensorPowerPre.equivZeroₗᵢ ℌ).toLinearIsometry)
    (fun c => ⟨ofPre 0 ((TensorPowerPre.equivZeroₗᵢ ℌ).symm c), by
      change linearIsometryFromCompletion (TensorPowerPre.equivZeroₗᵢ ℌ).toLinearIsometry
        ((TensorPowerPre.equivZeroₗᵢ ℌ).symm c : Completion (TensorPowerPre 0 ℌ)) = c
      rw [linearIsometryFromCompletion_coe]
      exact (TensorPowerPre.equivZeroₗᵢ ℌ).apply_symm_apply c⟩)

@[simp]
lemma equivZero_tprodH (x : Fin 0 → ℌ) : equivZero ℌ (tprodH x) = 1 := by
  change linearIsometryFromCompletion (TensorPowerPre.equivZeroₗᵢ ℌ).toLinearIsometry
    (TensorPowerPre.tprod x : Completion (TensorPowerPre 0 ℌ)) = 1
  rw [linearIsometryFromCompletion_coe]
  exact TensorPowerPre.equivZero_tprod x

/-- `TensorPowerHilbert 1 ℌ ≃ₗᵢ[ℂ] ℌ` (when `ℌ` is complete). -/
def equivOne (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] :
    TensorPowerHilbert 1 ℌ ≃ₗᵢ[ℂ] ℌ :=
  LinearIsometryEquiv.ofSurjective
    (linearIsometryFromCompletion (TensorPowerPre.equivOneₗᵢ ℌ).toLinearIsometry)
    (fun v => ⟨ofPre 1 ((TensorPowerPre.equivOneₗᵢ ℌ).symm v), by
      change linearIsometryFromCompletion (TensorPowerPre.equivOneₗᵢ ℌ).toLinearIsometry
        ((TensorPowerPre.equivOneₗᵢ ℌ).symm v : Completion (TensorPowerPre 1 ℌ)) = v
      rw [linearIsometryFromCompletion_coe]
      exact (TensorPowerPre.equivOneₗᵢ ℌ).apply_symm_apply v⟩)

@[simp]
lemma equivOne_tprodH [CompleteSpace ℌ] (x : Fin 1 → ℌ) : equivOne ℌ (tprodH x) = x 0 := by
  change linearIsometryFromCompletion (TensorPowerPre.equivOneₗᵢ ℌ).toLinearIsometry
    (TensorPowerPre.tprod x : Completion (TensorPowerPre 1 ℌ)) = x 0
  rw [linearIsometryFromCompletion_coe]
  exact TensorPowerPre.equivOne_tprod x

/-- Left insertion `ψ ↦ f ⊗ ψ` on `TensorPowerHilbert`. -/
def insertLeft (n : ℕ) (f : ℌ) :
    TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert (n + 1) ℌ :=
  (TensorPowerPre.insertLeftPre n f).completion

@[simp]
lemma insertLeft_tprodH (n : ℕ) (f : ℌ) (x : Fin n → ℌ) :
    insertLeft n f (tprodH x) = tprodH (Fin.cons f x) := by
  change (TensorPowerPre.insertLeftPre n f).completion
    (TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ)) = _
  rw [ContinuousLinearMap.completion_apply_coe, TensorPowerPre.insertLeftPre_tprod]
  rfl

lemma norm_insertLeft_apply (n : ℕ) (f : ℌ) (ψ : TensorPowerHilbert n ℌ) :
    ‖insertLeft n f ψ‖ = ‖f‖ * ‖ψ‖ := by
  induction ψ using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_norm.comp (insertLeft n f).continuous)
      (continuous_const.mul continuous_norm)
  | ih a =>
    change ‖(TensorPowerPre.insertLeftPre n f).completion (a : Completion (TensorPowerPre n ℌ))‖ =
      ‖f‖ * ‖(a : Completion (TensorPowerPre n ℌ))‖
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe,
      TensorPowerPre.norm_insertLeftPre_apply]

lemma norm_insertLeft_le (n : ℕ) (f : ℌ) : ‖insertLeft n f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun ψ => by
    rw [norm_insertLeft_apply]

/-- Head-splitting isometry
`TensorPowerHilbert (n + 1) ℌ ≃ₗᵢ[ℂ] HilbertTensor ℌ (TensorPowerHilbert n ℌ)`. -/
def splitHead (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerHilbert (n + 1) ℌ ≃ₗᵢ[ℂ] HilbertTensor ℌ (TensorPowerHilbert n ℌ) :=
  let e1 : TensorPowerHilbert (n + 1) ℌ ≃ₗᵢ[ℂ] Completion (ℌ ⊗[ℂ] TensorPowerPre n ℌ) :=
    linearIsometryEquivCompletion (TensorPowerPre.splitHeadPre n ℌ)
  let emb : ℌ ⊗[ℂ] TensorPowerPre n ℌ →ₗᵢ[ℂ] ℌ ⊗[ℂ] TensorPowerHilbert n ℌ :=
    TensorProduct.mapIsometry LinearIsometry.id (ofPre n)
  let e2_fwd : Completion (ℌ ⊗[ℂ] TensorPowerPre n ℌ) →ₗᵢ[ℂ]
      Completion (ℌ ⊗[ℂ] TensorPowerHilbert n ℌ) :=
    linearIsometryCompletion emb
  have hsurj : Function.Surjective e2_fwd := by
    have hclosed : IsClosed (Set.range e2_fwd) :=
      e2_fwd.isometry.isUniformInducing.isComplete_range.isClosed
    have hdense : Dense (Set.range e2_fwd) := by
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro z
      induction z using Completion.induction_on with
      | hp => exact isClosed_closure
      | ih w =>
        induction w using TensorProduct.inductionOn with
        | tmul v ψ =>
          induction ψ using Completion.induction_on with
          | hp =>
            have hc : Continuous (fun u : TensorPowerHilbert n ℌ =>
                ((v ⊗ₜ[ℂ] u : ℌ ⊗[ℂ] TensorPowerHilbert n ℌ) :
                  Completion (ℌ ⊗[ℂ] TensorPowerHilbert n ℌ))) :=
              (Completion.continuous_coe (ℌ ⊗[ℂ] TensorPowerHilbert n ℌ)).comp
                (TensorProduct.mkL ℂ ℌ _ v).continuous
            exact isClosed_closure.preimage hc
          | ih a =>
            refine subset_closure
              ⟨((v ⊗ₜ[ℂ] a : ℌ ⊗[ℂ] TensorPowerPre n ℌ) :
                Completion (ℌ ⊗[ℂ] TensorPowerPre n ℌ)), ?_⟩
            change linearIsometryCompletion emb
              ((v ⊗ₜ[ℂ] a : ℌ ⊗[ℂ] TensorPowerPre n ℌ) : Completion _) = _
            rw [linearIsometryCompletion_coe]
            rfl
        | add w₁ w₂ h₁ h₂ =>
          have hsub : Set.range e2_fwd = (LinearMap.range e2_fwd.toLinearMap : Set _) := rfl
          rw [hsub] at h₁ h₂ ⊢
          have hmem : ∀ y, y ∈ closure (LinearMap.range e2_fwd.toLinearMap : Set _) ↔
              y ∈ (LinearMap.range e2_fwd.toLinearMap).topologicalClosure := fun _ => Iff.rfl
          rw [hmem] at h₁ h₂ ⊢
          simpa only [Completion.coe_add] using Submodule.add_mem _ h₁ h₂
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]
  e1.trans (LinearIsometryEquiv.ofSurjective e2_fwd hsurj)

@[simp]
lemma splitHead_tprodH (n : ℕ) (x : Fin (n + 1) → ℌ) :
    splitHead n ℌ (tprodH x) =
      ((x 0 ⊗ₜ[ℂ] tprodH (fun i : Fin n => x i.succ) : ℌ ⊗[ℂ] TensorPowerHilbert n ℌ) :
        Completion (ℌ ⊗[ℂ] TensorPowerHilbert n ℌ)) := by
  change linearIsometryCompletion _ (linearIsometryEquivCompletion (TensorPowerPre.splitHeadPre n ℌ)
    (TensorPowerPre.tprod x : Completion (TensorPowerPre (n + 1) ℌ))) = _
  rw [linearIsometryEquivCompletion_coe, TensorPowerPre.splitHeadPre_tprod,
    linearIsometryCompletion_coe]
  rfl

/-- Functorial action of a bounded linear map `T : ℌ₁ →L[ℂ] ℌ₂` on `TensorPowerHilbert n`. -/
def map {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    TensorPowerHilbert n ℌ₁ →L[ℂ] TensorPowerHilbert n ℌ₂ :=
  (TensorPowerPre.mapPre n T).completion

@[simp]
lemma map_tprodH {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (x : Fin n → ℌ₁) :
    map n T (tprodH x) = tprodH (fun i => T (x i)) := by
  change (TensorPowerPre.mapPre n T).completion
    (TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ₁)) = _
  rw [ContinuousLinearMap.completion_apply_coe, TensorPowerPre.mapPre_tprod]
  rfl

theorem norm_map_le {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    ‖map n T‖ ≤ ‖T‖ ^ n :=
  (norm_completion_le _).trans (TensorPowerPre.norm_mapPre_le n T)

@[simp]
lemma map_id (n : ℕ) :
    map n (ContinuousLinearMap.id ℂ ℌ) = ContinuousLinearMap.id ℂ (TensorPowerHilbert n ℌ) :=
  ext_tprodH fun x => by simp

lemma map_comp {ℌ₁ : Type u} {ℌ₂ : Type v} {ℌ₃ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    [NormedAddCommGroup ℌ₃] [InnerProductSpace ℂ ℌ₃]
    (n : ℕ) (S : ℌ₂ →L[ℂ] ℌ₃) (T : ℌ₁ →L[ℂ] ℌ₂) :
    map n (S.comp T) = (map n S).comp (map n T) :=
  ext_tprodH fun x => by simp

lemma map_smul {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (c : ℂ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    map n (c • T) = (c ^ n) • map n T := by
  change (TensorPowerPre.mapPre n (c • T)).completion = (c ^ n) • (TensorPowerPre.mapPre n T).completion
  rw [TensorPowerPre.mapPre_smul]
  ext z
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((c ^ n) • TensorPowerPre.mapPre n T).completion.continuous
      ((c ^ n) • (TensorPowerPre.mapPre n T).completion).continuous
  | ih a =>
    simp only [ContinuousLinearMap.completion_apply_coe, smul_apply, Completion.coe_smul]

/-- Functorial linear isometry lift on `TensorPowerHilbert n`. -/
def mapIsometry {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) :
    TensorPowerHilbert n ℌ₁ →ₗᵢ[ℂ] TensorPowerHilbert n ℌ₂ :=
  linearIsometryCompletion (TensorPowerPre.isometryPre n U)

@[simp]
lemma mapIsometry_tprodH {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) (x : Fin n → ℌ₁) :
    mapIsometry n U (tprodH x) = tprodH (fun i => U (x i)) := by
  change linearIsometryCompletion (TensorPowerPre.isometryPre n U)
    (TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ₁)) = _
  rw [linearIsometryCompletion_coe]
  exact congrArg (ofPre n) (TensorPowerPre.mapPre_tprod n U.toContinuousLinearMap x)

/-- Functorial unitary lift on `TensorPowerHilbert n`. -/
def mapUnitary {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) :
    TensorPowerHilbert n ℌ₁ ≃ₗᵢ[ℂ] TensorPowerHilbert n ℌ₂ :=
  LinearIsometryEquiv.ofLinearIsometry
    (mapIsometry n U.toLinearIsometry)
    (mapIsometry n U.symm.toLinearIsometry)
    (by
      have h : (mapIsometry n U.toLinearIsometry).toContinuousLinearMap.comp
          (mapIsometry n U.symm.toLinearIsometry).toContinuousLinearMap =
          ContinuousLinearMap.id ℂ _ :=
        ext_tprodH fun x => by simp
      ext z
      exact congrArg (fun f => f z) h)
    (by
      have h : (mapIsometry n U.symm.toLinearIsometry).toContinuousLinearMap.comp
          (mapIsometry n U.toLinearIsometry).toContinuousLinearMap =
          ContinuousLinearMap.id ℂ _ :=
        ext_tprodH fun x => by simp
      ext z
      exact congrArg (fun f => f z) h)

@[simp]
lemma mapUnitary_tprodH {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (x : Fin n → ℌ₁) :
    mapUnitary n U (tprodH x) = tprodH (fun i => U (x i)) :=
  mapIsometry_tprodH n U.toLinearIsometry x

end TensorPowerHilbert

/-! ### Permutation representation, symmetrization projection, and `SymHilbert n ℌ` -/

section SymmetricSector

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Extend a permutation `τ` of `Fin n` to a permutation of `Fin (n + 1)` fixing `0`. -/
def extendPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (τ i).succ)
  invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
  left_inv i := Fin.cases rfl (fun j => by simp) i
  right_inv i := Fin.cases rfl (fun j => by simp) i

@[simp] lemma extendPerm_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) : extendPerm τ 0 = 0 := rfl
@[simp] lemma extendPerm_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm τ i.succ = (τ i).succ := rfl
@[simp] lemma extendPerm_symm_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (extendPerm τ).symm 0 = 0 := rfl
@[simp] lemma extendPerm_symm_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (extendPerm τ).symm i.succ = (τ.symm i).succ := rfl

/-- Permutation unitary `σ ∈ S_n` on `TensorPowerHilbert n ℌ`. -/
def permUnitary (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
    (σ : Equiv.Perm (Fin n)) :
    TensorPowerHilbert n ℌ ≃ₗᵢ[ℂ] TensorPowerHilbert n ℌ :=
  linearIsometryEquivCompletion (TensorPowerPre.permPre n ℌ σ)

@[simp]
lemma permUnitary_tprodH {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℌ) :
    permUnitary n ℌ σ (TensorPowerHilbert.tprodH x) = TensorPowerHilbert.tprodH (x ∘ σ.symm) := by
  change linearIsometryEquivCompletion (TensorPowerPre.permPre n ℌ σ)
    (TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ)) = _
  rw [linearIsometryEquivCompletion_coe, TensorPowerPre.permPre_tprod]
  rfl

@[simp]
lemma permUnitary_one (n : ℕ) :
    (permUnitary n ℌ 1).toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ :=
  TensorPowerHilbert.ext_tprodH fun x => by
    simp only [LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, permUnitary_tprodH,
      ContinuousLinearMap.id_apply]
    rfl

lemma permUnitary_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (permUnitary n ℌ (σ * τ)).toLinearIsometry.toContinuousLinearMap =
      (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap.comp
        (permUnitary n ℌ τ).toLinearIsometry.toContinuousLinearMap :=
  TensorPowerHilbert.ext_tprodH fun x => by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, permUnitary_tprodH]
    rfl

lemma permUnitary_adjoint (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ContinuousLinearMap.adjoint (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap =
      (permUnitary n ℌ σ⁻¹).toLinearIsometry.toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  calc ⟪permUnitary n ℌ σ⁻¹ x, y⟫_ℂ
      = ⟪permUnitary n ℌ σ (permUnitary n ℌ σ⁻¹ x), permUnitary n ℌ σ y⟫_ℂ :=
        ((permUnitary n ℌ σ).inner_map_map _ _).symm
    _ = ⟪x, permUnitary n ℌ σ y⟫_ℂ := by
        have h : permUnitary n ℌ σ (permUnitary n ℌ σ⁻¹ x) = x := by
          have h1 := congrArg (fun f => f x) (permUnitary_mul (ℌ := ℌ) n σ σ⁻¹).symm
          simp only [mul_inv_cancel, permUnitary_one, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry] at h1
          exact h1
        rw [h]

lemma map_comp_permUnitary {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (σ : Equiv.Perm (Fin n)) :
    (TensorPowerHilbert.map n T).comp (permUnitary n ℌ₁ σ).toLinearIsometry.toContinuousLinearMap =
      (permUnitary n ℌ₂ σ).toLinearIsometry.toContinuousLinearMap.comp
        (TensorPowerHilbert.map n T) :=
  TensorPowerHilbert.ext_tprodH fun x => by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, permUnitary_tprodH, TensorPowerHilbert.map_tprodH]
    rfl

/-- Orthogonal symmetrization projection `P_sym = (n!)⁻¹ ∑_{σ ∈ S_n} permUnitary σ`. -/
def symProj (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
  ((Nat.factorial n : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap

lemma symProj_apply (n : ℕ) (ψ : TensorPowerHilbert n ℌ) :
    symProj n ℌ ψ = ((Nat.factorial n : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), permUnitary n ℌ σ ψ := by
  simp [symProj]

lemma permUnitary_comp_symProj (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    (permUnitary n ℌ τ).toLinearIsometry.toContinuousLinearMap.comp (symProj n ℌ) =
      symProj n ℌ := by
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, symProj_apply, map_smul, map_sum]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      permUnitary n ℌ τ (permUnitary n ℌ σ ψ) = permUnitary n ℌ (τ * σ) ψ := fun σ => by
    have := congrArg (fun f => f ψ) (permUnitary_mul (ℌ := ℌ) n τ σ).symm
    simpa using this
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => permUnitary n ℌ σ ψ)

lemma symProj_comp_permUnitary (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    (symProj n ℌ).comp (permUnitary n ℌ τ).toLinearIsometry.toContinuousLinearMap =
      symProj n ℌ := by
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, symProj_apply]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      permUnitary n ℌ σ (permUnitary n ℌ τ ψ) = permUnitary n ℌ (σ * τ) ψ := fun σ => by
    have := congrArg (fun f => f ψ) (permUnitary_mul (ℌ := ℌ) n σ τ).symm
    simpa using this
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => permUnitary n ℌ σ ψ)

@[simp]
theorem symProj_comp_symProj (n : ℕ) :
    (symProj n ℌ).comp (symProj n ℌ) = symProj n ℌ := by
  ext ψ
  change symProj n ℌ (symProj n ℌ ψ) = symProj n ℌ ψ
  conv_lhs => rw [symProj_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      permUnitary n ℌ σ (symProj n ℌ ψ) = symProj n ℌ ψ :=
    fun σ => congrArg (fun f => f ψ) (permUnitary_comp_symProj n σ)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

@[simp]
theorem symProj_adjoint (n : ℕ) :
    ContinuousLinearMap.adjoint (symProj n ℌ) = symProj n ℌ := by
  simp only [symProj, map_smulₛₗ, map_sum, permUnitary_adjoint]
  have hconj : (starRingEnd ℂ) ((Nat.factorial n : ℂ)⁻¹) = ((Nat.factorial n : ℂ)⁻¹) := by
    simp
  rw [hconj]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ => (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap)

theorem norm_symProj_le (n : ℕ) : ‖symProj n ℌ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul, symProj_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ σ : Equiv.Perm (Fin n), permUnitary n ℌ σ ψ‖ ≤
      (Nat.factorial n : ℝ) * ‖ψ‖ := by
    calc ‖∑ σ : Equiv.Perm (Fin n), permUnitary n ℌ σ ψ‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖permUnitary n ℌ σ ψ‖ := norm_sum_le _ _
      _ = ∑ _σ : Equiv.Perm (Fin n), ‖ψ‖ := by
          refine Finset.sum_congr rfl fun σ _ => (permUnitary n ℌ σ).norm_map ψ
      _ = (Nat.factorial n : ℝ) * ‖ψ‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  calc (Nat.factorial n : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin n), permUnitary n ℌ σ ψ‖
      ≤ (Nat.factorial n : ℝ)⁻¹ * ((Nat.factorial n : ℝ) * ‖ψ‖) := by gcongr
    _ = ‖ψ‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

lemma map_comp_symProj {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    (TensorPowerHilbert.map n T).comp (symProj n ℌ₁) =
      (symProj n ℌ₂).comp (TensorPowerHilbert.map n T) := by
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, symProj_apply, map_smul, map_sum]
  congr 2
  ext σ
  exact congrArg (fun f => f ψ) (map_comp_permUnitary n T σ)

/-- The closed symmetric `n`-particle submodule `range (symProj n ℌ)`. -/
def symSubmodule (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    Submodule ℂ (TensorPowerHilbert n ℌ) :=
  LinearMap.range (symProj n ℌ).toLinearMap

lemma mem_symSubmodule_iff {n : ℕ} {ψ : TensorPowerHilbert n ℌ} :
    ψ ∈ symSubmodule n ℌ ↔ symProj n ℌ ψ = ψ := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact congrArg (fun f => f φ) (symProj_comp_symProj n)
  · intro h
    exact ⟨ψ, h⟩

lemma mem_symSubmodule_iff_forall_perm {n : ℕ} {ψ : TensorPowerHilbert n ℌ} :
    ψ ∈ symSubmodule n ℌ ↔ ∀ σ : Equiv.Perm (Fin n), permUnitary n ℌ σ ψ = ψ := by
  rw [mem_symSubmodule_iff]
  constructor
  · intro h σ
    rw [← h]
    exact congrArg (fun f => f ψ) (permUnitary_comp_symProj n σ)
  · intro h
    rw [symProj_apply]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

lemma isClosed_symSubmodule (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    IsClosed (symSubmodule n ℌ : Set (TensorPowerHilbert n ℌ)) := by
  have heq : (symSubmodule n ℌ : Set (TensorPowerHilbert n ℌ)) =
      {ψ | symProj n ℌ ψ = ψ} := by
    ext ψ
    exact mem_symSubmodule_iff
  rw [heq]
  exact isClosed_eq (symProj n ℌ).continuous continuous_id

/-- The symmetric `n`-particle Hilbert space `ℌ^{⊗_s n}`. -/
def SymHilbert (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] : Type u :=
  symSubmodule n ℌ

namespace SymHilbert

instance (n : ℕ) : NormedAddCommGroup (SymHilbert n ℌ) :=
  inferInstanceAs (NormedAddCommGroup (symSubmodule n ℌ))

instance (n : ℕ) : InnerProductSpace ℂ (SymHilbert n ℌ) :=
  inferInstanceAs (InnerProductSpace ℂ (symSubmodule n ℌ))

instance (n : ℕ) : CompleteSpace (SymHilbert n ℌ) :=
  (isClosed_symSubmodule n ℌ).completeSpace_coe

/-- Isometric inclusion `SymHilbert n ℌ →ₗᵢ[ℂ] TensorPowerHilbert n ℌ`. -/
def toTensor (n : ℕ) : SymHilbert n ℌ →ₗᵢ[ℂ] TensorPowerHilbert n ℌ :=
  (symSubmodule n ℌ).subtypeₗᵢ

/-- Orthogonal projection `TensorPowerHilbert n ℌ →L[ℂ] SymHilbert n ℌ`. -/
def ofTensor (n : ℕ) : TensorPowerHilbert n ℌ →L[ℂ] SymHilbert n ℌ :=
  (symProj n ℌ).codRestrict (symSubmodule n ℌ) fun ψ => ⟨ψ, rfl⟩

@[simp]
lemma toTensor_ofTensor (n : ℕ) (ψ : TensorPowerHilbert n ℌ) :
    toTensor n (ofTensor n ψ) = symProj n ℌ ψ :=
  rfl

@[simp]
lemma symProj_toTensor (n : ℕ) (ψ : SymHilbert n ℌ) :
    symProj n ℌ (toTensor n ψ) = toTensor n ψ :=
  mem_symSubmodule_iff.mp ψ.2

@[simp]
lemma ofTensor_toTensor (n : ℕ) (ψ : SymHilbert n ℌ) :
    ofTensor n (toTensor n ψ) = ψ :=
  Subtype.ext (symProj_toTensor n ψ)

lemma norm_ofTensor_le (n : ℕ) : ‖ofTensor n (ℌ := ℌ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  change ‖symProj n ℌ ψ‖ ≤ ‖ψ‖
  exact (ContinuousLinearMap.le_opNorm (symProj n ℌ) ψ).trans
    (mul_le_of_le_one_left (norm_nonneg ψ) (norm_symProj_le n))

lemma ofTensor_adjoint (n : ℕ) :
    ContinuousLinearMap.adjoint (ofTensor n (ℌ := ℌ)) = (toTensor n).toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ψ φ
  change ⟪toTensor n ψ, φ⟫_ℂ = ⟪toTensor n ψ, symProj n ℌ φ⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, symProj_adjoint, symProj_toTensor]

lemma toTensor_adjoint (n : ℕ) :
    ContinuousLinearMap.adjoint (toTensor n (ℌ := ℌ)).toContinuousLinearMap = ofTensor n := by
  rw [← ofTensor_adjoint, ContinuousLinearMap.adjoint_adjoint]

lemma inner_ofTensor_right {n : ℕ} (ψ : SymHilbert n ℌ) (φ : TensorPowerHilbert n ℌ) :
    ⟪ψ, ofTensor n φ⟫_ℂ = ⟪toTensor n ψ, φ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ofTensor_adjoint]
  rfl

lemma inner_ofTensor_left {n : ℕ} (φ : TensorPowerHilbert n ℌ) (ψ : SymHilbert n ℌ) :
    ⟪ofTensor n φ, ψ⟫_ℂ = ⟪φ, toTensor n ψ⟫_ℂ := by
  rw [← inner_conj_symm, inner_ofTensor_right, inner_conj_symm]

/-- Symmetrized pure tensor `P_sym (v_0 ⊗ ⋯ ⊗ v_{n-1}) ∈ SymHilbert n ℌ`. -/
def symTprod {n : ℕ} (x : Fin n → ℌ) : SymHilbert n ℌ :=
  ofTensor n (TensorPowerHilbert.tprodH x)

/-- Symmetric tensor power `f^{⊗ n} ∈ SymHilbert n ℌ`. -/
def symPow (n : ℕ) (f : ℌ) : SymHilbert n ℌ :=
  ⟨TensorPowerHilbert.tprodH (fun _ : Fin n => f),
    mem_symSubmodule_iff_forall_perm.mpr fun σ => by
      rw [permUnitary_tprodH]
      rfl⟩

@[simp]
lemma toTensor_symPow (n : ℕ) (f : ℌ) :
    toTensor n (symPow n f) = TensorPowerHilbert.tprodH (fun _ : Fin n => f) :=
  rfl

lemma symTprod_const (n : ℕ) (f : ℌ) : symTprod (fun _ : Fin n => f) = symPow n f :=
  Subtype.ext (symProj_toTensor n (symPow n f))

@[simp]
lemma inner_symPow (n : ℕ) (f g : ℌ) :
    ⟪symPow n f, symPow n g⟫_ℂ = ⟪f, g⟫_ℂ ^ n := by
  change ⟪TensorPowerHilbert.tprodH (fun _ : Fin n => f),
          TensorPowerHilbert.tprodH (fun _ : Fin n => g)⟫_ℂ = _
  rw [TensorPowerHilbert.inner_tprodH, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

@[simp]
lemma norm_symPow (n : ℕ) (f : ℌ) : ‖symPow n f‖ = ‖f‖ ^ n := by
  change ‖TensorPowerHilbert.tprodH (fun _ : Fin n => f)‖ = _
  rw [TensorPowerHilbert.norm_tprodH, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

@[simp]
lemma symPow_smul (n : ℕ) (c : ℂ) (f : ℌ) :
    symPow n (c • f) = (c ^ n) • symPow n f := by
  apply Subtype.ext
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (fun _ : Fin n => c • f)) =
    (c ^ n) • TensorPowerHilbert.ofPre n (TensorPowerPre.tprod (fun _ : Fin n => f))
  rw [TensorPowerPre.tprod.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_smul]

lemma symTprod_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℌ) :
    symTprod (x ∘ σ) = symTprod x := by
  apply Subtype.ext
  change symProj n ℌ (TensorPowerHilbert.tprodH (x ∘ σ)) =
    symProj n ℌ (TensorPowerHilbert.tprodH x)
  have h := congrArg (fun f => f (TensorPowerHilbert.tprodH x))
    (symProj_comp_permUnitary (ℌ := ℌ) n σ⁻¹)
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, permUnitary_tprodH, Equiv.Perm.inv_def,
    Equiv.symm_symm] using h

lemma inner_symTprod {n : ℕ} (x y : Fin n → ℌ) :
    ⟪symTprod x, symTprod y⟫_ℂ =
      ((Nat.factorial n : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ⟪x i, y (σ i)⟫_ℂ := by
  rw [symTprod, inner_ofTensor_left]
  change ⟪TensorPowerHilbert.tprodH x, symProj n ℌ (TensorPowerHilbert.tprodH y)⟫_ℂ = _
  rw [symProj_apply, inner_smul_right, inner_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [permUnitary_tprodH, TensorPowerHilbert.inner_tprodH]
  rfl

/-- Two continuous linear maps out of `SymHilbert n ℌ` agree if they agree on all `symTprod x`. -/
theorem ext_symTprod {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : SymHilbert n ℌ →L[ℂ] E}
    (h : ∀ x : Fin n → ℌ, f (symTprod x) = g (symTprod x)) : f = g := by
  have hcomp : f.comp (ofTensor n) = g.comp (ofTensor n) :=
    TensorPowerHilbert.ext_tprodH fun x => h x
  ext ψ
  have := congrArg (fun k => k (toTensor n ψ)) hcomp
  simpa using this

/-- `SymHilbert 0 ℌ ≃ₗᵢ[ℂ] ℂ`. -/
def equivZero (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    SymHilbert 0 ℌ ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.ofSurjective
    ((TensorPowerHilbert.equivZero ℌ).toLinearIsometry.comp (toTensor 0))
    (fun c => ⟨c • symPow 0 (0 : ℌ), by
      change TensorPowerHilbert.equivZero ℌ (toTensor 0 (c • symPow 0 (0 : ℌ))) = c
      rw [map_smul, map_smul, toTensor_symPow, TensorPowerHilbert.equivZero_tprodH, smul_eq_mul,
        mul_one]⟩)

@[simp]
lemma equivZero_symPow (f : ℌ) : equivZero ℌ (symPow 0 f) = 1 :=
  TensorPowerHilbert.equivZero_tprodH _

/-- Vacuum vector in the 0-particle sector `SymHilbert 0 ℌ`. -/
def vacuumZero (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] : SymHilbert 0 ℌ :=
  (equivZero ℌ).symm 1

@[simp]
lemma equivZero_vacuumZero : equivZero ℌ (vacuumZero ℌ) = 1 :=
  (equivZero ℌ).apply_symm_apply 1

@[simp]
lemma norm_vacuumZero : ‖vacuumZero ℌ‖ = 1 := by
  rw [vacuumZero, LinearIsometryEquiv.norm_map, norm_one]

@[simp]
lemma symPow_zero_eq_vacuumZero (f : ℌ) : symPow 0 f = vacuumZero ℌ := by
  apply (equivZero ℌ).injective
  simp

/-- `SymHilbert 1 ℌ ≃ₗᵢ[ℂ] ℌ` (when `ℌ` is complete). -/
def equivOne (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] :
    SymHilbert 1 ℌ ≃ₗᵢ[ℂ] ℌ :=
  LinearIsometryEquiv.ofSurjective
    ((TensorPowerHilbert.equivOne ℌ).toLinearIsometry.comp (toTensor 1))
    (fun v => ⟨symPow 1 v, by
      change TensorPowerHilbert.equivOne ℌ (toTensor 1 (symPow 1 v)) = v
      rw [toTensor_symPow, TensorPowerHilbert.equivOne_tprodH]⟩)

@[simp]
lemma equivOne_symPow [CompleteSpace ℌ] (f : ℌ) : equivOne ℌ (symPow 1 f) = f :=
  TensorPowerHilbert.equivOne_tprodH _

@[simp]
lemma equivOne_symm [CompleteSpace ℌ] (f : ℌ) : (equivOne ℌ).symm f = symPow 1 f := by
  apply (equivOne ℌ).injective
  simp

/-- Functorial action of a bounded linear map `T : ℌ₁ →L[ℂ] ℌ₂` on `SymHilbert n`. -/
def map {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    SymHilbert n ℌ₁ →L[ℂ] SymHilbert n ℌ₂ :=
  ((TensorPowerHilbert.map n T).comp (toTensor n).toContinuousLinearMap).codRestrict
    (symSubmodule n ℌ₂) fun ψ => by
      rw [mem_symSubmodule_iff]
      change symProj n ℌ₂ (TensorPowerHilbert.map n T (toTensor n ψ)) =
        TensorPowerHilbert.map n T (toTensor n ψ)
      rw [← ContinuousLinearMap.comp_apply, ← map_comp_symProj, ContinuousLinearMap.comp_apply,
        symProj_toTensor]

@[simp]
lemma toTensor_map {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (ψ : SymHilbert n ℌ₁) :
    toTensor n (map n T ψ) = TensorPowerHilbert.map n T (toTensor n ψ) :=
  rfl

@[simp]
lemma map_symTprod {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (x : Fin n → ℌ₁) :
    map n T (symTprod x) = symTprod (fun i => T (x i)) := by
  apply Subtype.ext
  change TensorPowerHilbert.map n T (symProj n ℌ₁ (TensorPowerHilbert.tprodH x)) =
    symProj n ℌ₂ (TensorPowerHilbert.tprodH (fun i => T (x i)))
  rw [← ContinuousLinearMap.comp_apply, map_comp_symProj, ContinuousLinearMap.comp_apply,
    TensorPowerHilbert.map_tprodH]

@[simp]
lemma map_symPow {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) (f : ℌ₁) :
    map n T (symPow n f) = symPow n (T f) := by
  apply Subtype.ext
  exact TensorPowerHilbert.map_tprodH n T (fun _ => f)

theorem norm_map_le {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    ‖map n T‖ ≤ ‖T‖ ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  change ‖TensorPowerHilbert.map n T (toTensor n ψ)‖ ≤ ‖T‖ ^ n * ‖ψ‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (TensorPowerHilbert.norm_map_le n T) (norm_nonneg ψ))

@[simp]
lemma map_id (n : ℕ) :
    map n (ContinuousLinearMap.id ℂ ℌ) = ContinuousLinearMap.id ℂ (SymHilbert n ℌ) :=
  ext_symTprod fun x => by simp

lemma map_comp {ℌ₁ : Type u} {ℌ₂ : Type v} {ℌ₃ : Type*}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    [NormedAddCommGroup ℌ₃] [InnerProductSpace ℂ ℌ₃]
    (n : ℕ) (S : ℌ₂ →L[ℂ] ℌ₃) (T : ℌ₁ →L[ℂ] ℌ₂) :
    map n (S.comp T) = (map n S).comp (map n T) :=
  ext_symTprod fun x => by simp

lemma map_smul {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (c : ℂ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    map n (c • T) = (c ^ n) • map n T := by
  ext ψ
  apply Subtype.ext
  change TensorPowerHilbert.map n (c • T) (toTensor n ψ) =
    (c ^ n) • TensorPowerHilbert.map n T (toTensor n ψ)
  rw [TensorPowerHilbert.map_smul]
  rfl

lemma map_adjoint {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (n : ℕ) (T : ℌ₁ →L[ℂ] ℌ₂) :
    ContinuousLinearMap.adjoint (map n T) = map n (ContinuousLinearMap.adjoint T) := by
  refine ext_symTprod fun y => ?_
  refine ext_inner_right ℂ fun z => ?_
  have hclm : innerSL ℂ (ContinuousLinearMap.adjoint (map n T) (symTprod y)) =
      innerSL ℂ (map n (ContinuousLinearMap.adjoint T) (symTprod y)) := by
    refine ext_symTprod fun x => ?_
    simp only [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, map_symTprod,
      inner_symTprod]
  exact congrArg (fun f => f z) hclm

/-- Functorial linear isometry lift on `SymHilbert n`. -/
def mapIsometry {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ →ₗᵢ[ℂ] ℌ₂) :
    SymHilbert n ℌ₁ →ₗᵢ[ℂ] SymHilbert n ℌ₂ where
  toLinearMap := (map n U.toContinuousLinearMap).toLinearMap
  norm_map' ψ := by
    change ‖TensorPowerHilbert.map n U.toContinuousLinearMap (toTensor n ψ)‖ = ‖toTensor n ψ‖
    have hEq : TensorPowerHilbert.map n U.toContinuousLinearMap =
        (TensorPowerHilbert.mapIsometry n U).toContinuousLinearMap :=
      TensorPowerHilbert.ext_tprodH fun x => by simp
    rw [hEq]
    exact (TensorPowerHilbert.mapIsometry n U).norm_map _

/-- Functorial unitary lift on `SymHilbert n`. -/
def mapUnitary {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) :
    SymHilbert n ℌ₁ ≃ₗᵢ[ℂ] SymHilbert n ℌ₂ :=
  LinearIsometryEquiv.ofLinearIsometry
    (mapIsometry n U.toLinearIsometry)
    (mapIsometry n U.symm.toLinearIsometry)
    (by
      have h : (map n U.toLinearIsometry.toContinuousLinearMap).comp
          (map n U.symm.toLinearIsometry.toContinuousLinearMap) =
          ContinuousLinearMap.id ℂ _ := by
        rw [← map_comp]
        have hU : U.toLinearIsometry.toContinuousLinearMap.comp
            U.symm.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ := by
          ext v; simp
        rw [hU, map_id]
      ext ψ; exact congrArg (fun f => f ψ) h)
    (by
      have h : (map n U.symm.toLinearIsometry.toContinuousLinearMap).comp
          (map n U.toLinearIsometry.toContinuousLinearMap) =
          ContinuousLinearMap.id ℂ _ := by
        rw [← map_comp]
        have hU : U.symm.toLinearIsometry.toContinuousLinearMap.comp
            U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ := by
          ext v; simp
        rw [hU, map_id]
      ext ψ; exact congrArg (fun f => f ψ) h)

@[simp]
lemma mapUnitary_symPow {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]
    (n : ℕ) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    mapUnitary n U (symPow n f) = symPow n (U f) :=
  map_symPow n U.toLinearIsometry.toContinuousLinearMap f

/-- Restricted head-splitting linear isometry
`SymHilbert (n + 1) ℌ →ₗᵢ[ℂ] HilbertTensor ℌ (SymHilbert n ℌ)`. -/
def splitHead (n : ℕ) (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    SymHilbert (n + 1) ℌ →ₗᵢ[ℂ] HilbertTensor ℌ (SymHilbert n ℌ) :=
  let projTail : HilbertTensor ℌ (TensorPowerHilbert n ℌ) →L[ℂ]
      HilbertTensor ℌ (SymHilbert n ℌ) :=
    HilbertTensor.lTensor ℌ (ofTensor n)
  let inclTail : HilbertTensor ℌ (SymHilbert n ℌ) →ₗᵢ[ℂ]
      HilbertTensor ℌ (TensorPowerHilbert n ℌ) :=
    HilbertTensor.mapIsometry LinearIsometry.id (toTensor n)
  { toLinearMap := (projTail.comp
      ((TensorPowerHilbert.splitHead n ℌ).toLinearIsometry.toContinuousLinearMap.comp
        (toTensor (n + 1)).toContinuousLinearMap)).toLinearMap
    norm_map' ψ := by
      have hfix : inclTail (projTail (TensorPowerHilbert.splitHead n ℌ (toTensor (n + 1) ψ))) =
          TensorPowerHilbert.splitHead n ℌ (toTensor (n + 1) ψ) := by
        have hcomp :
            (inclTail.toContinuousLinearMap.comp projTail).comp
              ((TensorPowerHilbert.splitHead n ℌ).toLinearIsometry.toContinuousLinearMap.comp
                (symProj (n + 1) ℌ)) =
            (TensorPowerHilbert.splitHead n ℌ).toLinearIsometry.toContinuousLinearMap.comp
              (symProj (n + 1) ℌ) := by
          refine TensorPowerHilbert.ext_tprodH fun x => ?_
          simp only [ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, symProj_apply]
          rw [_root_.map_smul, _root_.map_smul, _root_.map_smul,
            map_sum, map_sum, map_sum]
          congr 1
          have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
              inclTail (projTail (TensorPowerHilbert.splitHead n ℌ
                (permUnitary (n + 1) ℌ σ (TensorPowerHilbert.tprodH x)))) =
              ((Nat.factorial n : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin n),
                TensorPowerHilbert.splitHead n ℌ
                  (permUnitary (n + 1) ℌ (extendPerm τ * σ) (TensorPowerHilbert.tprodH x)) := by
            intro σ
            rw [permUnitary_tprodH, TensorPowerHilbert.splitHead_tprodH]
            change inclTail (projTail (tmulHilbert (x (σ.symm 0))
              (TensorPowerHilbert.tprodH (fun i => x (σ.symm i.succ))))) = _
            rw [HilbertTensor.lTensor_tmulHilbert, HilbertTensor.mapIsometry_tmulHilbert]
            change ((x (σ.symm 0) ⊗ₜ[ℂ] symProj n ℌ
              (TensorPowerHilbert.tprodH (fun i => x (σ.symm i.succ))) :
                ℌ ⊗[ℂ] TensorPowerHilbert n ℌ) : Completion (ℌ ⊗[ℂ] TensorPowerHilbert n ℌ)) = _
            rw [symProj_apply, TensorProduct.tmul_smul, TensorProduct.tmul_sum,
              Completion.coe_smul]
            congr 1
            change (Completion.toComplL (S := ℂ))
              (∑ τ : Equiv.Perm (Fin n),
                x (σ.symm 0) ⊗ₜ[ℂ]
                  permUnitary n ℌ τ (TensorPowerHilbert.tprodH (fun i => x (σ.symm i.succ)))) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [permUnitary_tprodH, permUnitary_tprodH, TensorPowerHilbert.splitHead_tprodH]
            rfl
          simp_rw [hterm]
          rw [← Finset.smul_sum, Finset.sum_comm]
          have hinner : ∀ τ : Equiv.Perm (Fin n),
              ∑ σ : Equiv.Perm (Fin (n + 1)),
                TensorPowerHilbert.splitHead n ℌ
                  (permUnitary (n + 1) ℌ (extendPerm τ * σ)
                    (TensorPowerHilbert.tprodH x)) =
              ∑ σ : Equiv.Perm (Fin (n + 1)),
                TensorPowerHilbert.splitHead n ℌ
                  (permUnitary (n + 1) ℌ σ (TensorPowerHilbert.tprodH x)) := fun τ =>
            Equiv.sum_comp (Equiv.mulLeft (extendPerm τ))
              (fun σ => TensorPowerHilbert.splitHead n ℌ
                (permUnitary (n + 1) ℌ σ (TensorPowerHilbert.tprodH x)))
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
        have hψ := congrArg (fun f => f (toTensor (n + 1) ψ)) hcomp
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, symProj_toTensor] at hψ
        exact hψ
      have := congrArg norm hfix
      rw [inclTail.norm_map, LinearIsometryEquiv.norm_map] at this
      exact this }

@[simp]
lemma splitHead_symPow (n : ℕ) (f : ℌ) :
    splitHead n ℌ (symPow (n + 1) f) = tmulHilbert f (symPow n f) := by
  change HilbertTensor.lTensor ℌ (ofTensor n)
    (TensorPowerHilbert.splitHead n ℌ (TensorPowerHilbert.tprodH (fun _ : Fin (n + 1) => f))) = _
  rw [TensorPowerHilbert.splitHead_tprodH]
  change HilbertTensor.lTensor ℌ (ofTensor n)
    (tmulHilbert f (TensorPowerHilbert.tprodH (fun _ : Fin n => f))) = _
  rw [HilbertTensor.lTensor_tmulHilbert]
  exact congrArg (tmulHilbert f) (symTprod_const n f)

end SymHilbert

end SymmetricSector

end PauliFierzUV.Foundations.Fock
