import Mathlib.Analysis.InnerProductSpace.PiL2
import PauliFierzUV.Foundations.Fock.Weyl
import PauliFierzUV.Foundations.Fock.PhotonSpace
import PauliFierzUV.Foundations.Operators.Unbounded
import PauliFierzUV.Foundations.Operators.ResolventSpectrum
import PauliFierzUV.Foundations.Operators.QuadraticForm
import PauliFierzUV.Foundations.Operators.Friedrichs

/-!
# Additive Second Quantization `dΓ(T)` on Bosonic Fock Space

This module constructs additive second quantization `dΓ(T)` for an arbitrary self-adjoint operator
`T : SelfAdjointOperator ℌ` on a complex Hilbert space `ℌ`, together with the number operator
`numberOp`, energy-relative creation/annihilation/field bounds, pull-through identities, Weyl shift
identities, projection inequalities, and concrete momentum-space photon operators (`Hf`, `Pf`,
`PfSq`).

## Main constructions
* `TensorPowerHilbert.mapPi`: tensor product `B_0 ⊗ ⋯ ⊗ B_{n-1}` of bounded operators on
  `TensorPowerHilbert n ℌ`, slot operators `slotOp n j B`, and bounded sector second quantization
  `dGammaSectorBounded n B : SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ`.
* `dGammaSectorPre n T` and `dGammaSector n T : SelfAdjointOperator (SymHilbert n ℌ)`:
  essential self-adjointness on the symmetric algebraic tensor core via the elementary resolvent
  approximation `R_± = (T ∓ i)⁻¹`, `K = R₊ R₋`, `H = (R₊ + R₋)/2`, `M_ε = K(K + ε)⁻¹`,
  `B_ε = H(K + ε)⁻¹` (requiring no spectral measure or Stone's theorem).
* `dGamma T : SelfAdjointOperator (FockSpace ℌ)`: direct sum of `dGammaSector n T`, with
  `finiteParticleCore T.toPMap.domain` and `span { expVec h | h ∈ D(T) }` as cores, positivity
  preservation (`T ≥ 0 → dΓ(T) ≥ 0`), and unitary covariance `Γ(U) dΓ(T) Γ(U)* = dΓ(U T U*)`.
* `numberOp ℌ := dGamma (idSelfAdjoint ℌ)` and exact identification of its quadratic form with
  `numFormDomain ℌ` and `‖totalAnnihilate ψ‖²`.
* `one_sub_secondQuant_proj_le_dGamma`: `1 - Γ(P) ≤ dΓ(1 - P)` for orthogonal projections `P`.
* Positive real scaling `dGamma_smulReal` and form monotonicity `dGamma_form_mono` (`0 ≤ T₁ ≤ T₂`).
* Sharp energy-relative bounds `norm_annihilate_sq_le_dGamma`, `norm_create_sq_le_dGamma`,
  `norm_fieldOp_sq_le_dGamma` (sharp constant `4`), and full form-domain extensions.
* Pull-through commutators `[dΓ(T), a*(f)] = a*(T f)`, `[dΓ(T), a(f)] = -a(T f)` on
  `finiteParticleCore`, and exact Weyl shifts `dGamma_weylOp` and `dGamma_form_weylOp`.
* Measurable real multiplication operators `multOp` and `multOpSubspace`, closed sum-of-squares
  forms `sumSqForm`, and concrete photon operators `Hf`, `Pf`, `PfSq` (plus polarized versions
  `HfPol`, `PfPol`, `PfSqPol`) with exact `polEquiv`, `O(d)` rotation, and momentum dilation
  covariance.
-/

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal TensorProduct ComplexConjugate
open Filter Topology UniformSpace PauliFierzUV.Foundations.Operators

universe u v

namespace PauliFierzUV.Foundations.Fock

private lemma clm_comp_sum {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) {ι : Type*} (s : Finset ι) (B : ι → E →L[ℂ] F) :
    A.comp (∑ i ∈ s, B i) = ∑ i ∈ s, A.comp (B i) := by
  ext x; simp [map_sum]

private lemma clm_sum_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (A : ι → F →L[ℂ] G) (B : E →L[ℂ] F) :
    (∑ i ∈ s, A i).comp B = ∑ i ∈ s, (A i).comp B := by
  ext x; simp

private lemma inner_self_re_eq_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma complex_integral_re {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : α → ℂ} (hf : MeasureTheory.Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma mem_iInf_submodule {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : ι → Submodule ℂ E) (x : E) :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  rw [← SetLike.mem_coe, Submodule.coe_iInf, Set.mem_iInter]; rfl

private lemma isClosed_closure_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : T.IsClosed) : T.closure = T :=
  LinearPMap.eq_of_eq_graph
    (hT.isClosable.graph_closure_eq_closure_graph.symm.trans hT.submodule_topologicalClosure_eq)

private lemma prod_le_one_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha0 := h0 a (Finset.mem_cons_self a s)
    have ha1 := h1 a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi)) (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    nlinarith

/-! ### Multi-slot bounded tensor products `mapPi` and `dGammaSectorBounded` -/

section BoundedSecondQuant

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Multi-slot tensor product `B 0 ⊗ ⋯ ⊗ B (n-1)` on `TensorPowerPre n ℌ`. -/
def TensorPowerPre.mapPiPre :
    ∀ (n : ℕ) (_B : Fin n → ℌ →L[ℂ] ℌ), TensorPowerPre n ℌ →L[ℂ] TensorPowerPre n ℌ
  | 0, _ => ContinuousLinearMap.id ℂ (TensorPowerPre 0 ℌ)
  | n + 1, B =>
    (TensorPowerPre.splitHeadPre n ℌ).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((TensorProduct.mapL (B 0) (TensorPowerPre.mapPiPre n (fun i => B i.succ))).comp
        (TensorPowerPre.splitHeadPre n ℌ).toLinearIsometry.toContinuousLinearMap)

@[simp]
lemma TensorPowerPre.mapPiPre_tprod (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) (x : Fin n → ℌ) :
    TensorPowerPre.mapPiPre n B (TensorPowerPre.tprod x) =
      TensorPowerPre.tprod (fun i => B i (x i)) := by
  induction n with
  | zero =>
    simp only [TensorPowerPre.mapPiPre, ContinuousLinearMap.id_apply]
    congr 1; ext i; exact Fin.elim0 i
  | succ n ih =>
    apply (TensorPowerPre.splitHeadPre n ℌ).injective
    simp only [TensorPowerPre.mapPiPre, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, TensorPowerPre.splitHeadPre_tprod]
    change B 0 (x 0) ⊗ₜ[ℂ] TensorPowerPre.mapPiPre n (fun i => B i.succ)
        (TensorPowerPre.tprod (fun i : Fin n => x i.succ)) =
      B 0 (x 0) ⊗ₜ[ℂ] TensorPowerPre.tprod (fun i : Fin n => B i.succ (x i.succ))
    rw [ih]

theorem TensorPowerPre.norm_mapPiPre_le (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) :
    ‖TensorPowerPre.mapPiPre n B‖ ≤ ∏ i : Fin n, ‖B i‖ := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [TensorPowerPre.mapPiPre, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    calc ‖TensorProduct.mapL (B 0) (TensorPowerPre.mapPiPre n (fun i => B i.succ))
            (TensorPowerPre.splitHeadPre n ℌ x)‖
        ≤ ‖TensorProduct.mapL (B 0) (TensorPowerPre.mapPiPre n (fun i => B i.succ))‖ *
            ‖TensorPowerPre.splitHeadPre n ℌ x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B 0‖ * ‖TensorPowerPre.mapPiPre n (fun i => B i.succ)‖) * ‖x‖ := by
          rw [LinearIsometryEquiv.norm_map]
          gcongr
          exact TensorProduct.norm_mapL_le _ _
      _ ≤ (‖B 0‖ * ∏ i : Fin n, ‖B i.succ‖) * ‖x‖ := by
          gcongr
          exact ih (fun i => B i.succ)

/-- Multi-slot tensor product `B 0 ⊗ ⋯ ⊗ B (n-1)` on `TensorPowerHilbert n ℌ`. -/
def TensorPowerHilbert.mapPi (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
  (TensorPowerPre.mapPiPre n B).completion

@[simp]
lemma TensorPowerHilbert.mapPi_tprodH (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) (x : Fin n → ℌ) :
    TensorPowerHilbert.mapPi n B (TensorPowerHilbert.tprodH x) =
      TensorPowerHilbert.tprodH (fun i => B i (x i)) := by
  change (TensorPowerPre.mapPiPre n B).completion
    (TensorPowerPre.tprod x : Completion (TensorPowerPre n ℌ)) = _
  rw [ContinuousLinearMap.completion_apply_coe, TensorPowerPre.mapPiPre_tprod]
  rfl

theorem TensorPowerHilbert.norm_mapPi_le (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) :
    ‖TensorPowerHilbert.mapPi n B‖ ≤ ∏ i : Fin n, ‖B i‖ :=
  (norm_completion_le _).trans (TensorPowerPre.norm_mapPiPre_le n B)

lemma TensorPowerHilbert.mapPi_const (n : ℕ) (T : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert.mapPi n (fun _ => T) = TensorPowerHilbert.map n T :=
  TensorPowerHilbert.ext_tprodH fun x => by simp

lemma TensorPowerHilbert.mapPi_id (n : ℕ) :
    TensorPowerHilbert.mapPi n (fun _ => ContinuousLinearMap.id ℂ ℌ) =
      ContinuousLinearMap.id ℂ (TensorPowerHilbert n ℌ) :=
  TensorPowerHilbert.ext_tprodH fun x => by simp

lemma TensorPowerHilbert.mapPi_comp (n : ℕ) (A B : Fin n → ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert.mapPi n (fun i => (A i).comp (B i)) =
      (TensorPowerHilbert.mapPi n A).comp (TensorPowerHilbert.mapPi n B) :=
  TensorPowerHilbert.ext_tprodH fun x => by simp

lemma TensorPowerHilbert.mapPi_update_add (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) (j : Fin n)
    (C₁ C₂ : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert.mapPi n (Function.update B j (C₁ + C₂)) =
      TensorPowerHilbert.mapPi n (Function.update B j C₁) +
      TensorPowerHilbert.mapPi n (Function.update B j C₂) := by
  refine TensorPowerHilbert.ext_tprodH fun x => ?_
  simp only [FunLike.coe_add, Pi.add_apply, TensorPowerHilbert.mapPi_tprodH]
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod _) =
    TensorPowerHilbert.ofPre n (TensorPowerPre.tprod _) +
    TensorPowerHilbert.ofPre n (TensorPowerPre.tprod _)
  rw [← (TensorPowerHilbert.ofPre n).map_add]
  congr 1
  let y : Fin n → ℌ := fun i => B i (x i)
  have h1 : (fun i => Function.update B j (C₁ + C₂) i (x i)) =
      Function.update y j (C₁ (x j) + C₂ (x j)) := by
    funext i; by_cases hij : i = j <;> simp [y, hij]
  have h2 : (fun i => Function.update B j C₁ i (x i)) = Function.update y j (C₁ (x j)) := by
    funext i; by_cases hij : i = j <;> simp [y, hij]
  have h3 : (fun i => Function.update B j C₂ i (x i)) = Function.update y j (C₂ (x j)) := by
    funext i; by_cases hij : i = j <;> simp [y, hij]
  rw [h1, MultilinearMap.map_update_add, ← h2, ← h3]

lemma TensorPowerHilbert.mapPi_update_sub (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) (j : Fin n)
    (C₁ C₂ : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert.mapPi n (Function.update B j (C₁ - C₂)) =
      TensorPowerHilbert.mapPi n (Function.update B j C₁) -
      TensorPowerHilbert.mapPi n (Function.update B j C₂) := by
  have h := TensorPowerHilbert.mapPi_update_add n B j (C₁ - C₂) C₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma TensorPowerHilbert.mapPi_update_smul (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) (j : Fin n)
    (c : ℂ) (C : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert.mapPi n (Function.update B j (c • C)) =
      c • TensorPowerHilbert.mapPi n (Function.update B j C) := by
  refine TensorPowerHilbert.ext_tprodH fun x => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, TensorPowerHilbert.mapPi_tprodH]
  change TensorPowerHilbert.ofPre n (TensorPowerPre.tprod _) =
    c • TensorPowerHilbert.ofPre n (TensorPowerPre.tprod _)
  rw [← (TensorPowerHilbert.ofPre n).map_smul]
  congr 1
  let y : Fin n → ℌ := fun i => B i (x i)
  have h1 : (fun i => Function.update B j (c • C) i (x i)) =
      Function.update y j (c • C (x j)) := by
    funext i; by_cases hij : i = j <;> simp [y, hij]
  have h2 : (fun i => Function.update B j C i (x i)) = Function.update y j (C (x j)) := by
    funext i; by_cases hij : i = j <;> simp [y, hij]
  rw [h1, MultilinearMap.map_update_smul, ← h2]

lemma TensorPowerHilbert.mapPi_adjoint [CompleteSpace ℌ] (n : ℕ) (B : Fin n → ℌ →L[ℂ] ℌ) :
    ContinuousLinearMap.adjoint (TensorPowerHilbert.mapPi n B) =
      TensorPowerHilbert.mapPi n (fun i => ContinuousLinearMap.adjoint (B i)) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  have h_right : ∀ x : Fin n → ℌ, ∀ ψ : TensorPowerHilbert n ℌ,
      ⟪TensorPowerHilbert.mapPi n (fun i => ContinuousLinearMap.adjoint (B i))
          (TensorPowerHilbert.tprodH x), ψ⟫_ℂ =
        ⟪TensorPowerHilbert.tprodH x, TensorPowerHilbert.mapPi n B ψ⟫_ℂ := fun x => by
    have hclm : innerSL ℂ (TensorPowerHilbert.mapPi n
          (fun i => ContinuousLinearMap.adjoint (B i)) (TensorPowerHilbert.tprodH x)) =
        (innerSL ℂ (TensorPowerHilbert.tprodH x)).comp (TensorPowerHilbert.mapPi n B) := by
      refine TensorPowerHilbert.ext_tprodH fun y => ?_
      simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        TensorPowerHilbert.mapPi_tprodH, TensorPowerHilbert.inner_tprodH]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact ContinuousLinearMap.adjoint_inner_left (B i) (y i) (x i)
    intro ψ
    exact congrArg (fun f => f ψ) hclm
  intro φ ψ
  have hclm : (innerSL ℂ ψ).comp (TensorPowerHilbert.mapPi n
        (fun i => ContinuousLinearMap.adjoint (B i))) =
      innerSL ℂ (TensorPowerHilbert.mapPi n B ψ) := by
    refine TensorPowerHilbert.ext_tprodH fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← inner_conj_symm, h_right x ψ, inner_conj_symm]
  have h := congrArg (fun f => f φ) hclm
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  rw [← inner_conj_symm, h, inner_conj_symm]

lemma TensorPowerHilbert.permUnitary_comp_mapPi (n : ℕ) (σ : Equiv.Perm (Fin n))
    (B : Fin n → ℌ →L[ℂ] ℌ) :
    (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap.comp (TensorPowerHilbert.mapPi n B) =
      (TensorPowerHilbert.mapPi n (B ∘ σ.symm)).comp
        (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap :=
  TensorPowerHilbert.ext_tprodH fun x => by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, TensorPowerHilbert.mapPi_tprodH,
      permUnitary_tprodH]
    rfl

/-- Single-slot bounded operator `1 ⊗ ⋯ ⊗ B ⊗ ⋯ ⊗ 1` acting on slot `j : Fin n`. -/
def TensorPowerHilbert.slotOp (n : ℕ) (j : Fin n) (B : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
  TensorPowerHilbert.mapPi n (Function.update (fun _ => ContinuousLinearMap.id ℂ ℌ) j B)

@[simp]
lemma TensorPowerHilbert.slotOp_tprodH (n : ℕ) (j : Fin n) (B : ℌ →L[ℂ] ℌ) (x : Fin n → ℌ) :
    TensorPowerHilbert.slotOp n j B (TensorPowerHilbert.tprodH x) =
      TensorPowerHilbert.tprodH (Function.update x j (B (x j))) := by
  rw [TensorPowerHilbert.slotOp, TensorPowerHilbert.mapPi_tprodH]
  congr 1
  funext i
  by_cases hij : i = j <;> simp [hij]

lemma TensorPowerHilbert.norm_slotOp_le (n : ℕ) (j : Fin n) (B : ℌ →L[ℂ] ℌ) :
    ‖TensorPowerHilbert.slotOp n j B‖ ≤ ‖B‖ := by
  refine (TensorPowerHilbert.norm_mapPi_le n _).trans ?_
  calc ∏ i : Fin n, ‖Function.update (fun _ => ContinuousLinearMap.id ℂ ℌ) j B i‖
      = ‖B‖ * ∏ i ∈ Finset.univ.erase j, ‖ContinuousLinearMap.id ℂ ℌ‖ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    _ ≤ ‖B‖ * 1 := by
        gcongr
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    _ = ‖B‖ := mul_one _

lemma TensorPowerHilbert.slotOp_adjoint [CompleteSpace ℌ] (n : ℕ) (j : Fin n) (B : ℌ →L[ℂ] ℌ) :
    ContinuousLinearMap.adjoint (TensorPowerHilbert.slotOp n j B) =
      TensorPowerHilbert.slotOp n j (ContinuousLinearMap.adjoint B) := by
  rw [TensorPowerHilbert.slotOp, TensorPowerHilbert.slotOp, TensorPowerHilbert.mapPi_adjoint]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, ContinuousLinearMap.adjoint_id]

lemma TensorPowerHilbert.permUnitary_comp_slotOp (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (B : ℌ →L[ℂ] ℌ) :
    (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap.comp
        (TensorPowerHilbert.slotOp n j B) =
      (TensorPowerHilbert.slotOp n (σ j) B).comp
        (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap := by
  rw [TensorPowerHilbert.slotOp, TensorPowerHilbert.permUnitary_comp_mapPi, TensorPowerHilbert.slotOp]
  congr 2
  funext i
  by_cases hi : i = σ j
  · subst hi; simp
  · have hne : σ.symm i ≠ j := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
    simp [hi, hne]

/-- Sum of single-slot operators `∑_j 1 ⊗ ⋯ ⊗ B ⊗ ⋯ ⊗ 1` on `TensorPowerHilbert n ℌ`. -/
def TensorPowerHilbert.dGammaBounded (n : ℕ) (B : ℌ →L[ℂ] ℌ) :
    TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
  ∑ j : Fin n, TensorPowerHilbert.slotOp n j B

lemma TensorPowerHilbert.permUnitary_comp_dGammaBounded (n : ℕ) (σ : Equiv.Perm (Fin n))
    (B : ℌ →L[ℂ] ℌ) :
    (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap.comp
        (TensorPowerHilbert.dGammaBounded n B) =
      (TensorPowerHilbert.dGammaBounded n B).comp
        (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap := by
  simp only [TensorPowerHilbert.dGammaBounded, clm_comp_sum, clm_sum_comp]
  rw [← Equiv.sum_comp σ (fun k => (TensorPowerHilbert.slotOp n k B).comp
    (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact TensorPowerHilbert.permUnitary_comp_slotOp n σ j B

lemma TensorPowerHilbert.symProj_comp_dGammaBounded (n : ℕ) (B : ℌ →L[ℂ] ℌ) :
    (symProj n ℌ).comp (TensorPowerHilbert.dGammaBounded n B) =
      (TensorPowerHilbert.dGammaBounded n B).comp (symProj n ℌ) := by
  simp only [symProj, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    clm_sum_comp, clm_comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact TensorPowerHilbert.permUnitary_comp_dGammaBounded n σ B

/-- Bounded sector second quantization `dΓ_n(B) : SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ`. -/
def dGammaSectorBounded (n : ℕ) (B : ℌ →L[ℂ] ℌ) :
    SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ :=
  (SymHilbert.ofTensor n).comp
    ((TensorPowerHilbert.dGammaBounded n B).comp
      (SymHilbert.toTensor n).toContinuousLinearMap)

lemma toTensor_dGammaSectorBounded (n : ℕ) (B : ℌ →L[ℂ] ℌ) (ψ : SymHilbert n ℌ) :
    SymHilbert.toTensor n (dGammaSectorBounded n B ψ) =
      TensorPowerHilbert.dGammaBounded n B (SymHilbert.toTensor n ψ) := by
  change symProj n ℌ (TensorPowerHilbert.dGammaBounded n B (SymHilbert.toTensor n ψ)) = _
  have h := congrArg (fun f => f (SymHilbert.toTensor n ψ))
    (TensorPowerHilbert.symProj_comp_dGammaBounded n B)
  simpa only [ContinuousLinearMap.comp_apply, SymHilbert.symProj_toTensor] using h

lemma dGammaSectorBounded_symTprod (n : ℕ) (B : ℌ →L[ℂ] ℌ) (x : Fin n → ℌ) :
    dGammaSectorBounded n B (SymHilbert.symTprod x) =
      ∑ j : Fin n, SymHilbert.symTprod (Function.update x j (B (x j))) := by
  apply (SymHilbert.toTensor n).injective
  rw [toTensor_dGammaSectorBounded, map_sum]
  change TensorPowerHilbert.dGammaBounded n B (symProj n ℌ (TensorPowerHilbert.tprodH x)) =
    ∑ j : Fin n, symProj n ℌ (TensorPowerHilbert.tprodH (Function.update x j (B (x j))))
  have h := congrArg (fun f => f (TensorPowerHilbert.tprodH x))
    (TensorPowerHilbert.symProj_comp_dGammaBounded n B).symm
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h, TensorPowerHilbert.dGammaBounded, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorPowerHilbert.slotOp_tprodH]

lemma dGammaSectorBounded_adjoint [CompleteSpace ℌ] (n : ℕ) (B : ℌ →L[ℂ] ℌ) :
    ContinuousLinearMap.adjoint (dGammaSectorBounded n B) =
      dGammaSectorBounded n (ContinuousLinearMap.adjoint B) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [← (SymHilbert.toTensor n).inner_map_map, ← (SymHilbert.toTensor n).inner_map_map,
    toTensor_dGammaSectorBounded, toTensor_dGammaSectorBounded]
  simp only [TensorPowerHilbert.dGammaBounded, FunLike.coe_sum, Finset.sum_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorPowerHilbert.slotOp_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma dGammaSectorBounded_isSelfAdjoint [CompleteSpace ℌ] (n : ℕ) {B : ℌ →L[ℂ] ℌ}
    (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (dGammaSectorBounded n B) := by
  change ContinuousLinearMap.adjoint (dGammaSectorBounded n B) = dGammaSectorBounded n B
  rw [dGammaSectorBounded_adjoint]
  have hB' : ContinuousLinearMap.adjoint B = B := hB
  rw [hB']

lemma dGammaSectorBounded_id (n : ℕ) :
    dGammaSectorBounded n (ContinuousLinearMap.id ℂ ℌ) =
      (n : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert n ℌ) := by
  refine SymHilbert.ext_symTprod fun x => ?_
  rw [dGammaSectorBounded_symTprod]
  have hterm : ∀ j : Fin n,
      SymHilbert.symTprod (Function.update x j (ContinuousLinearMap.id ℂ ℌ (x j))) =
        SymHilbert.symTprod x := fun j => by
    congr 1; funext i; by_cases hij : i = j <;> simp [hij]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [Nat.cast_smul_eq_nsmul]

lemma norm_dGammaSectorBounded_le (n : ℕ) (B : ℌ →L[ℂ] ℌ) :
    ‖dGammaSectorBounded n B‖ ≤ (n : ℝ) * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  rw [← (SymHilbert.toTensor n).norm_map, toTensor_dGammaSectorBounded]
  calc ‖TensorPowerHilbert.dGammaBounded n B (SymHilbert.toTensor n ψ)‖
      ≤ ∑ j : Fin n, ‖TensorPowerHilbert.slotOp n j B (SymHilbert.toTensor n ψ)‖ := by
        simpa [TensorPowerHilbert.dGammaBounded] using
          norm_sum_le Finset.univ (fun j : Fin n =>
            TensorPowerHilbert.slotOp n j B (SymHilbert.toTensor n ψ))
    _ ≤ ∑ _j : Fin n, ‖B‖ * ‖ψ‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc ‖TensorPowerHilbert.slotOp n j B (SymHilbert.toTensor n ψ)‖
            ≤ ‖TensorPowerHilbert.slotOp n j B‖ * ‖SymHilbert.toTensor n ψ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖B‖ * ‖ψ‖ := by
              rw [(SymHilbert.toTensor n).norm_map]
              gcongr
              exact TensorPowerHilbert.norm_slotOp_le n j B
    _ = ((n : ℝ) * ‖B‖) * ‖ψ‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! #### Projection inequality `1 - Γ_n(P) ≤ dΓ_n(1 - P)` -/

/-- On the `n`-particle sector, for any orthogonal projection `P` (`P† = P`, `P² = P`),
`⟪ψ, (1 - Γ_n(P)) ψ⟫_ℝ ≤ ⟪ψ, dΓ_n(1 - P) ψ⟫_ℝ`. -/
theorem one_sub_map_proj_le_dGammaSectorBounded [CompleteSpace ℌ] (n : ℕ)
    (P : ℌ →L[ℂ] ℌ) (hP_sa : IsSelfAdjoint P) (hP_idem : P.comp P = P)
    (ψ : SymHilbert n ℌ) :
    (⟪ψ, ψ - SymHilbert.map n P ψ⟫_ℂ).re ≤
      (⟪ψ, dGammaSectorBounded n (ContinuousLinearMap.id ℂ ℌ - P) ψ⟫_ℂ).re := by
  have hP_adj : ContinuousLinearMap.adjoint P = P := hP_sa
  let Q : ℌ →L[ℂ] ℌ := ContinuousLinearMap.id ℂ ℌ - P
  have hQ_adj : ContinuousLinearMap.adjoint Q = Q := by
    simp [Q, map_sub, ContinuousLinearMap.adjoint_id, hP_adj]
  have hQ_idem : Q.comp Q = Q := by
    ext x
    have hp : P (P x) = P x := congrArg (fun f => f x) hP_idem
    simp only [Q, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, map_sub, hp]
    abel
  -- Define prefix projections `P_k = P^{⊗k} ⊗ 1^{⊗(n-k)}` on `TensorPowerHilbert n ℌ`.
  let prefixOp : ℕ → TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ := fun k =>
    TensorPowerHilbert.mapPi n (fun i : Fin n => if i.1 < k then P else ContinuousLinearMap.id ℂ ℌ)
  have hprefix_zero : prefixOp 0 = ContinuousLinearMap.id ℂ (TensorPowerHilbert n ℌ) := by
    refine TensorPowerHilbert.ext_tprodH fun x => ?_
    simp [prefixOp]
  have hprefix_n : prefixOp n = TensorPowerHilbert.map n P := by
    refine TensorPowerHilbert.ext_tprodH fun x => ?_
    simp only [prefixOp, TensorPowerHilbert.mapPi_tprodH, TensorPowerHilbert.map_tprodH]
    congr 1; funext i; simp [i.2]
  have hprefix_adj : ∀ k, ContinuousLinearMap.adjoint (prefixOp k) = prefixOp k := fun k => by
    simp only [prefixOp, TensorPowerHilbert.mapPi_adjoint]
    congr 1; funext i; split_ifs <;> simp [hP_adj, ContinuousLinearMap.adjoint_id]
  have hprefix_idem : ∀ k, (prefixOp k).comp (prefixOp k) = prefixOp k := fun k => by
    rw [← TensorPowerHilbert.mapPi_comp]
    congr 1; funext i
    split_ifs <;> simp [hP_idem]
  have hstep : ∀ j : Fin n,
      (prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q) = prefixOp j.1 - prefixOp (j.1 + 1) := by
    intro j
    rw [TensorPowerHilbert.slotOp, ← TensorPowerHilbert.mapPi_comp]
    have hcomp : (fun i : Fin n =>
          (if i.1 < j.1 then P else ContinuousLinearMap.id ℂ ℌ).comp
            (Function.update (fun _ => ContinuousLinearMap.id ℂ ℌ) j Q i)) =
        Function.update (fun i : Fin n => if i.1 < j.1 then P else ContinuousLinearMap.id ℂ ℌ)
          j (ContinuousLinearMap.id ℂ ℌ - P) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [Q]
      · simp [hij]
    rw [hcomp, TensorPowerHilbert.mapPi_update_sub]
    congr 1
    · congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp
      · have hlt : (i < j) ↔ (i ≤ j) := lt_iff_le_and_ne.trans (and_iff_left hij)
        simp [hij, hlt]
  -- Telescoping sum `1 - P^{⊗n} = ∑_j prefixOp j * slotOp j Q`.
  have htele : ContinuousLinearMap.id ℂ (TensorPowerHilbert n ℌ) - TensorPowerHilbert.map n P =
      ∑ j : Fin n, (prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q) := by
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k => prefixOp k - prefixOp (k + 1)) n]
    have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, (prefixOp k - prefixOp (k + 1)) =
        prefixOp 0 - prefixOp m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; abel
    rw [hsum n, hprefix_zero, hprefix_n]
  -- Each difference `(1 - prefixOp j) * slotOp j Q` is an orthogonal projection!
  have hdiff_nonneg : ∀ j : Fin n, ∀ u : TensorPowerHilbert n ℌ,
      0 ≤ (⟪u, (TensorPowerHilbert.slotOp n j Q -
        (prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q)) u⟫_ℂ).re := by
    intro j u
    let R : TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
      (ContinuousLinearMap.id ℂ _ - prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q)
    have hcomm : (prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q) =
        (TensorPowerHilbert.slotOp n j Q).comp (prefixOp j.1) := by
      rw [TensorPowerHilbert.slotOp, ← TensorPowerHilbert.mapPi_comp,
        ← TensorPowerHilbert.mapPi_comp]
      congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hE_adj : ContinuousLinearMap.adjoint (TensorPowerHilbert.slotOp n j Q) =
        TensorPowerHilbert.slotOp n j Q := by
      rw [TensorPowerHilbert.slotOp_adjoint, hQ_adj]
    have hE_idem : (TensorPowerHilbert.slotOp n j Q).comp (TensorPowerHilbert.slotOp n j Q) =
        TensorPowerHilbert.slotOp n j Q := by
      rw [TensorPowerHilbert.slotOp, ← TensorPowerHilbert.mapPi_comp]
      congr 1; funext i; by_cases hij : i = j <;> simp [hij, hQ_idem]
    have hR_eq : R = TensorPowerHilbert.slotOp n j Q -
        (prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q) := by
      ext x; simp [R]
    have hR_adj : ContinuousLinearMap.adjoint R = R := by
      rw [hR_eq, map_sub, ContinuousLinearMap.adjoint_comp, hE_adj, hprefix_adj, hcomm]
    have hR_idem : R.comp R = R := by
      have h1 : (ContinuousLinearMap.id ℂ _ - prefixOp j.1).comp
          (ContinuousLinearMap.id ℂ _ - prefixOp j.1) =
          ContinuousLinearMap.id ℂ _ - prefixOp j.1 := by
        ext x
        have hp : prefixOp j.1 (prefixOp j.1 x) = prefixOp j.1 x :=
          congrArg (fun f => f x) (hprefix_idem j.1)
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
          ContinuousLinearMap.id_apply, map_sub, hp]
        abel
      have hcomm' : (TensorPowerHilbert.slotOp n j Q).comp
          (ContinuousLinearMap.id ℂ _ - prefixOp j.1) =
          (ContinuousLinearMap.id ℂ _ - prefixOp j.1).comp (TensorPowerHilbert.slotOp n j Q) := by
        ext x
        have hc := congrArg (fun f => f x) hcomm
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
          ContinuousLinearMap.id_apply, map_sub] at hc ⊢
        rw [hc]
      calc R.comp R
          = (ContinuousLinearMap.id ℂ _ - prefixOp j.1).comp
              (((TensorPowerHilbert.slotOp n j Q).comp
                (ContinuousLinearMap.id ℂ _ - prefixOp j.1)).comp
                (TensorPowerHilbert.slotOp n j Q)) := by
            simp only [R, ContinuousLinearMap.comp_assoc]
        _ = ((ContinuousLinearMap.id ℂ _ - prefixOp j.1).comp
              (ContinuousLinearMap.id ℂ _ - prefixOp j.1)).comp
              ((TensorPowerHilbert.slotOp n j Q).comp (TensorPowerHilbert.slotOp n j Q)) := by
            rw [hcomm']; simp only [ContinuousLinearMap.comp_assoc]
        _ = R := by rw [h1, hE_idem]
    have hinner : ⟪u, R u⟫_ℂ = ⟪R u, R u⟫_ℂ := by
      calc ⟪u, R u⟫_ℂ = ⟪u, R (R u)⟫_ℂ := by rw [← ContinuousLinearMap.comp_apply, hR_idem]
        _ = ⟪ContinuousLinearMap.adjoint R u, R u⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left R (R u) u).symm
        _ = ⟪R u, R u⟫_ℂ := by rw [hR_adj]
    rw [← hR_eq, hinner, inner_self_re_eq_norm_sq]
    exact sq_nonneg _
  -- Combine on `u = toTensor n ψ`.
  let u : TensorPowerHilbert n ℌ := SymHilbert.toTensor n ψ
  rw [← (SymHilbert.toTensor n).inner_map_map, ← (SymHilbert.toTensor n).inner_map_map,
    map_sub, toTensor_dGammaSectorBounded]
  have hmap : SymHilbert.toTensor n (SymHilbert.map n P ψ) = TensorPowerHilbert.map n P u := rfl
  rw [hmap]
  have hsub : u - TensorPowerHilbert.map n P u =
      (ContinuousLinearMap.id ℂ (TensorPowerHilbert n ℌ) - TensorPowerHilbert.map n P) u := rfl
  rw [hsub, htele, TensorPowerHilbert.dGammaBounded]
  simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hdiff_nonneg j u
  simp only [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_re] at h
  linarith

end BoundedSecondQuant

/-! ### Sector second quantization `dGammaSector n T` for unbounded self-adjoint `T` -/

section UnboundedSector

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Symmetric algebraic `n`-particle core generated by a submodule `D ≤ ℌ`. -/
def symCore (n : ℕ) (D : Submodule ℂ ℌ) : Submodule ℂ (SymHilbert n ℌ) :=
  Submodule.span ℂ {u : SymHilbert n ℌ | ∃ x : Fin n → ℌ,
    (∀ i, x i ∈ D) ∧ u = SymHilbert.symTprod x}

/-- Isometric inclusion `TensorPowerPre n D →ₗᵢ[ℂ] TensorPowerHilbert n ℌ`. -/
private def inclTensorPre (n : ℕ) (D : Submodule ℂ ℌ) :
    TensorPowerPre n D →ₗᵢ[ℂ] TensorPowerHilbert n ℌ :=
  (TensorPowerHilbert.ofPre n).comp (TensorPowerPre.isometryPre n D.subtypeₗᵢ)

@[simp]
private lemma inclTensorPre_tprod (n : ℕ) (D : Submodule ℂ ℌ) (x : Fin n → D) :
    inclTensorPre n D (TensorPowerPre.tprod x) =
      TensorPowerHilbert.tprodH (fun i => (x i : ℌ)) := by
  change TensorPowerHilbert.ofPre n
      (TensorPowerPre.mapPre n D.subtypeₗᵢ.toContinuousLinearMap (TensorPowerPre.tprod x)) = _
  rw [TensorPowerPre.mapPre_tprod]
  rfl

/-- Algebraic symmetrization operator on `TensorPowerPre n D`. -/
private def symPreD (n : ℕ) (D : Submodule ℂ ℌ) :
    TensorPowerPre n D →ₗ[ℂ] TensorPowerPre n D :=
  ((Nat.factorial n : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), (TensorPowerPre.permAlg n D σ).toLinearMap

private lemma inclTensorPre_permAlg (n : ℕ) (D : Submodule ℂ ℌ) (σ : Equiv.Perm (Fin n))
    (a : TensorPowerPre n D) :
    inclTensorPre n D (TensorPowerPre.permAlg n D σ a) =
      permUnitary n ℌ σ (inclTensorPre n D a) := by
  induction a using TensorPowerPre.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, map_smul, map_smul, TensorPowerPre.permAlg_tprod,
      inclTensorPre_tprod, inclTensorPre_tprod, permUnitary_tprodH]
    rfl
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

private lemma inclTensorPre_symPreD (n : ℕ) (D : Submodule ℂ ℌ) (a : TensorPowerPre n D) :
    inclTensorPre n D (symPreD n D a) = symProj n ℌ (inclTensorPre n D a) := by
  simp only [symPreD, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    symProj_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => inclTensorPre_permAlg n D σ a

/-- Algebraic slot operator acting as `T.toFun` on slot `j` and inclusion on other slots. -/
private def slotPreAlg (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (j : Fin n) :
    TensorPowerPre n T.domain →ₗ[ℂ] TensorPowerPre n ℌ :=
  PiTensorProduct.map (fun i : Fin n => if i = j then T.toFun else T.domain.subtype)

private lemma slotPreAlg_tprod (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (j : Fin n) (x : Fin n → T.domain) :
    slotPreAlg n T j (TensorPowerPre.tprod x) =
      TensorPowerPre.tprod (Function.update (fun i => (x i : ℌ)) j (T (x j))) := by
  change PiTensorProduct.map (fun i : Fin n => if i = j then T.toFun else T.domain.subtype)
      (PiTensorProduct.tprod ℂ x) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Algebraic sum `∑_j slotPreAlg n T j` mapped into `TensorPowerHilbert n ℌ`. -/
private def dGammaAlg (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) :
    TensorPowerPre n T.domain →ₗ[ℂ] TensorPowerHilbert n ℌ :=
  (TensorPowerHilbert.ofPre n).toLinearMap.comp (∑ j : Fin n, slotPreAlg n T j)

private lemma dGammaAlg_tprod (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (x : Fin n → T.domain) :
    dGammaAlg n T (TensorPowerPre.tprod x) =
      ∑ j : Fin n, TensorPowerHilbert.tprodH
        (Function.update (fun i => (x i : ℌ)) j (T (x j))) := by
  simp only [dGammaAlg, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, slotPreAlg_tprod]
  rfl

private lemma permUnitary_dGammaAlg (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (σ : Equiv.Perm (Fin n))
    (a : TensorPowerPre n T.domain) :
    permUnitary n ℌ σ (dGammaAlg n T a) = dGammaAlg n T (TensorPowerPre.permAlg n T.domain σ a) := by
  induction a using TensorPowerPre.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, map_smul, map_smul, TensorPowerPre.permAlg_tprod, dGammaAlg_tprod,
      dGammaAlg_tprod, map_sum]
    congr 1
    simp only [Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun k => TensorPowerHilbert.tprodH
      (Function.update (fun i => ((x (σ.symm i) : T.domain) : ℌ)) k (T (x (σ.symm k)))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [permUnitary_tprodH]
    congr 1
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = σ j
    · subst hi; simp
    · have hne : σ.symm i ≠ j := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      simp [hi, hne]
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

private lemma symProj_dGammaAlg (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (a : TensorPowerPre n T.domain) :
    symProj n ℌ (dGammaAlg n T a) = dGammaAlg n T (symPreD n T.domain a) := by
  simp only [symProj_apply, symPreD, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => permUnitary_dGammaAlg n T σ a

private lemma range_ofTensor_inclTensorPre (n : ℕ) (D : Submodule ℂ ℌ) :
    LinearMap.range ((SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n D).toLinearMap) =
      symCore n D := by
  apply le_antisymm
  · rintro u ⟨a, rfl⟩
    induction a using TensorPowerPre.induction_on with
    | smul_tprod r x =>
      simp only [LinearMap.comp_apply, map_smul]
      refine Submodule.smul_mem _ r ?_
      refine Submodule.subset_span ⟨fun i => (x i : ℌ), fun i => (x i).2, ?_⟩
      change SymHilbert.ofTensor n (inclTensorPre n D (TensorPowerPre.tprod x)) = _
      rw [inclTensorPre_tprod]
      rfl
    | add a₁ a₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢
      exact Submodule.add_mem _ h₁ h₂
  · rw [symCore, Submodule.span_le]
    rintro u ⟨x, hx, rfl⟩
    refine ⟨TensorPowerPre.tprod (fun i => (⟨x i, hx i⟩ : D)), ?_⟩
    change SymHilbert.ofTensor n (inclTensorPre n D (TensorPowerPre.tprod _)) = _
    rw [inclTensorPre_tprod]
    rfl

private lemma ker_ofTensor_inclTensorPre_le (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) :
    LinearMap.ker ((SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n T.domain).toLinearMap) ≤
      LinearMap.ker ((SymHilbert.ofTensor n).toLinearMap.comp (dGammaAlg n T)) := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  have h1 : symProj n ℌ (inclTensorPre n T.domain a) = 0 := by
    have := congrArg (SymHilbert.toTensor n) ha
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap,
      SymHilbert.toTensor_ofTensor, map_zero] using this
  rw [← inclTensorPre_symPreD] at h1
  have hsym0 : symPreD n T.domain a = 0 :=
    (inclTensorPre n T.domain).injective (h1.trans (map_zero _).symm)
  apply (SymHilbert.toTensor n).injective
  change symProj n ℌ (dGammaAlg n T a) = 0
  rw [symProj_dGammaAlg, hsym0, map_zero]

/-- Sector algebraic pre-operator `dΓ_n^{pre}(T)` on `symCore n T.domain`. -/
def dGammaSectorPre (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) : SymHilbert n ℌ →ₗ.[ℂ] SymHilbert n ℌ where
  domain := symCore n T.domain
  toFun :=
    let π := (SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n T.domain).toLinearMap
    let ψ := (SymHilbert.ofTensor n).toLinearMap.comp (dGammaAlg n T)
    let hle : LinearMap.ker π ≤ LinearMap.ker ψ := ker_ofTensor_inclTensorPre_le n T
    { toFun := fun u =>
        let hu : u.1 ∈ LinearMap.range π := by rw [range_ofTensor_inclTensorPre]; exact u.2
        ψ (Classical.choose hu)
      map_add' := fun u v => by
        have hu : u.1 ∈ LinearMap.range π := by rw [range_ofTensor_inclTensorPre]; exact u.2
        have hv : v.1 ∈ LinearMap.range π := by rw [range_ofTensor_inclTensorPre]; exact v.2
        have huv : (u + v).1 ∈ LinearMap.range π := by
          rw [range_ofTensor_inclTensorPre]; exact (u + v).2
        have hdiff : Classical.choose huv - (Classical.choose hu + Classical.choose hv) ∈
            LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, map_add, Classical.choose_spec huv,
            Classical.choose_spec hu, Classical.choose_spec hv, Submodule.coe_add, sub_self]
        have h0 := LinearMap.mem_ker.mp (hle hdiff)
        rw [map_sub, map_add, sub_eq_zero] at h0
        exact h0
      map_smul' := fun c u => by
        have hu : u.1 ∈ LinearMap.range π := by rw [range_ofTensor_inclTensorPre]; exact u.2
        have hcu : (c • u).1 ∈ LinearMap.range π := by
          rw [range_ofTensor_inclTensorPre]; exact (c • u).2
        have hdiff : Classical.choose hcu - c • Classical.choose hu ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, map_smul, Classical.choose_spec hcu,
            Classical.choose_spec hu, Submodule.coe_smul, sub_self]
        have h0 := LinearMap.mem_ker.mp (hle hdiff)
        rw [map_sub, map_smul, sub_eq_zero] at h0
        exact h0 }

private lemma dGammaSectorPre_of_incl (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (a : TensorPowerPre n T.domain) :
    let u : SymHilbert n ℌ := SymHilbert.ofTensor n (inclTensorPre n T.domain a)
    have hu : u ∈ (dGammaSectorPre n T).domain := by
      change u ∈ symCore n T.domain
      rw [← range_ofTensor_inclTensorPre]
      exact ⟨a, rfl⟩
    dGammaSectorPre n T ⟨u, hu⟩ = SymHilbert.ofTensor n (dGammaAlg n T a) := by
  intro u hu
  let π := (SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n T.domain).toLinearMap
  let ψ := (SymHilbert.ofTensor n).toLinearMap.comp (dGammaAlg n T)
  have hu' : u ∈ LinearMap.range π := by rw [range_ofTensor_inclTensorPre]; exact hu
  change ψ (Classical.choose hu') = ψ a
  have hdiff : Classical.choose hu' - a ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, Classical.choose_spec hu']
    exact sub_self _
  have h0 := LinearMap.mem_ker.mp (ker_ofTensor_inclTensorPre_le n T hdiff)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

lemma symTprod_mem_symCore {n : ℕ} {D : Submodule ℂ ℌ} (x : Fin n → D) :
    SymHilbert.symTprod (fun i => (x i : ℌ)) ∈ symCore n D :=
  Submodule.subset_span ⟨fun i => (x i : ℌ), fun i => (x i).2, rfl⟩

lemma symPow_mem_symCore {n : ℕ} {D : Submodule ℂ ℌ} (v : D) :
    SymHilbert.symPow n (v : ℌ) ∈ symCore n D := by
  rw [← SymHilbert.symTprod_const]
  exact symTprod_mem_symCore (fun _ : Fin n => v)

lemma dGammaSectorPre_symTprod (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (x : Fin n → T.domain) :
    dGammaSectorPre n T ⟨SymHilbert.symTprod (fun i => (x i : ℌ)), symTprod_mem_symCore x⟩ =
      ∑ j : Fin n, SymHilbert.symTprod (Function.update (fun i => (x i : ℌ)) j (T (x j))) := by
  have h := dGammaSectorPre_of_incl n T (TensorPowerPre.tprod x)
  have heq : (⟨SymHilbert.symTprod (fun i => (x i : ℌ)), symTprod_mem_symCore x⟩ :
        (dGammaSectorPre n T).domain) =
      ⟨SymHilbert.ofTensor n (inclTensorPre n T.domain (TensorPowerPre.tprod x)), by
        change _ ∈ symCore n T.domain; rw [← range_ofTensor_inclTensorPre]; exact ⟨_, rfl⟩⟩ := by
    apply Subtype.ext
    change SymHilbert.ofTensor n _ = SymHilbert.ofTensor n _
    rw [inclTensorPre_tprod]
  rw [heq, h, dGammaAlg_tprod, map_sum]
  rfl

lemma dGammaSectorPre_symPow_succ (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (v : T.domain) :
    dGammaSectorPre (n + 1) T ⟨SymHilbert.symPow (n + 1) (v : ℌ), symPow_mem_symCore v⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℂ)) • createSector n (T v) (SymHilbert.symPow n (v : ℌ)) := by
  have h1 : (⟨SymHilbert.symPow (n + 1) (v : ℌ), symPow_mem_symCore v⟩ :
        (dGammaSectorPre (n + 1) T).domain) =
      ⟨SymHilbert.symTprod (fun _ : Fin (n + 1) => (v : ℌ)),
        symTprod_mem_symCore (fun _ : Fin (n + 1) => v)⟩ := by
    apply Subtype.ext; exact (SymHilbert.symTprod_const (n + 1) (v : ℌ)).symm
  rw [h1, dGammaSectorPre_symTprod]
  have hterm : ∀ j : Fin (n + 1),
      SymHilbert.symTprod (Function.update (fun _ : Fin (n + 1) => (v : ℌ)) j (T v)) =
        SymHilbert.symTprod (Fin.cons (T v) (fun _ : Fin n => (v : ℌ))) := fun j => by
    have hcomp : Function.update (fun _ : Fin (n + 1) => (v : ℌ)) j (T v) =
        (Fin.cons (T v) (fun _ : Fin n => (v : ℌ))) ∘ (Equiv.swap (0 : Fin (n + 1)) j) := by
      funext i
      simp only [Function.comp_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Equiv.swap (0 : Fin (n + 1)) j i ≠ 0 := by
          intro h0
          have hinv : i = (Equiv.swap (0 : Fin (n + 1)) j).symm (Equiv.swap (0 : Fin (n + 1)) j i) :=
            (Equiv.symm_apply_apply _ i).symm
          rw [h0] at hinv
          simp at hinv
          exact hij hinv
        rw [Function.update_of_ne hij]
        cases hsw : Equiv.swap (0 : Fin (n + 1)) j i using Fin.cases with
        | zero => exact (hne hsw).elim
        | succ k => simp
    rw [hcomp, SymHilbert.symTprod_perm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← SymHilbert.symTprod_const n (v : ℌ), createSector_symTprod, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  rfl

lemma dGammaSectorPre_zero (T : ℌ →ₗ.[ℂ] ℌ) (u : (dGammaSectorPre 0 T).domain) :
    dGammaSectorPre 0 T u = 0 := by
  have hu : u.1 ∈ LinearMap.range
      ((SymHilbert.ofTensor 0).toLinearMap.comp (inclTensorPre 0 T.domain).toLinearMap) := by
    rw [range_ofTensor_inclTensorPre]; exact u.2
  obtain ⟨a, ha⟩ := hu
  have heq : u = ⟨SymHilbert.ofTensor 0 (inclTensorPre 0 T.domain a), by
      change _ ∈ symCore 0 T.domain; rw [← range_ofTensor_inclTensorPre]; exact ⟨a, rfl⟩⟩ :=
    Subtype.ext ha.symm
  rw [heq, dGammaSectorPre_of_incl]
  simp [dGammaAlg]

/-- If `D` is dense in `ℌ`, then `symCore n D` is dense in `SymHilbert n ℌ`. -/
lemma dense_symCore (n : ℕ) {D : Submodule ℂ ℌ} (hD : Dense (D : Set ℌ)) :
    Dense (symCore n D : Set (SymHilbert n ℌ)) := by
  have hcl : (symCore n D).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    let K : Submodule ℂ (SymHilbert n ℌ) := (symCore n D).topologicalClosure
    have hKclosed : IsClosed (K : Set (SymHilbert n ℌ)) := (symCore n D).isClosed_topologicalClosure
    have hsymTprod_mem : ∀ x : Fin n → ℌ, SymHilbert.symTprod x ∈ K := fun x => by
      have hDx : x ∈ closure {y : Fin n → ℌ | ∀ i, y i ∈ D} := by
        have : {y : Fin n → ℌ | ∀ i, y i ∈ D} = Set.univ.pi (fun _ : Fin n => (D : Set ℌ)) := by
          ext y; simp
        rw [this, closure_pi_set]
        intro i _
        exact hD (x i)
      have hsub : {y : Fin n → ℌ | ∀ i, y i ∈ D} ⊆
          (SymHilbert.symTprod (ℌ := ℌ) (n := n)) ⁻¹' (K : Set (SymHilbert n ℌ)) := by
        intro y hy
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, hy, rfl⟩)
      exact (hKclosed.preimage (continuous_symTprod n)).closure_subset_iff.mpr hsub hDx
    have hKtop : K = ⊤ := by
      have : CompleteSpace K := hKclosed.completeSpace_coe
      rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro u hu
      rw [Submodule.mem_bot]
      have h0 : innerSL ℂ u = 0 := by
        refine SymHilbert.ext_symTprod fun x => ?_
        rw [innerSL_apply_apply, zero_apply]
        rw [Submodule.mem_orthogonal] at hu
        exact (inner_conj_symm _ _).symm.trans (by rw [hu _ (hsymTprod_mem x), map_zero])
      have := congrArg (fun f => f u) h0
      simpa [inner_self_eq_zero] using this
    exact hKtop.ge
  rw [dense_iff_closure_eq]
  change ((symCore n D).topologicalClosure : Set (SymHilbert n ℌ)) = Set.univ
  rw [hcl]; rfl

/-- Symmetry of `dGammaSectorPre n T` whenever `T` is symmetric. -/
lemma dGammaSectorPre_isSymmetric (n : ℕ) {T : ℌ →ₗ.[ℂ] ℌ} (hT : T.IsSymmetric) :
    (dGammaSectorPre n T).IsSymmetric := by
  intro u v
  have hu : u.1 ∈ LinearMap.range
      ((SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n T.domain).toLinearMap) := by
    rw [range_ofTensor_inclTensorPre]; exact u.2
  have hv : v.1 ∈ LinearMap.range
      ((SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n T.domain).toLinearMap) := by
    rw [range_ofTensor_inclTensorPre]; exact v.2
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  have hequ : u = ⟨SymHilbert.ofTensor n (inclTensorPre n T.domain a), by
      change _ ∈ symCore n T.domain; rw [← range_ofTensor_inclTensorPre]; exact ⟨a, rfl⟩⟩ :=
    Subtype.ext ha.symm
  have heqv : v = ⟨SymHilbert.ofTensor n (inclTensorPre n T.domain b), by
      change _ ∈ symCore n T.domain; rw [← range_ofTensor_inclTensorPre]; exact ⟨b, rfl⟩⟩ :=
    Subtype.ext hb.symm
  rw [hequ, heqv, dGammaSectorPre_of_incl, dGammaSectorPre_of_incl]
  change ⟪SymHilbert.ofTensor n (dGammaAlg n T a),
          SymHilbert.ofTensor n (inclTensorPre n T.domain b)⟫_ℂ =
    ⟪SymHilbert.ofTensor n (inclTensorPre n T.domain a),
     SymHilbert.ofTensor n (dGammaAlg n T b)⟫_ℂ
  rw [SymHilbert.inner_ofTensor_right, SymHilbert.inner_ofTensor_right,
    SymHilbert.toTensor_ofTensor, SymHilbert.toTensor_ofTensor,
    symProj_dGammaAlg, ← inclTensorPre_symPreD]
  -- Reduce to symmetry of `dGammaAlg n T` on `TensorPowerPre n T.domain`.
  have hsym_alg : ∀ p q : TensorPowerPre n T.domain,
      ⟪dGammaAlg n T p, inclTensorPre n T.domain q⟫_ℂ =
        ⟪inclTensorPre n T.domain p, dGammaAlg n T q⟫_ℂ := fun p q => by
    induction p using TensorPowerPre.induction_on with
    | smul_tprod r x =>
      induction q using TensorPowerPre.induction_on with
      | smul_tprod s y =>
        rw [map_smul, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, dGammaAlg_tprod, dGammaAlg_tprod,
          inclTensorPre_tprod, inclTensorPre_tprod, sum_inner, inner_sum]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorPowerHilbert.inner_tprodH, TensorPowerHilbert.inner_tprodH]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        congr 1
        · exact hT (x j) (y j)
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
            Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, map_add, inner_add_right, inner_add_right, h₁, h₂]
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, inner_add_left, inner_add_left, h₁, h₂]
  exact hsym_alg (symPreD n T.domain a) b

/-! #### Finite-dimensional Gram-Schmidt splitting on `TensorPowerPre (n + 1) D` -/

private def mapSlot0 (n : ℕ) (D : Submodule ℂ ℌ) (L : D →ₗ[ℂ] ℌ) :
    TensorPowerPre (n + 1) D →ₗ[ℂ] TensorPowerPre (n + 1) ℌ :=
  PiTensorProduct.map (fun i : Fin (n + 1) => if i = 0 then L else D.subtype)

/-- Any `a ∈ TensorPowerPre (n + 1) D` decomposes under `splitHead` as a finite sum
`∑ r, x r ⊗̂ w r` with `x r ∈ D` and `{w r}` orthonormal in `TensorPowerHilbert n ℌ`. -/
private lemma exists_orthonormal_splitHead (n : ℕ) (D : Submodule ℂ ℌ)
    (a : TensorPowerPre (n + 1) D) :
    ∃ (m : ℕ) (x : Fin m → D) (w : Fin m → TensorPowerHilbert n ℌ),
      Orthonormal ℂ w ∧
      TensorPowerHilbert.splitHead n ℌ (inclTensorPre (n + 1) D a) =
        ∑ r : Fin m, tmulHilbert (x r : ℌ) (w r) ∧
      ∀ (T : ℌ →ₗ.[ℂ] ℌ) (hD : T.domain = D),
        TensorPowerHilbert.splitHead n ℌ
            (TensorPowerHilbert.ofPre (n + 1)
              (slotPreAlg (n + 1) T 0 (hD.symm ▸ a))) =
          ∑ r : Fin m, tmulHilbert (T ⟨(x r : ℌ), hD.symm ▸ (x r).2⟩) (w r) := by
  -- First express `splitHeadPre n D a : D ⊗[ℂ] TensorPowerPre n D` as a finite sum of pure tensors.
  let t : D ⊗[ℂ] TensorPowerPre n D := TensorPowerPre.splitHeadPre n D a
  have hrep : ∃ (k : ℕ) (d : Fin k → D) (e : Fin k → TensorPowerPre n D),
      t = ∑ i : Fin k, d i ⊗ₜ[ℂ] e i := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => exact ⟨1, fun _ => u, fun _ => v, by simp⟩
    | add t₁ t₂ h₁ h₂ =>
      rcases h₁ with ⟨k₁, d₁, e₁, ht₁⟩
      rcases h₂ with ⟨k₂, d₂, e₂, ht₂⟩
      refine ⟨k₁ + k₂, Fin.append d₁ d₂, Fin.append e₁ e₂, ?_⟩
      rw [ht₁, ht₂, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]
  rcases hrep with ⟨k, d, e, ht⟩
  -- Orthonormalize `span {e i}` in `TensorPowerPre n D`.
  let W : Submodule ℂ (TensorPowerPre n D) := Submodule.span ℂ (Set.range e)
  have hfin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  let m : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin m) ℂ W := stdOrthonormalBasis ℂ W
  let x : Fin m → D := fun r => ∑ i : Fin k, ⟪(b r : TensorPowerPre n D), e i⟫_ℂ • d i
  let w : Fin m → TensorPowerHilbert n ℌ := fun r => inclTensorPre n D (b r : TensorPowerPre n D)
  have horth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro r s
    change ⟪inclTensorPre n D (b r : TensorPowerPre n D),
            inclTensorPre n D (b s : TensorPowerPre n D)⟫_ℂ = _
    rw [(inclTensorPre n D).inner_map_map]
    exact (orthonormal_iff_ite.mp b.orthonormal) r s
  have ht_orth : t = ∑ r : Fin m, x r ⊗ₜ[ℂ] (b r : TensorPowerPre n D) := by
    have he_exp : ∀ i : Fin k,
        e i = ∑ r : Fin m, ⟪(b r : TensorPowerPre n D), e i⟫_ℂ • (b r : TensorPowerPre n D) := by
      intro i
      have hi : e i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hrepr := (b.sum_repr' ⟨e i, hi⟩).symm
      have hval := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
      exact hval
    calc t = ∑ i : Fin k, d i ⊗ₜ[ℂ] e i := ht
      _ = ∑ i : Fin k, ∑ r : Fin m,
            (⟪(b r : TensorPowerPre n D), e i⟫_ℂ • d i) ⊗ₜ[ℂ] (b r : TensorPowerPre n D) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [he_exp i]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ r : Fin m, x r ⊗ₜ[ℂ] (b r : TensorPowerPre n D) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => by rw [← TensorProduct.sum_tmul]
  -- Helper: mapping `D ⊗ TensorPowerPre n D → HilbertTensor ℌ (TensorPowerHilbert n ℌ)` via any `L : D →ₗ[ℂ] ℌ`.
  have hmap_split : ∀ (L : D →ₗ[ℂ] ℌ),
      TensorPowerHilbert.splitHead n ℌ
          (TensorPowerHilbert.ofPre (n + 1) (mapSlot0 n D L a)) =
        ∑ r : Fin m, tmulHilbert (L (x r)) (w r) := by
    intro L
    let F : (D ⊗[ℂ] TensorPowerPre n D) →ₗ[ℂ] HilbertTensor ℌ (TensorPowerHilbert n ℌ) :=
      (Completion.toComplL (S := ℂ)).toLinearMap.comp
        (TensorProduct.map L (inclTensorPre n D).toLinearMap)
    have hF_eq : ∀ q : TensorPowerPre (n + 1) D,
        TensorPowerHilbert.splitHead n ℌ
            (TensorPowerHilbert.ofPre (n + 1) (mapSlot0 n D L q)) =
          F (TensorPowerPre.splitHeadPre n D q) := fun q => by
      induction q using TensorPowerPre.induction_on with
      | smul_tprod c y =>
        rw [(mapSlot0 n D L).map_smul, map_smul, map_smul, map_smul, map_smul]
        congr 1
        have hm0 : mapSlot0 n D L (TensorPowerPre.tprod y) =
            TensorPowerPre.tprod (fun i : Fin (n + 1) =>
              (if i = 0 then L else D.subtype) (y i)) :=
          PiTensorProduct.map_tprod (fun i : Fin (n + 1) => if i = 0 then L else D.subtype) y
        rw [hm0]
        change TensorPowerHilbert.splitHead n ℌ
            (TensorPowerHilbert.tprodH (fun i : Fin (n + 1) =>
              (if i = 0 then L else D.subtype) (y i))) = _
        rw [TensorPowerHilbert.splitHead_tprodH, TensorPowerPre.splitHeadPre_tprod]
        simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearIsometry.coe_toLinearMap, inclTensorPre_tprod, ↓reduceIte,
          Fin.succ_ne_zero]
        rfl
      | add q₁ q₂ h₁ h₂ =>
        rw [(mapSlot0 n D L).map_add, map_add, map_add, map_add, map_add, h₁, h₂]
    rw [hF_eq a]
    change F t = _
    rw [ht_orth, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [F, w, tmulHilbert]
  refine ⟨m, x, w, horth, ?_, ?_⟩
  · have hsub := hmap_split D.subtype
    have hmap_id : ∀ q : TensorPowerPre (n + 1) D,
        TensorPowerHilbert.ofPre (n + 1) (mapSlot0 n D D.subtype q) =
          inclTensorPre (n + 1) D q := fun q => by
      induction q using TensorPowerPre.induction_on with
      | smul_tprod c y =>
        rw [(mapSlot0 n D D.subtype).map_smul, map_smul, map_smul, inclTensorPre_tprod]
        congr 1
        have hm0 : mapSlot0 n D D.subtype (TensorPowerPre.tprod y) =
            TensorPowerPre.tprod (fun i : Fin (n + 1) => (y i : ℌ)) := by
          have h := PiTensorProduct.map_tprod
            (fun i : Fin (n + 1) => if i = 0 then D.subtype else D.subtype) y
          have hfun : (fun i : Fin (n + 1) => (if i = 0 then D.subtype else D.subtype) (y i)) =
              fun i : Fin (n + 1) => (y i : ℌ) := by
            funext i; split_ifs <;> rfl
          exact h.trans (congrArg (PiTensorProduct.tprod ℂ) hfun)
        rw [hm0]
        rfl
      | add a₁ a₂ h₁ h₂ => rw [(mapSlot0 n D D.subtype).map_add, map_add, map_add, h₁, h₂]
    rw [← hmap_id a]
    exact hsub
  · intro T hD
    subst hD
    exact hmap_split T.toFun

/-- Exact Gram-Schmidt representation of `⟪u, dΓ_{n+1}(T) u⟫` and `‖a_n(f) u‖²` on `symCore`. -/
lemma dGammaSectorPre_and_annihilate_orthonormal_decomp (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ)
    (u : (dGammaSectorPre (n + 1) T).domain) :
    ∃ (m : ℕ) (x : Fin m → T.domain),
      ‖(u : SymHilbert (n + 1) ℌ)‖ ^ 2 = ∑ r : Fin m, ‖(x r : ℌ)‖ ^ 2 ∧
      ⟪(u : SymHilbert (n + 1) ℌ), dGammaSectorPre (n + 1) T u⟫_ℂ =
        ((n + 1 : ℕ) : ℂ) * ∑ r : Fin m, ⟪(x r : ℌ), T (x r)⟫_ℂ ∧
      ∀ f : ℌ, ‖annihilateSector n f (u : SymHilbert (n + 1) ℌ)‖ ^ 2 =
        (n + 1 : ℝ) * ∑ r : Fin m, ‖⟪f, (x r : ℌ)⟫_ℂ‖ ^ 2 := by
  have hu : u.1 ∈ LinearMap.range
      ((SymHilbert.ofTensor (n + 1)).toLinearMap.comp
        (inclTensorPre (n + 1) T.domain).toLinearMap) := by
    rw [range_ofTensor_inclTensorPre]; exact u.2
  obtain ⟨a₀, ha₀⟩ := hu
  let a : TensorPowerPre (n + 1) T.domain := symPreD (n + 1) T.domain a₀
  have ha_val : SymHilbert.toTensor (n + 1) (u : SymHilbert (n + 1) ℌ) =
      inclTensorPre (n + 1) T.domain a := by
    rw [← ha₀]
    change symProj (n + 1) ℌ (inclTensorPre (n + 1) T.domain a₀) = _
    exact (inclTensorPre_symPreD (n + 1) T.domain a₀).symm
  obtain ⟨m, x, w, horth, hsplit_u, hsplit_T⟩ := exists_orthonormal_splitHead n T.domain a
  have hsplit_T0 := hsplit_T T rfl
  refine ⟨m, x, ?_, ?_, ?_⟩
  · -- Norm squared: `‖u‖² = ‖splitHead (toTensor u)‖² = ∑ r, ‖x r‖²`.
    rw [← (SymHilbert.toTensor (n + 1)).norm_map, ha_val,
      ← (TensorPowerHilbert.splitHead n ℌ).norm_map, hsplit_u,
      norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    simp only [inner_sum, inner_tmulHilbert, (orthonormal_iff_ite.mp horth),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      map_sum, inner_self_eq_norm_sq (𝕜 := ℂ)]
  · -- Inner product `⟪u, dΓ_{n+1}(T) u⟫ = (n + 1) * ∑ r, ⟪x r, T (x r)⟫`.
    have hequ : u = ⟨SymHilbert.ofTensor (n + 1) (inclTensorPre (n + 1) T.domain a₀), by
        change _ ∈ symCore (n + 1) T.domain
        rw [← range_ofTensor_inclTensorPre]; exact ⟨a₀, rfl⟩⟩ := Subtype.ext ha₀.symm
    rw [hequ, dGammaSectorPre_of_incl]
    change ⟪SymHilbert.ofTensor (n + 1) (inclTensorPre (n + 1) T.domain a₀),
            SymHilbert.ofTensor (n + 1) (dGammaAlg (n + 1) T a₀)⟫_ℂ = _
    rw [SymHilbert.inner_ofTensor_right, SymHilbert.toTensor_ofTensor,
      ← inclTensorPre_symPreD, dGammaAlg, LinearMap.comp_apply, LinearMap.sum_apply,
      map_sum, inner_sum]
    simp only [LinearIsometry.coe_toLinearMap]
    -- Show each slot `j` has the same inner product as slot `0`, using symmetry of `a = symPreD a₀`.
    have hperm_a : ∀ σ : Equiv.Perm (Fin (n + 1)),
        inclTensorPre (n + 1) T.domain (TensorPowerPre.permAlg (n + 1) T.domain σ a) =
          inclTensorPre (n + 1) T.domain a := fun σ => by
      rw [inclTensorPre_permAlg, inclTensorPre_symPreD]
      exact congrArg (fun f => f (inclTensorPre (n + 1) T.domain a₀))
        (permUnitary_comp_symProj (ℌ := ℌ) (n + 1) σ)
    have hperm_slot : ∀ (j : Fin (n + 1)) (q : TensorPowerPre (n + 1) T.domain),
        permUnitary (n + 1) ℌ (Equiv.swap 0 j)
            (TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T j q)) =
          TensorPowerHilbert.ofPre (n + 1)
            (slotPreAlg (n + 1) T 0 (TensorPowerPre.permAlg (n + 1) T.domain (Equiv.swap 0 j) q)) := by
      intro j q
      induction q using TensorPowerPre.induction_on with
      | smul_tprod r y =>
        rw [map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
          TensorPowerPre.permAlg_tprod, slotPreAlg_tprod, slotPreAlg_tprod]
        congr 1
        change permUnitary (n + 1) ℌ (Equiv.swap 0 j) (TensorPowerHilbert.tprodH _) =
          TensorPowerHilbert.tprodH _
        rw [permUnitary_tprodH]
        congr 1
        funext i
        simp only [Function.comp_apply, Equiv.symm_swap]
        by_cases hi : i = 0
        · subst hi; simp
        · have hne : Equiv.swap (0 : Fin (n + 1)) j i ≠ j := by
            intro h; apply hi
            have := congrArg (Equiv.swap (0 : Fin (n + 1)) j) h
            simpa using this
          simp [hi, hne]
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, map_add, map_add, h₁, h₂]
    -- Also note `⟪incl a, ofPre (slot j a₀)⟫ = ⟪incl a, ofPre (slot j a)⟫`? Wait:
    -- `a = symPreD a₀` is symmetric, so `⟪incl a, dGammaAlg a₀⟫ = ⟪symProj (incl a), dGammaAlg a₀⟫
    -- = ⟪incl a, symProj (dGammaAlg a₀)⟫ = ⟪incl a, dGammaAlg (symPreD a₀)⟫ = ⟪incl a, dGammaAlg a⟫`!
    have hsym_eq : ⟪inclTensorPre (n + 1) T.domain a,
          ∑ j : Fin (n + 1), TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T j a₀)⟫_ℂ =
        ∑ j : Fin (n + 1), ⟪inclTensorPre (n + 1) T.domain a,
          TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T j a)⟫_ℂ := by
      have h1 : ⟪inclTensorPre (n + 1) T.domain a, dGammaAlg (n + 1) T a₀⟫_ℂ =
          ⟪inclTensorPre (n + 1) T.domain a, dGammaAlg (n + 1) T a⟫_ℂ := by
        have hpa : symProj (n + 1) ℌ (inclTensorPre (n + 1) T.domain a) =
            inclTensorPre (n + 1) T.domain a := by
          rw [inclTensorPre_symPreD]
          exact congrArg (fun f => f (inclTensorPre (n + 1) T.domain a₀))
            (symProj_comp_symProj (ℌ := ℌ) (n + 1))
        calc ⟪inclTensorPre (n + 1) T.domain a, dGammaAlg (n + 1) T a₀⟫_ℂ
            = ⟪symProj (n + 1) ℌ (inclTensorPre (n + 1) T.domain a), dGammaAlg (n + 1) T a₀⟫_ℂ := by
              rw [hpa]
          _ = ⟪inclTensorPre (n + 1) T.domain a, symProj (n + 1) ℌ (dGammaAlg (n + 1) T a₀)⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right, symProj_adjoint]
          _ = ⟪inclTensorPre (n + 1) T.domain a, dGammaAlg (n + 1) T a⟫_ℂ := by
              rw [symProj_dGammaAlg]
      simpa only [dGammaAlg, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearIsometry.coe_toLinearMap, map_sum, inner_sum] using h1
    rw [← inner_sum]
    exact hsym_eq.trans (by
      have hslot_eq : ∀ j : Fin (n + 1),
          ⟪inclTensorPre (n + 1) T.domain a,
            TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T j a)⟫_ℂ =
          ∑ r : Fin m, ⟪(x r : ℌ), T (x r)⟫_ℂ := fun j => by
        have ha_fix : TensorPowerPre.permAlg (n + 1) T.domain (Equiv.swap 0 j) a = a :=
          (inclTensorPre (n + 1) T.domain).injective (hperm_a (Equiv.swap 0 j))
        calc ⟪inclTensorPre (n + 1) T.domain a,
                TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T j a)⟫_ℂ
            = ⟪permUnitary (n + 1) ℌ (Equiv.swap 0 j) (inclTensorPre (n + 1) T.domain a),
                permUnitary (n + 1) ℌ (Equiv.swap 0 j)
                  (TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T j a))⟫_ℂ :=
              ((permUnitary (n + 1) ℌ (Equiv.swap 0 j)).inner_map_map _ _).symm
          _ = ⟪inclTensorPre (n + 1) T.domain a,
                TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T 0 a)⟫_ℂ := by
              rw [← inclTensorPre_permAlg, hperm_slot j a, ha_fix]
          _ = ⟪TensorPowerHilbert.splitHead n ℌ (inclTensorPre (n + 1) T.domain a),
                TensorPowerHilbert.splitHead n ℌ
                  (TensorPowerHilbert.ofPre (n + 1) (slotPreAlg (n + 1) T 0 a))⟫_ℂ :=
              ((TensorPowerHilbert.splitHead n ℌ).inner_map_map _ _).symm
          _ = ∑ r : Fin m, ⟪(x r : ℌ), T (x r)⟫_ℂ := by
              rw [hsplit_u, hsplit_T0, sum_inner]
              simp only [inner_sum, inner_tmulHilbert, (orthonormal_iff_ite.mp horth),
                mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hslot_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  · -- Annihilation norm squared: `‖a_n(f) u‖² = (n + 1) * ∑ r, ‖⟪f, x r⟫‖²`.
    intro f
    have htoT : SymHilbert.toTensor n (annihilateSector n f (u : SymHilbert (n + 1) ℌ)) =
        (Real.sqrt (n + 1 : ℝ) : ℂ) •
          contractLeft f (TensorPowerHilbert.splitHead n ℌ
            (SymHilbert.toTensor (n + 1) (u : SymHilbert (n + 1) ℌ))) := by
      rw [annihilateSector_eq_contractLeft_splitHead, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        map_smul]
      congr 1
      -- Show `toTensor n (contractLeft f z) = contractLeft f ((1 ⊗ toTensor n) z)`.
      have hclm : (SymHilbert.toTensor n).toContinuousLinearMap.comp
            (contractLeft (E := SymHilbert n ℌ) f) =
          (contractLeft (E := TensorPowerHilbert n ℌ) f).comp
            (HilbertTensor.lTensor ℌ (SymHilbert.toTensor n).toContinuousLinearMap) := by
        ext z
        induction z using Completion.induction_on with
        | hp =>
          exact isClosed_eq
            (((SymHilbert.toTensor n).toContinuousLinearMap.comp
              (contractLeft (E := SymHilbert n ℌ) f)).continuous)
            (((contractLeft (E := TensorPowerHilbert n ℌ) f).comp
              (HilbertTensor.lTensor ℌ (SymHilbert.toTensor n).toContinuousLinearMap)).continuous)
        | ih q =>
          induction q using TensorProduct.inductionOn with
          | tmul g v =>
            change SymHilbert.toTensor n (contractLeft f (tmulHilbert g v)) =
              contractLeft f (HilbertTensor.lTensor ℌ (SymHilbert.toTensor n).toContinuousLinearMap
                (tmulHilbert g v))
            simp [map_smul]
          | add q₁ q₂ h₁ h₂ =>
            change ((SymHilbert.toTensor n).toContinuousLinearMap.comp
                (contractLeft (E := SymHilbert n ℌ) f))
                ((q₁ + q₂ : ℌ ⊗[ℂ] SymHilbert n ℌ) : HilbertTensor ℌ (SymHilbert n ℌ)) =
              ((contractLeft (E := TensorPowerHilbert n ℌ) f).comp
                (HilbertTensor.lTensor ℌ (SymHilbert.toTensor n).toContinuousLinearMap))
                ((q₁ + q₂ : ℌ ⊗[ℂ] SymHilbert n ℌ) : HilbertTensor ℌ (SymHilbert n ℌ))
            rw [Completion.coe_add, map_add, map_add]
            exact congrArg₂ (· + ·) h₁ h₂
      have hcomm := congrArg (fun k => k (SymHilbert.splitHead n ℌ (u : SymHilbert (n + 1) ℌ))) hclm
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcomm
      rw [hcomm]
      congr 1
      -- Show `lTensor ℌ (toTensor n) (SymHilbert.splitHead n ℌ v) = TensorPowerHilbert.splitHead n ℌ (toTensor (n+1) v)`.
      have hsp : (HilbertTensor.lTensor ℌ (SymHilbert.toTensor n).toContinuousLinearMap).comp
            (SymHilbert.splitHead n ℌ).toContinuousLinearMap =
          (TensorPowerHilbert.splitHead n ℌ).toLinearIsometry.toContinuousLinearMap.comp
            (SymHilbert.toTensor (n + 1)).toContinuousLinearMap := by
        refine ext_symPow fun g => ?_
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, SymHilbert.splitHead_symPow,
          HilbertTensor.lTensor_tmulHilbert, SymHilbert.toTensor_symPow,
          TensorPowerHilbert.splitHead_tprodH]
        rfl
      exact congrArg (fun k => k (u : SymHilbert (n + 1) ℌ)) hsp
    rw [← (SymHilbert.toTensor n).norm_map, htoT, ha_val, hsplit_u, map_sum,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    congr 1
    simp only [contractLeft_tmulHilbert, inner_sum, inner_smul_left, inner_smul_right,
      (orthonormal_iff_ite.mp horth), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, map_sum, Complex.mul_conj', ← Complex.ofReal_pow,
      RCLike.re_to_complex, Complex.ofReal_re]

/-- If `T` is semibounded below by `c`, then `dGammaSectorPre n T` is semibounded below by `n * c`. -/
lemma dGammaSectorPre_isSemiboundedBelow (n : ℕ) {T : ℌ →ₗ.[ℂ] ℌ} {c : ℝ}
    (hT : T.IsSemiboundedBelow c) :
    (dGammaSectorPre n T).IsSemiboundedBelow ((n : ℝ) * c) := by
  refine ⟨dGammaSectorPre_isSymmetric n hT.1, fun u => ?_⟩
  cases n with
  | zero =>
    rw [dGammaSectorPre_zero, inner_zero_right, Complex.zero_re]
    simp
  | succ n =>
    obtain ⟨m, x, hnorm, hinner, _⟩ := dGammaSectorPre_and_annihilate_orthonormal_decomp n T u
    rw [hinner, hnorm]
    have hre : ((((n + 1 : ℕ) : ℂ) * ∑ r : Fin m, ⟪(x r : ℌ), T (x r)⟫_ℂ)).re =
        ((n + 1 : ℕ) : ℝ) * ∑ r : Fin m, (⟪(x r : ℌ), T (x r)⟫_ℂ).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre, mul_assoc, Finset.mul_sum]
    have hmul : ((n + 1 : ℕ) : ℝ) * ∑ r : Fin m, c * ‖(x r : ℌ)‖ ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * ∑ r : Fin m, (⟪(x r : ℌ), T (x r)⟫_ℂ).re := by
      gcongr with r _
      exact hT.2 (x r)
    simpa only [Finset.mul_sum, mul_assoc, Nat.cast_add, Nat.cast_one] using hmul

/-! #### Elementary resolvent proof of essential self-adjointness of `dGammaSectorPre n T` -/

section EssentialSelfAdjoint

variable [CompleteSpace ℌ]

/-- Helper: if `S` is bounded self-adjoint and `0 ≤ S`, then `‖(S + ε)⁻¹‖ ≤ ε⁻¹` and
`M = S (S + ε)⁻¹` satisfies `‖M‖ ≤ 1`. -/
private lemma resolvent_data_for_selfAdjoint (T : SelfAdjointOperator ℌ) :
    ∃ (K H : ℌ →L[ℂ] ℌ),
      IsSelfAdjoint K ∧ IsSelfAdjoint H ∧
      (∀ x, 0 ≤ (⟪x, K x⟫_ℂ).re) ∧
      ‖K‖ ≤ 1 ∧
      Function.Injective K ∧
      H.comp K = K.comp H ∧
      H.comp H = K - K.comp K ∧
      (∀ x, K x ∈ T.toPMap.domain) ∧
      (∀ x (hx : K x ∈ T.toPMap.domain), T.toPMap ⟨K x, hx⟩ = H x) := by
  have hRp := mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (z := Complex.I) (by simp)
  have hRm := mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint (z := -Complex.I) (by simp)
  let Rp : ℌ →L[ℂ] ℌ := resolvent T.toPMap Complex.I
  let Rm : ℌ →L[ℂ] ℌ := resolvent T.toPMap (-Complex.I)
  have hRp_adj : ContinuousLinearMap.adjoint Rp = Rm := by
    have h := resolvent_adjoint T.isSelfAdjoint hRp.1 (by simpa using hRm.1)
    simpa [Rp, Rm] using h
  have hRm_adj : ContinuousLinearMap.adjoint Rm = Rp := by
    rw [← hRp_adj, ContinuousLinearMap.adjoint_adjoint]
  have hcomm : Rp.comp Rm = Rm.comp Rp := by
    ext x
    exact congrArg (fun f => f x) (resolvent_commute hRp.1 hRm.1)
  have hdiff : Rp - Rm = (2 * Complex.I) • (Rp.comp Rm) := by
    have h := resolvent_sub_resolvent hRp.1 hRm.1
    have hc : (Complex.I : ℂ) - (-Complex.I) = 2 * Complex.I := by ring
    rw [hc] at h
    exact h
  have hRp_norm : ‖Rp‖ ≤ 1 := by simpa [Rp] using hRp.2
  have hRm_norm : ‖Rm‖ ≤ 1 := by simpa [Rm] using hRm.2
  let K : ℌ →L[ℂ] ℌ := Rp.comp Rm
  let H : ℌ →L[ℂ] ℌ := ((2 : ℂ)⁻¹) • (Rp + Rm)
  have hK_sa : IsSelfAdjoint K := by
    change ContinuousLinearMap.adjoint (Rp.comp Rm) = Rp.comp Rm
    rw [ContinuousLinearMap.adjoint_comp, hRm_adj, hRp_adj, hcomm]
  have hH_sa : IsSelfAdjoint H := by
    change ContinuousLinearMap.adjoint (((2 : ℂ)⁻¹) • (Rp + Rm)) = ((2 : ℂ)⁻¹) • (Rp + Rm)
    rw [map_smulₛₗ, map_add, hRp_adj, hRm_adj, add_comm]
    have hc : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp only [map_inv₀, map_ofNat]
    rw [hc]
  have hK_pos : ∀ x, 0 ≤ (⟪x, K x⟫_ℂ).re := fun x => by
    change 0 ≤ (⟪x, Rp (Rm x)⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_left, hRp_adj, inner_self_re_eq_norm_sq]
    exact sq_nonneg _
  have hK_norm : ‖K‖ ≤ 1 := by
    calc ‖Rp.comp Rm‖ ≤ ‖Rp‖ * ‖Rm‖ := ContinuousLinearMap.opNorm_comp_le Rp Rm
      _ ≤ 1 * 1 := mul_le_mul hRp_norm hRm_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hK_inj : Function.Injective K :=
    (resolvent_injective hRp.1).comp (resolvent_injective hRm.1)
  have hHK : H.comp K = K.comp H := by
    ext x
    have hc := congrArg (fun f => f x) hcomm
    have hc1 := congrArg Rp hc
    have hc3 := congrArg (fun f => f (Rm x)) hcomm
    simp only [H, K, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      FunLike.coe_add, Pi.smul_apply, Pi.add_apply, map_smul, map_add] at hc hc1 hc3 ⊢
    rw [hc1, hc3]
  have hRp_eq : Rp = H + Complex.I • K := by
    ext x
    have hd : Rp x - Rm x = (2 * Complex.I) • Rp (Rm x) := congrArg (fun f => f x) hdiff
    have h2 : (2 : ℂ) • Rp x = (Rp x + Rm x) + (Rp x - Rm x) := by
      rw [two_smul]; abel
    have hhalf : (2 : ℂ)⁻¹ * (2 * Complex.I) = Complex.I := by ring
    change Rp x = (2 : ℂ)⁻¹ • (Rp x + Rm x) + Complex.I • Rp (Rm x)
    calc Rp x = (2 : ℂ)⁻¹ • ((2 : ℂ) • Rp x) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      _ = (2 : ℂ)⁻¹ • ((Rp x + Rm x) + (Rp x - Rm x)) := by rw [h2]
      _ = (2 : ℂ)⁻¹ • (Rp x + Rm x) + (2 : ℂ)⁻¹ • ((2 * Complex.I) • Rp (Rm x)) := by
            rw [smul_add, hd]
      _ = (2 : ℂ)⁻¹ • (Rp x + Rm x) + Complex.I • Rp (Rm x) := by rw [smul_smul, hhalf]
  have hRm_eq : Rm = H - Complex.I • K := by
    ext x
    have hd : Rp x - Rm x = (2 * Complex.I) • Rp (Rm x) := congrArg (fun f => f x) hdiff
    have hr : Rp x = H x + Complex.I • Rp (Rm x) := congrArg (fun f => f x) hRp_eq
    change Rm x = H x - Complex.I • Rp (Rm x)
    calc Rm x = Rp x - (Rp x - Rm x) := by abel
      _ = (H x + Complex.I • Rp (Rm x)) - (2 * Complex.I) • Rp (Rm x) := by rw [hd, ← hr]
      _ = H x - Complex.I • Rp (Rm x) := by rw [two_mul, add_smul]; abel
  have hH_sq : H.comp H = K - K.comp K := by
    ext x
    have h1 : K x = (H + Complex.I • K) ((H - Complex.I • K) x) := by
      rw [← hRp_eq, ← hRm_eq]; rfl
    have h2 : H (K x) = K (H x) := congrArg (fun f => f x) hHK
    change H (H x) = K x - K (K x)
    have h1' : K x = H (H x) + K (K x) := by
      calc K x = H (H x - Complex.I • K x) + Complex.I • K (H x - Complex.I • K x) := h1
        _ = (H (H x) - Complex.I • H (K x)) +
              (Complex.I • K (H x) - (Complex.I * Complex.I) • K (K x)) := by
              rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul]
        _ = (H (H x) - Complex.I • K (H x)) + (Complex.I • K (H x) + K (K x)) := by
              rw [h2, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
        _ = H (H x) + K (K x) := by abel
    exact eq_sub_of_add_eq h1'.symm
  have hK_mem : ∀ x, K x ∈ T.toPMap.domain := fun x =>
    resolvent_mem_domain hRp.1 (Rm x)
  have hTK : ∀ x (hx : K x ∈ T.toPMap.domain), T.toPMap ⟨K x, hx⟩ = H x := fun x hx => by
    have hsub := subScalar_resolvent_apply hRp.1 (Rm x)
    have hsub' : T.toPMap ⟨K x, hx⟩ - Complex.I • K x = Rm x := hsub
    have hRm_x := congrArg (fun f => f x) hRm_eq
    simp only [FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply] at hRm_x
    rw [sub_eq_iff_eq_add.mp hsub', hRm_x]
    abel
  exact ⟨K, H, hK_sa, hH_sa, hK_pos, hK_norm, hK_inj, hHK, hH_sq, hK_mem, hTK⟩

/-- Resolvent approximation `M_ε = K(K+ε)⁻¹`, `B_ε = H(K+ε)⁻¹` with `ε = η²`. -/
private lemma resolvent_approx_data (T : SelfAdjointOperator ℌ)
    (K H : ℌ →L[ℂ] ℌ) (hK_sa : IsSelfAdjoint K) (hH_sa : IsSelfAdjoint H)
    (hK_pos : ∀ x, 0 ≤ (⟪x, K x⟫_ℂ).re)
    (hHK : H.comp K = K.comp H) (hH_sq : H.comp H = K - K.comp K)
    (hK_mem : ∀ x, K x ∈ T.toPMap.domain)
    (hTK : ∀ x (hx : K x ∈ T.toPMap.domain), T.toPMap ⟨K x, hx⟩ = H x)
    {η : ℝ} (hηpos : 0 < η) :
    ∃ (Mε Bε : ℌ →L[ℂ] ℌ),
      ‖Mε‖ ≤ 1 ∧ IsSelfAdjoint Bε ∧ Mε.comp Bε = Bε.comp Mε ∧
      ‖(Mε - ContinuousLinearMap.id ℂ ℌ).comp K‖ ≤ η ^ 2 ∧
      ‖(Bε.comp (ContinuousLinearMap.id ℂ ℌ - Mε)).comp K‖ ≤ η ∧
      (∀ x, Mε x ∈ T.toPMap.domain) ∧
      (∀ x (hx : Mε x ∈ T.toPMap.domain), T.toPMap ⟨Mε x, hx⟩ = Bε x) := by
  let ε : ℝ := η ^ 2
  have hεpos : 0 < ε := sq_pos_of_pos hηpos
  let Kop : SelfAdjointOperator ℌ := SelfAdjointOperator.ofCLM K hK_sa
  have hK_semi : Kop.toPMap.IsSemiboundedBelow 0 := by
    refine ⟨Kop.isSymmetric, fun x => ?_⟩
    change 0 * ‖(x : ℌ)‖ ^ 2 ≤ (⟪(x : ℌ), K x.1⟫_ℂ).re
    rw [zero_mul]
    exact hK_pos x.1
  have hSε_res := mem_operatorResolventSet_of_lt_lowerBound Kop.isSelfAdjoint hK_semi
    (a := -ε) (by linarith)
  let Sε : ℌ →L[ℂ] ℌ := resolvent Kop.toPMap ((-ε : ℝ) : ℂ)
  have hSε_norm : ‖Sε‖ ≤ ε⁻¹ := by
    have h := hSε_res.2
    simp only [zero_sub, neg_neg] at h
    exact h
  have hSε_sa : IsSelfAdjoint Sε :=
    resolvent_real_isSelfAdjoint Kop.isSelfAdjoint (a := -ε) hSε_res.1
  have hKSε_spec : ∀ x, K (Sε x) + (ε : ℂ) • Sε x = x := fun x => by
    have h := subScalar_resolvent_apply hSε_res.1 x
    change K (Sε x) - ((-ε : ℝ) : ℂ) • Sε x = x at h
    simpa [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] using h
  have hSεK_spec : ∀ x, Sε (K x + (ε : ℂ) • x) = x := fun x => by
    have h := resolvent_subScalar_apply hSε_res.1 ⟨x, trivial⟩
    change Sε (K x - ((-ε : ℝ) : ℂ) • x) = x at h
    simpa [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] using h
  have hSε_K_comm : Sε.comp K = K.comp Sε := by
    ext x
    have h1 : Sε (K x) + (ε : ℂ) • Sε x = x := by
      simpa [map_add, map_smul] using hSεK_spec x
    exact add_right_cancel (h1.trans (hKSε_spec x).symm)
  have hSε_H_comm : Sε.comp H = H.comp Sε := by
    ext x
    have h1 : K (H (Sε x)) + (ε : ℂ) • H (Sε x) = H x := by
      have hHKx : K (H (Sε x)) = H (K (Sε x)) := (congrArg (fun f => f (Sε x)) hHK).symm
      rw [hHKx, ← map_smul, ← map_add, hKSε_spec x]
    have h2 := congrArg Sε h1
    rw [hSεK_spec] at h2
    exact h2.symm
  let Mε : ℌ →L[ℂ] ℌ := K.comp Sε
  let Bε : ℌ →L[ℂ] ℌ := H.comp Sε
  have hMε_one_sub : ContinuousLinearMap.id ℂ ℌ - Mε = (ε : ℂ) • Sε := by
    ext x
    simp only [Mε, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    exact sub_eq_of_eq_add' (hKSε_spec x).symm
  have hMε_norm : ‖Mε‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    let u := Sε x
    have hu : K u + (ε : ℂ) • u = x := hKSε_spec x
    have hsq : ‖K u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hu, norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
      have hcross : 0 ≤ RCLike.re ⟪K u, (ε : ℂ) • u⟫_ℂ := by
        change 0 ≤ (⟪K u, (ε : ℂ) • u⟫_ℂ).re
        rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
        exact mul_nonneg hεpos.le (hK_pos u)
      nlinarith [sq_nonneg (ε * ‖u‖)]
    change ‖K u‖ ≤ ‖x‖
    nlinarith [norm_nonneg (K u), norm_nonneg x]
  have hBε_sa : IsSelfAdjoint Bε := by
    change ContinuousLinearMap.adjoint (H.comp Sε) = H.comp Sε
    have hHa : ContinuousLinearMap.adjoint H = H := hH_sa
    have hSa : ContinuousLinearMap.adjoint Sε = Sε := hSε_sa
    rw [ContinuousLinearMap.adjoint_comp, hSa, hHa, hSε_H_comm]
  have hBε_norm : ‖Bε‖ ≤ η⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hηpos.le) fun x => ?_
    have hsq : ‖Bε x‖ ^ 2 ≤ ε⁻¹ * ‖x‖ ^ 2 := by
      let u := Sε x
      have h1 : ‖Bε x‖ ^ 2 = (⟪u, (K - K.comp K) u⟫_ℂ).re := by
        rw [← inner_self_re_eq_norm_sq]
        change (⟪H u, H u⟫_ℂ).re = _
        have hHa : ContinuousLinearMap.adjoint H = H := hH_sa
        rw [← ContinuousLinearMap.adjoint_inner_right, hHa]
        have := congrArg (fun f => f u) hH_sq
        simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun w => (⟪u, w⟫_ℂ).re) this
      have hKK : 0 ≤ (⟪u, K (K u)⟫_ℂ).re := by
        have hKa : ContinuousLinearMap.adjoint K = K := hK_sa
        rw [← ContinuousLinearMap.adjoint_inner_left, hKa, inner_self_re_eq_norm_sq]
        exact sq_nonneg _
      have h2 : (⟪u, (K - K.comp K) u⟫_ℂ).re ≤ (⟪u, K u⟫_ℂ).re := by
        simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
          inner_sub_right, Complex.sub_re]
        linarith
      have h3 : (⟪u, K u⟫_ℂ).re ≤ ‖u‖ * ‖K u‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm u (K u))
      have hu_le : ‖u‖ ≤ ε⁻¹ * ‖x‖ := (ContinuousLinearMap.le_opNorm Sε x).trans (by gcongr)
      have hKu_le : ‖K u‖ ≤ ‖x‖ :=
        (ContinuousLinearMap.le_opNorm Mε x).trans (mul_le_of_le_one_left (norm_nonneg x) hMε_norm)
      calc ‖Bε x‖ ^ 2 = (⟪u, (K - K.comp K) u⟫_ℂ).re := h1
        _ ≤ (⟪u, K u⟫_ℂ).re := h2
        _ ≤ ‖u‖ * ‖K u‖ := h3
        _ ≤ (ε⁻¹ * ‖x‖) * ‖x‖ := mul_le_mul hu_le hKu_le (norm_nonneg _) (by positivity)
        _ = ε⁻¹ * ‖x‖ ^ 2 := by ring
    have hsq' : ‖Bε x‖ ^ 2 ≤ (η⁻¹ * ‖x‖) ^ 2 := by rw [mul_pow, inv_pow]; exact hsq
    nlinarith [norm_nonneg (Bε x), mul_nonneg (inv_nonneg.mpr hηpos.le) (norm_nonneg x)]
  have hMε_Bε_comm : Mε.comp Bε = Bε.comp Mε := by
    ext x
    simp only [Mε, Bε, ContinuousLinearMap.comp_apply]
    have h1 := congrArg (fun f => f (Sε x)) hSε_H_comm
    have h2 := congrArg (fun f => f (Sε x)) hSε_K_comm
    have h3 := congrArg (fun f => f (Sε (Sε x))) hHK
    simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3
    rw [h1, h2, h3]
  have hdiffK_norm : ‖(Mε - ContinuousLinearMap.id ℂ ℌ).comp K‖ ≤ ε := by
    have heq : (Mε - ContinuousLinearMap.id ℂ ℌ).comp K = (-(ε : ℂ)) • Mε := by
      have hneg : Mε - ContinuousLinearMap.id ℂ ℌ = (-(ε : ℂ)) • Sε := by
        ext x
        have hx : x - Mε x = (ε : ℂ) • Sε x := congrArg (fun f => f x) hMε_one_sub
        change Mε x - x = (-(ε : ℂ)) • Sε x
        rw [neg_smul, ← hx]; abel
      rw [hneg, ContinuousLinearMap.smul_comp, hSε_K_comm]
    rw [heq, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
    exact mul_le_of_le_one_right hεpos.le hMε_norm
  have hDK_norm : ‖(Bε.comp (ContinuousLinearMap.id ℂ ℌ - Mε)).comp K‖ ≤ η := by
    have heq : (Bε.comp (ContinuousLinearMap.id ℂ ℌ - Mε)).comp K = (ε : ℂ) • (Bε.comp Mε) := by
      rw [hMε_one_sub, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_assoc, hSε_K_comm]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
    calc ε * ‖Bε.comp Mε‖
        ≤ ε * (‖Bε‖ * ‖Mε‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le Bε Mε
      _ ≤ ε * (η⁻¹ * 1) := by gcongr
      _ = η := by rw [mul_one]; dsimp only [ε]; field_simp [hηpos.ne']
  exact ⟨Mε, Bε, hMε_norm, hBε_sa, hMε_Bε_comm, hdiffK_norm, hDK_norm,
    fun x => hK_mem (Sε x), fun x hx => hTK (Sε x) hx⟩

/-- Action of `(dGammaSectorPre n T).closure` on `SymHilbert.map n M` when `M` maps into `D(T)`
and `T ∘ M = B`. -/
private lemma dGammaSectorPre_closure_apply_map (n : ℕ) (T : SelfAdjointOperator ℌ)
    (M B : ℌ →L[ℂ] ℌ) (hM_mem : ∀ x, M x ∈ T.toPMap.domain)
    (hTM : ∀ x (hx : M x ∈ T.toPMap.domain), T.toPMap ⟨M x, hx⟩ = B x) :
    let A_tensor : TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
      ∑ j : Fin n, TensorPowerHilbert.mapPi n (Function.update (fun _ => M) j B)
    let A : SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ :=
      (SymHilbert.ofTensor n).comp (A_tensor.comp (SymHilbert.toTensor n).toContinuousLinearMap)
    (symProj n ℌ).comp A_tensor = A_tensor.comp (symProj n ℌ) ∧
    ∀ u : SymHilbert n ℌ,
      ∃ (hm : SymHilbert.map n M u ∈ (dGammaSectorPre n T.toPMap).closure.domain),
        (dGammaSectorPre n T.toPMap).closure ⟨SymHilbert.map n M u, hm⟩ = A u := by
  intro A_tensor A
  have hcl : (dGammaSectorPre n T.toPMap).IsClosable :=
    (dGammaSectorPre_isSymmetric n T.isSymmetric).isClosable (dense_symCore n T.dense_domain)
  have hA_comm_sym : (symProj n ℌ).comp A_tensor = A_tensor.comp (symProj n ℌ) := by
    simp only [symProj, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      clm_sum_comp, clm_comp_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [A_tensor, clm_comp_sum, clm_sum_comp]
    rw [← Equiv.sum_comp σ (fun k =>
      (TensorPowerHilbert.mapPi n (Function.update (fun _ => M) k B)).comp
        (permUnitary n ℌ σ).toLinearIsometry.toContinuousLinearMap)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorPowerHilbert.permUnitary_comp_mapPi]
    congr 2
    funext i
    by_cases hi : i = σ j
    · subst hi; simp
    · have hne : σ.symm i ≠ j := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      simp [hi, hne]
  have hA_toTensor : ∀ u : SymHilbert n ℌ,
      SymHilbert.toTensor n (A u) = A_tensor (SymHilbert.toTensor n u) := fun u => by
    change symProj n ℌ (A_tensor (SymHilbert.toTensor n u)) = _
    have h := congrArg (fun f => f (SymHilbert.toTensor n u)) hA_comm_sym
    simpa only [ContinuousLinearMap.comp_apply, SymHilbert.symProj_toTensor] using h
  refine ⟨hA_comm_sym, fun u => ?_⟩
  have hgraph : (SymHilbert.map n M u, A u) ∈ (dGammaSectorPre n T.toPMap).closure.graph := by
    rw [← hcl.graph_closure_eq_closure_graph]
    have hdense_top : Dense (symCore n (⊤ : Submodule ℂ ℌ) : Set (SymHilbert n ℌ)) :=
      dense_symCore n dense_univ
    have hmem_core : ∀ w : SymHilbert n ℌ, w ∈ symCore n (⊤ : Submodule ℂ ℌ) →
        (SymHilbert.map n M w, A w) ∈ (dGammaSectorPre n T.toPMap).graph := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ =>
          (SymHilbert.map n M w, A w) ∈ (dGammaSectorPre n T.toPMap).graph)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨x, _, rfl⟩
        have hMx : SymHilbert.map n M (SymHilbert.symTprod x) =
            SymHilbert.symTprod (fun i => ((⟨M (x i), hM_mem (x i)⟩ : T.toPMap.domain) : ℌ)) :=
          SymHilbert.map_symTprod n M x
        rw [LinearPMap.mem_graph_iff]
        refine ⟨⟨SymHilbert.map n M (SymHilbert.symTprod x),
            hMx.symm ▸ symTprod_mem_symCore (fun i => ⟨M (x i), hM_mem (x i)⟩)⟩, rfl, ?_⟩
        have heq_sub : (⟨SymHilbert.map n M (SymHilbert.symTprod x),
              hMx.symm ▸ symTprod_mem_symCore (fun i => ⟨M (x i), hM_mem (x i)⟩)⟩ :
            (dGammaSectorPre n T.toPMap).domain) =
            ⟨SymHilbert.symTprod (fun i => ((⟨M (x i), hM_mem (x i)⟩ : T.toPMap.domain) : ℌ)),
              symTprod_mem_symCore (fun i => ⟨M (x i), hM_mem (x i)⟩)⟩ :=
          Subtype.ext hMx
        rw [heq_sub, dGammaSectorPre_symTprod]
        apply (SymHilbert.toTensor n).injective
        rw [hA_toTensor, map_sum]
        change ∑ j : Fin n, symProj n ℌ (TensorPowerHilbert.tprodH
            (Function.update (fun i => M (x i)) j (T.toPMap ⟨M (x j), hM_mem (x j)⟩))) =
          A_tensor (symProj n ℌ (TensorPowerHilbert.tprodH x))
        have h := congrArg (fun f => f (TensorPowerHilbert.tprodH x)) hA_comm_sym.symm
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [h]
        simp only [A_tensor, FunLike.coe_sum, Finset.sum_apply, map_sum,
          TensorPowerHilbert.mapPi_tprodH]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
        funext i
        by_cases hij : i = j
        · subst hij; simp [hTM]
        · simp [hij]
      · simp only [map_zero]; exact Submodule.zero_mem _
      · intro w₁ w₂ _ _ h₁ h₂
        simpa only [map_add, Prod.mk_add_mk] using Submodule.add_mem _ h₁ h₂
      · intro c w₁ _ h₁
        simpa only [map_smul, Prod.smul_mk] using Submodule.smul_mem _ c h₁
    have hcont : Continuous (fun w : SymHilbert n ℌ => (SymHilbert.map n M w, A w)) :=
      (SymHilbert.map n M).continuous.prodMk A.continuous
    have hu_cl : u ∈ closure (symCore n (⊤ : Submodule ℂ ℌ) : Set (SymHilbert n ℌ)) := by
      rw [dense_iff_closure_eq.mp hdense_top]; trivial
    exact ((dGammaSectorPre n T.toPMap).graph.isClosed_topologicalClosure.preimage hcont).closure_subset_iff.mpr
      (fun w hw => Submodule.le_topologicalClosure _ (hmem_core w hw)) hu_cl
  rw [LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨w, hw1, hw2⟩ := hgraph
  dsimp only at hw1 hw2
  refine ⟨hw1 ▸ w.2, ?_⟩
  have hweq : (⟨SymHilbert.map n M u, hw1 ▸ w.2⟩ : (dGammaSectorPre n T.toPMap).closure.domain) = w :=
    Subtype.ext hw1.symm
  rw [hweq, hw2]

/-- Single `ε`-step approximation bound in `range ((dGammaSectorPre n T).closure - z)`. -/
private lemma dGammaSectorPre_approx_step (n : ℕ) (T : SelfAdjointOperator ℌ)
    (K M B : ℌ →L[ℂ] ℌ) (hK_norm : ‖K‖ ≤ 1) (hM_norm : ‖M‖ ≤ 1)
    (hB_sa : IsSelfAdjoint B) (hMB : M.comp B = B.comp M)
    (hM_mem : ∀ x, M x ∈ T.toPMap.domain)
    (hTM : ∀ x (hx : M x ∈ T.toPMap.domain), T.toPMap ⟨M x, hx⟩ = B x)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hdiffK : ‖(M - ContinuousLinearMap.id ℂ ℌ).comp K‖ ≤ ε₁)
    (hDK : ‖(B.comp (ContinuousLinearMap.id ℂ ℌ - M)).comp K‖ ≤ ε₂)
    {z : ℂ} (hz : z.im ≠ 0) (hzim : 1 ≤ |z.im|) (v : SymHilbert n ℌ) :
    ∃ w ∈ LinearMap.range (((dGammaSectorPre n T.toPMap).closure.subScalar z).toFun),
      ‖w - SymHilbert.map n K v‖ ≤ ((n : ℝ) * ε₁ + (n : ℝ) * ε₂) * ‖v‖ := by
  let S := (dGammaSectorPre n T.toPMap).closure
  let A_tensor : TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
    ∑ j : Fin n, TensorPowerHilbert.mapPi n (Function.update (fun _ => M) j B)
  let A : SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ :=
    (SymHilbert.ofTensor n).comp (A_tensor.comp (SymHilbert.toTensor n).toContinuousLinearMap)
  obtain ⟨hA_comm_sym, hM_in_S⟩ := dGammaSectorPre_closure_apply_map n T M B hM_mem hTM
  have hA_toTensor : ∀ u : SymHilbert n ℌ,
      SymHilbert.toTensor n (A u) = A_tensor (SymHilbert.toTensor n u) := fun u => by
    change symProj n ℌ (A_tensor (SymHilbert.toTensor n u)) = _
    have h := congrArg (fun f => f (SymHilbert.toTensor n u)) hA_comm_sym
    simpa only [ContinuousLinearMap.comp_apply, SymHilbert.symProj_toTensor] using h
  let B_n : SelfAdjointOperator (SymHilbert n ℌ) :=
    SelfAdjointOperator.ofCLM (dGammaSectorBounded n B) (dGammaSectorBounded_isSelfAdjoint n hB_sa)
  have hRes_n := mem_operatorResolventSet_of_im_ne_zero B_n.isSelfAdjoint hz
  let Rz : SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ := resolvent B_n.toPMap z
  have hRz_norm : ‖Rz‖ ≤ 1 := hRes_n.2.trans (inv_le_one_of_one_le₀ hzim)
  have hRz_spec : ∀ u, dGammaSectorBounded n B (Rz u) - z • Rz u = u := fun u =>
    subScalar_resolvent_apply hRes_n.1 u
  let D_tensor : TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ :=
    ∑ j : Fin n, TensorPowerHilbert.mapPi n
      (Function.update (fun _ => M) j (B.comp (ContinuousLinearMap.id ℂ ℌ - M)))
  have hD_tensor_eq : A_tensor - (TensorPowerHilbert.map n M).comp (TensorPowerHilbert.dGammaBounded n B) =
      D_tensor := by
    have hcomm1 : (TensorPowerHilbert.map n M).comp (TensorPowerHilbert.dGammaBounded n B) =
        ∑ j : Fin n, TensorPowerHilbert.mapPi n (Function.update (fun _ => M) j (M.comp B)) := by
      simp only [TensorPowerHilbert.dGammaBounded, clm_comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← TensorPowerHilbert.mapPi_const, TensorPowerHilbert.slotOp,
        ← TensorPowerHilbert.mapPi_comp]
      congr 1; funext i; by_cases hij : i = j <;> simp [hij]
    rw [hcomm1]
    simp only [A_tensor, D_tensor, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorPowerHilbert.mapPi_update_sub]
    congr 2
    ext y
    have hc := congrArg (fun f => f y) hMB
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub] at hc ⊢
    rw [hc]
  let D : SymHilbert n ℌ →L[ℂ] SymHilbert n ℌ :=
    A - (SymHilbert.map n M).comp (dGammaSectorBounded n B)
  have hD_toTensor : ∀ u : SymHilbert n ℌ,
      SymHilbert.toTensor n (D u) = D_tensor (SymHilbert.toTensor n u) := fun u => by
    have h1 := congrArg (fun f => f (SymHilbert.toTensor n u)) hD_tensor_eq
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply] at h1
    change SymHilbert.toTensor n (A u - SymHilbert.map n M (dGammaSectorBounded n B u)) = _
    rw [map_sub, hA_toTensor, SymHilbert.toTensor_map, toTensor_dGammaSectorBounded]
    exact h1
  -- Commutation `D ∘ B_n = B_n ∘ D`, hence `D ∘ Rz = Rz ∘ D`.
  have hD_comm_Bn : D.comp (dGammaSectorBounded n B) = (dGammaSectorBounded n B).comp D := by
    have hM_comm : (SymHilbert.map n M).comp (dGammaSectorBounded n B) =
        (dGammaSectorBounded n B).comp (SymHilbert.map n M) := by
      refine SymHilbert.ext_symTprod fun x => ?_
      apply (SymHilbert.toTensor n).injective
      simp only [ContinuousLinearMap.comp_apply, SymHilbert.toTensor_map,
        toTensor_dGammaSectorBounded]
      have hcomp : (TensorPowerHilbert.map n M).comp (TensorPowerHilbert.dGammaBounded n B) =
          (TensorPowerHilbert.dGammaBounded n B).comp (TensorPowerHilbert.map n M) := by
        simp only [TensorPowerHilbert.dGammaBounded, clm_comp_sum, clm_sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorPowerHilbert.mapPi_const, TensorPowerHilbert.slotOp,
          ← TensorPowerHilbert.mapPi_comp, ← TensorPowerHilbert.mapPi_comp]
        congr 1; funext i; by_cases hij : i = j <;> simp [hij, hMB]
      exact congrArg (fun f => f (SymHilbert.toTensor n (SymHilbert.symTprod x))) hcomp
    have hA_comm : A.comp (dGammaSectorBounded n B) = (dGammaSectorBounded n B).comp A := by
      refine SymHilbert.ext_symTprod fun x => ?_
      apply (SymHilbert.toTensor n).injective
      simp only [ContinuousLinearMap.comp_apply, hA_toTensor, toTensor_dGammaSectorBounded]
      have hcomp : A_tensor.comp (TensorPowerHilbert.dGammaBounded n B) =
          (TensorPowerHilbert.dGammaBounded n B).comp A_tensor := by
        simp only [A_tensor, TensorPowerHilbert.dGammaBounded, clm_sum_comp, clm_comp_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [TensorPowerHilbert.slotOp, ← TensorPowerHilbert.mapPi_comp,
          ← TensorPowerHilbert.mapPi_comp]
        congr 1; funext i
        by_cases hij : i = j
        · subst hij
          by_cases hjl : i = l
          · subst hjl; simp
          · simp [hjl]
        · by_cases hil : i = l
          · subst hil; simp [hij, hMB]
          · simp [hij, hil]
      exact congrArg (fun f => f (SymHilbert.toTensor n (SymHilbert.symTprod x))) hcomp
    ext y
    have h1 := congrArg (fun f => f y) hA_comm
    have h2 := congrArg (fun f => f (dGammaSectorBounded n B y)) hM_comm
    simp only [D, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      map_sub] at h1 h2 ⊢
    rw [h1, h2]
  have hD_comm_Rz : D.comp Rz = Rz.comp D := by
    ext y
    have h1 : dGammaSectorBounded n B (D (Rz y)) - z • D (Rz y) = D y := by
      have hc := congrArg (fun f => f (Rz y)) hD_comm_Bn.symm
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, ← map_smul, ← map_sub, hRz_spec y]
    have h2 : Rz (dGammaSectorBounded n B (D (Rz y)) - z • D (Rz y)) = D (Rz y) :=
      resolvent_subScalar_apply hRes_n.1 ⟨D (Rz y), trivial⟩
    rw [h1] at h2
    exact h2.symm
  -- Produce `w := (S - z) (M^{⊗n} Rz (K^{⊗n} v))`.
  let u : SymHilbert n ℌ := Rz (SymHilbert.map n K v)
  obtain ⟨hm, hSu⟩ := hM_in_S u
  let w : SymHilbert n ℌ := S.subScalar z ⟨SymHilbert.map n M u, hm⟩
  refine ⟨w, ⟨⟨SymHilbert.map n M u, hm⟩, rfl⟩, ?_⟩
  have hw_eq : w - SymHilbert.map n K v =
      (SymHilbert.map n M (SymHilbert.map n K v) - SymHilbert.map n K v) +
        Rz (D (SymHilbert.map n K v)) := by
    have hw1 : w = A u - z • SymHilbert.map n M u := by
      change S ⟨SymHilbert.map n M u, hm⟩ - z • SymHilbert.map n M u = _
      rw [hSu]
    have hw2 : A u = SymHilbert.map n M (dGammaSectorBounded n B u) + D u := by
      simp [D]
    have hw3 : SymHilbert.map n M (dGammaSectorBounded n B u) - z • SymHilbert.map n M u =
        SymHilbert.map n M (SymHilbert.map n K v) := by
      rw [← map_smul, ← map_sub, hRz_spec]
    have hw4 : D u = Rz (D (SymHilbert.map n K v)) :=
      congrArg (fun f => f (SymHilbert.map n K v)) hD_comm_Rz
    rw [hw1, hw2, ← hw4]
    calc (SymHilbert.map n M (dGammaSectorBounded n B u) + D u) - z • SymHilbert.map n M u -
            SymHilbert.map n K v
        = (SymHilbert.map n M (dGammaSectorBounded n B u) - z • SymHilbert.map n M u -
            SymHilbert.map n K v) + D u := by abel
      _ = (SymHilbert.map n M (SymHilbert.map n K v) - SymHilbert.map n K v) + D u := by
          rw [hw3]
  have hMK_norm : ‖M.comp K‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le M K).trans
      ((mul_le_mul hM_norm hK_norm (norm_nonneg _) zero_le_one).trans (by norm_num))
  -- Term 1 bound: `‖(M^{⊗n} - 1) K^{⊗n} v‖ ≤ n * ε₁ * ‖v‖`.
  have hterm1 : ‖SymHilbert.map n M (SymHilbert.map n K v) - SymHilbert.map n K v‖ ≤
      (n : ℝ) * ε₁ * ‖v‖ := by
    rw [← (SymHilbert.toTensor n).norm_map, map_sub, SymHilbert.toTensor_map,
      SymHilbert.toTensor_map]
    let u0 : TensorPowerHilbert n ℌ := SymHilbert.toTensor n v
    let G : ℕ → TensorPowerHilbert n ℌ →L[ℂ] TensorPowerHilbert n ℌ := fun k =>
      TensorPowerHilbert.mapPi n (fun i : Fin n => if i.1 < k then M.comp K else K)
    have hG0 : G 0 = TensorPowerHilbert.map n K :=
      TensorPowerHilbert.ext_tprodH fun x => by simp [G]
    have hGn : G n = (TensorPowerHilbert.map n M).comp (TensorPowerHilbert.map n K) :=
      TensorPowerHilbert.ext_tprodH fun x => by
        simp only [G, TensorPowerHilbert.mapPi_tprodH, ContinuousLinearMap.comp_apply,
          TensorPowerHilbert.map_tprodH]
        congr 1; funext i; simp [i.2]
    have hGstep : ∀ j : Fin n, G (j.1 + 1) - G j.1 =
        TensorPowerHilbert.mapPi n (fun i : Fin n =>
          if i.1 < j.1 then M.comp K
          else if i = j then (M - ContinuousLinearMap.id ℂ ℌ).comp K else K) := fun j => by
      have h1 : G (j.1 + 1) = TensorPowerHilbert.mapPi n
          (Function.update (fun i : Fin n => if i.1 < j.1 then M.comp K else K) j (M.comp K)) := by
        dsimp only [G]
        congr 1; funext i
        by_cases hij : i = j
        · subst hij; simp
        · have hlt : (i < j) ↔ (i ≤ j) := lt_iff_le_and_ne.trans (and_iff_left hij)
          simp only [Function.update_of_ne hij, Nat.lt_succ_iff]
          exact if_congr hlt.symm rfl rfl
      have h2 : G j.1 = TensorPowerHilbert.mapPi n
          (Function.update (fun i : Fin n => if i.1 < j.1 then M.comp K else K) j K) := by
        dsimp only [G]
        congr 1; funext i; by_cases hij : i = j <;> simp [hij]
      rw [h1, h2, ← TensorPowerHilbert.mapPi_update_sub]
      congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp [ContinuousLinearMap.sub_comp]
      · simp [hij]
    have hMK_sub : (TensorPowerHilbert.map n M).comp (TensorPowerHilbert.map n K) -
          TensorPowerHilbert.map n K =
        ∑ j : Fin n, TensorPowerHilbert.mapPi n (fun i : Fin n =>
          if i.1 < j.1 then M.comp K
          else if i = j then (M - ContinuousLinearMap.id ℂ ℌ).comp K else K) := by
      rw [← hGn, ← hG0]
      simp_rw [← hGstep, Fin.sum_univ_eq_sum_range (fun k => G (k + 1) - G k) n]
      have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, (G (k + 1) - G k) = G m - G 0 := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; abel
      exact (hsum n).symm
    have happ := congrArg (fun f => f u0) hMK_sub
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_sum, Finset.sum_apply] at happ
    rw [happ]
    calc ‖∑ j : Fin n, TensorPowerHilbert.mapPi n (fun i : Fin n =>
            if i.1 < j.1 then M.comp K
            else if i = j then (M - ContinuousLinearMap.id ℂ ℌ).comp K else K) u0‖
        ≤ ∑ j : Fin n, ‖TensorPowerHilbert.mapPi n (fun i : Fin n =>
            if i.1 < j.1 then M.comp K
            else if i = j then (M - ContinuousLinearMap.id ℂ ℌ).comp K else K) u0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, ε₁ * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (ContinuousLinearMap.le_opNorm _ u0).trans ?_
          rw [(SymHilbert.toTensor n).norm_map]
          gcongr
          refine (TensorPowerHilbert.norm_mapPi_le n _).trans ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          have hj_term : ‖(if j.1 < j.1 then M.comp K
              else if j = j then (M - ContinuousLinearMap.id ℂ ℌ).comp K else K)‖ ≤ ε₁ := by
            simpa using hdiffK
          have hrest : ∏ i ∈ Finset.univ.erase j,
              ‖(if i.1 < j.1 then M.comp K
                else if i = j then (M - ContinuousLinearMap.id ℂ ℌ).comp K else K)‖ ≤ 1 := by
            refine prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun i hi => ?_
            have hne : i ≠ j := Finset.ne_of_mem_erase hi
            split_ifs
            · exact hMK_norm
            · exact hK_norm
          calc _ ≤ ε₁ * 1 := mul_le_mul hj_term hrest
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε₁
            _ = ε₁ := mul_one _
      _ = (n : ℝ) * ε₁ * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  -- Term 2 bound: `‖Rz (D (K^{⊗n} v))‖ ≤ n * ε₂ * ‖v‖`.
  have hterm2 : ‖Rz (D (SymHilbert.map n K v))‖ ≤ (n : ℝ) * ε₂ * ‖v‖ := by
    refine (ContinuousLinearMap.le_opNorm Rz _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hRz_norm).trans ?_
    rw [← (SymHilbert.toTensor n).norm_map, hD_toTensor, SymHilbert.toTensor_map]
    have hsum_comp : D_tensor.comp (TensorPowerHilbert.map n K) =
        ∑ j : Fin n, TensorPowerHilbert.mapPi n
          (Function.update (fun _ => M.comp K) j
            ((B.comp (ContinuousLinearMap.id ℂ ℌ - M)).comp K)) := by
      simp only [D_tensor, clm_sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← TensorPowerHilbert.mapPi_const, ← TensorPowerHilbert.mapPi_comp]
      congr 1; funext i; by_cases hij : i = j <;> simp [hij]
    have happ := congrArg (fun f => f (SymHilbert.toTensor n v)) hsum_comp
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum,
      Finset.sum_apply] at happ
    rw [happ]
    calc ‖∑ j : Fin n, TensorPowerHilbert.mapPi n
            (Function.update (fun _ => M.comp K) j
              ((B.comp (ContinuousLinearMap.id ℂ ℌ - M)).comp K)) (SymHilbert.toTensor n v)‖
        ≤ ∑ j : Fin n, ‖TensorPowerHilbert.mapPi n
            (Function.update (fun _ => M.comp K) j
              ((B.comp (ContinuousLinearMap.id ℂ ℌ - M)).comp K)) (SymHilbert.toTensor n v)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, ε₂ * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [(SymHilbert.toTensor n).norm_map]
          gcongr
          refine (TensorPowerHilbert.norm_mapPi_le n _).trans ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          simp only [Function.update_self]
          have hrest : ∏ i ∈ Finset.univ.erase j,
              ‖Function.update (fun _ => M.comp K) j
                ((B.comp (ContinuousLinearMap.id ℂ ℌ - M)).comp K) i‖ ≤ 1 := by
            refine prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            exact hMK_norm
          calc _ ≤ ε₂ * 1 := mul_le_mul hDK hrest
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε₂
            _ = ε₂ := mul_one _
      _ = (n : ℝ) * ε₂ * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hw_eq]
  calc ‖(SymHilbert.map n M (SymHilbert.map n K v) - SymHilbert.map n K v) +
          Rz (D (SymHilbert.map n K v))‖
      ≤ ‖SymHilbert.map n M (SymHilbert.map n K v) - SymHilbert.map n K v‖ +
        ‖Rz (D (SymHilbert.map n K v))‖ := norm_add_le _ _
    _ ≤ (n : ℝ) * ε₁ * ‖v‖ + (n : ℝ) * ε₂ * ‖v‖ := add_le_add hterm1 hterm2
    _ = ((n : ℝ) * ε₁ + (n : ℝ) * ε₂) * ‖v‖ := by ring

/-- Essential self-adjointness of `dGammaSectorPre n T` for EVERY `T : SelfAdjointOperator ℌ`. -/
theorem dGammaSectorPre_isEssentiallySelfAdjoint (n : ℕ) (T : SelfAdjointOperator ℌ) :
    (dGammaSectorPre n T.toPMap).IsEssentiallySelfAdjoint := by
  have hD : (dGammaSectorPre n T.toPMap).IsDenselyDefined :=
    dense_symCore n T.dense_domain
  have hsym : (dGammaSectorPre n T.toPMap).IsSymmetric :=
    dGammaSectorPre_isSymmetric n T.isSymmetric
  have hcl : (dGammaSectorPre n T.toPMap).IsClosable := hsym.isClosable hD
  refine ⟨hcl, ?_⟩
  let S : SymHilbert n ℌ →ₗ.[ℂ] SymHilbert n ℌ := (dGammaSectorPre n T.toPMap).closure
  have hS_sym : S.IsSymmetric := hsym.closure_isSymmetric hD
  have hS_closed : S.IsClosed := hcl.closure_isClosed
  obtain ⟨K, H, hK_sa, hH_sa, hK_pos, hK_norm, hK_inj, hHK, hH_sq, hK_mem, hTK⟩ :=
    resolvent_data_for_selfAdjoint T
  have hK_dense : Dense (LinearMap.range K.toLinearMap : Set ℌ) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : (LinearMap.range K.toLinearMap).topologicalClosure = ⊤ by rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hKy0 : K y = 0 := by
      have h0 : ⟪K y, K y⟫_ℂ = 0 := by
        rw [Submodule.mem_orthogonal'] at hy
        have hK_adj : ContinuousLinearMap.adjoint K = K := hK_sa
        calc ⟪K y, K y⟫_ℂ = ⟪y, ContinuousLinearMap.adjoint K (K y)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right K y (K y)).symm
          _ = ⟪y, K (K y)⟫_ℂ := by rw [hK_adj]
          _ = 0 := hy (K (K y)) ⟨K y, rfl⟩
      exact inner_self_eq_zero.mp h0
    exact hK_inj (hKy0.trans (map_zero K).symm)
  have hKn_dense : Dense (LinearMap.range (SymHilbert.map n K).toLinearMap : Set (SymHilbert n ℌ)) := by
    have hsub : (symCore n (LinearMap.range K.toLinearMap) : Set (SymHilbert n ℌ)) ⊆
        (LinearMap.range (SymHilbert.map n K).toLinearMap : Set (SymHilbert n ℌ)) := by
      intro u hu
      have hle : symCore n (LinearMap.range K.toLinearMap) ≤
          LinearMap.range (SymHilbert.map n K).toLinearMap := by
        rw [symCore, Submodule.span_le]
        rintro v ⟨x, hx, rfl⟩
        choose y hy using hx
        refine ⟨SymHilbert.symTprod y, ?_⟩
        change SymHilbert.map n K (SymHilbert.symTprod y) = SymHilbert.symTprod x
        rw [SymHilbert.map_symTprod]
        congr 1; funext i; exact hy i
      exact hle hu
    exact (dense_symCore n hK_dense).mono hsub
  have hrange_top : ∀ z : ℂ, z.im ≠ 0 → 1 ≤ |z.im| →
      LinearMap.range (S.subScalar z).toFun = ⊤ := by
    intro z hz hzim
    have hclosed_r : IsClosed (LinearMap.range (S.subScalar z).toFun : Set (SymHilbert n ℌ)) :=
      hS_sym.isClosed_range_subScalar hS_closed hz
    suffices hmem_Kn : ∀ v : SymHilbert n ℌ,
        SymHilbert.map n K v ∈ (LinearMap.range (S.subScalar z).toFun : Set (SymHilbert n ℌ)) by
      have hsub : (LinearMap.range (SymHilbert.map n K).toLinearMap : Set (SymHilbert n ℌ)) ⊆
          (LinearMap.range (S.subScalar z).toFun : Set (SymHilbert n ℌ)) := by
        rintro _ ⟨v, rfl⟩; exact hmem_Kn v
      have hdense_r : Dense (LinearMap.range (S.subScalar z).toFun : Set (SymHilbert n ℌ)) :=
        hKn_dense.mono hsub
      rw [Submodule.eq_top_iff']
      intro u
      have : u ∈ (LinearMap.range (S.subScalar z).toFun : Set (SymHilbert n ℌ)) := by
        rw [← hclosed_r.closure_eq, hdense_r.closure_eq]; trivial
      exact this
    intro v
    rw [← hclosed_r.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    let C : ℝ := (n : ℝ) * ‖v‖ + 1
    have hCpos : 0 < C := by positivity
    let η : ℝ := min 1 (δ / (2 * C))
    have hηpos : 0 < η := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hηle1 : η ≤ 1 := min_le_left _ _
    obtain ⟨Mε, Bε, hMε_norm, hBε_sa, hMB, hdiffK, hDK, hMε_mem, hTMε⟩ :=
      resolvent_approx_data T K H hK_sa hH_sa hK_pos hHK hH_sq hK_mem hTK hηpos
    obtain ⟨w, hw_mem, hw_dist⟩ :=
      dGammaSectorPre_approx_step n T K Mε Bε hK_norm hMε_norm hBε_sa hMB hMε_mem hTMε
        (sq_nonneg η) hηpos.le hdiffK hDK hz hzim v
    refine ⟨w, hw_mem, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖w - SymHilbert.map n K v‖
        ≤ ((n : ℝ) * η ^ 2 + (n : ℝ) * η) * ‖v‖ := hw_dist
      _ ≤ ((n : ℝ) * η + (n : ℝ) * η) * ‖v‖ := by
          have hsq_le : η ^ 2 ≤ η := by nlinarith
          gcongr
      _ = 2 * ((n : ℝ) * ‖v‖) * η := by ring
      _ < 2 * C * η := by
          have hlt : (n : ℝ) * ‖v‖ < C := by dsimp only [C]; linarith
          nlinarith
      _ ≤ 2 * C * (δ / (2 * C)) := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp [hCpos.ne']
  exact isSelfAdjoint_of_range_subScalar_pm_I hS_sym (μ := 1) one_ne_zero
    (by rw [Complex.ofReal_one, one_mul]; exact hrange_top Complex.I (by simp) (by simp))
    (by rw [Complex.ofReal_one, one_mul]; exact hrange_top (-Complex.I) (by simp) (by simp))

/-- Self-adjoint `n`-particle second quantization `dΓ_n(T)` on `SymHilbert n ℌ`. -/
def dGammaSector (n : ℕ) (T : SelfAdjointOperator ℌ) : SelfAdjointOperator (SymHilbert n ℌ) where
  toPMap := (dGammaSectorPre n T.toPMap).closure
  isSelfAdjoint := (dGammaSectorPre_isEssentiallySelfAdjoint n T).2

lemma dGammaSectorPre_le_dGammaSector (n : ℕ) (T : SelfAdjointOperator ℌ) :
    dGammaSectorPre n T.toPMap ≤ (dGammaSector n T).toPMap :=
  (dGammaSectorPre n T.toPMap).le_closure

lemma dGammaSector_isSemiboundedBelow (n : ℕ) (T : SelfAdjointOperator ℌ) {c : ℝ}
    (hT : T.toPMap.IsSemiboundedBelow c) :
    (dGammaSector n T).toPMap.IsSemiboundedBelow ((n : ℝ) * c) := by
  refine ⟨(dGammaSector n T).isSymmetric, fun u => ?_⟩
  have hcl := (dGammaSectorPre_isEssentiallySelfAdjoint n T).1
  have hpre := dGammaSectorPre_isSemiboundedBelow n hT
  have hgraph : ((u : SymHilbert n ℌ), (dGammaSector n T).toPMap u) ∈
      (dGammaSectorPre n T.toPMap).graph.topologicalClosure := by
    rw [hcl.graph_closure_eq_closure_graph]
    exact (dGammaSector n T).toPMap.mem_graph u
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hle_seq : ∀ k, ((n : ℝ) * c) * ‖(seq k).1‖ ^ 2 ≤ (⟪(seq k).1, (seq k).2⟫_ℂ).re := fun k => by
    have hmk : seq k ∈ (dGammaSectorPre n T.toPMap).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    rw [← hw1, ← hw2]
    exact hpre.2 w
  have ht1 : Tendsto (fun k => ((n : ℝ) * c) * ‖(seq k).1‖ ^ 2) atTop
      (𝓝 (((n : ℝ) * c) * ‖(u : SymHilbert n ℌ)‖ ^ 2)) :=
    tendsto_const_nhds.mul (((continuous_fst.tendsto _).comp hseq_tend).norm.pow 2)
  have ht2 : Tendsto (fun k => (⟪(seq k).1, (seq k).2⟫_ℂ).re) atTop
      (𝓝 (⟪(u : SymHilbert n ℌ), (dGammaSector n T).toPMap u⟫_ℂ).re) :=
    (Complex.continuous_re.comp continuous_inner).continuousAt.tendsto.comp hseq_tend
  exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hle_seq)

lemma dGammaSector_ofCLM (n : ℕ) (B : ℌ →L[ℂ] ℌ) (hB : IsSelfAdjoint B) :
    dGammaSector n (SelfAdjointOperator.ofCLM B hB) =
      SelfAdjointOperator.ofCLM (dGammaSectorBounded n B)
        (dGammaSectorBounded_isSelfAdjoint n hB) := by
  ext1
  have hle : dGammaSectorPre n (SelfAdjointOperator.ofCLM B hB).toPMap ≤
      (SelfAdjointOperator.ofCLM (dGammaSectorBounded n B)
        (dGammaSectorBounded_isSelfAdjoint n hB)).toPMap := by
    refine ⟨le_top, fun u v huv => ?_⟩
    let TB := (SelfAdjointOperator.ofCLM B hB).toPMap
    have hu : u.1 ∈ LinearMap.range
        ((SymHilbert.ofTensor n).toLinearMap.comp (inclTensorPre n TB.domain).toLinearMap) := by
      rw [range_ofTensor_inclTensorPre]; exact u.2
    obtain ⟨a, ha⟩ := hu
    have hequ : u = ⟨SymHilbert.ofTensor n (inclTensorPre n TB.domain a), by
        change _ ∈ symCore n TB.domain; rw [← range_ofTensor_inclTensorPre]; exact ⟨a, rfl⟩⟩ :=
      Subtype.ext ha.symm
    rw [hequ, dGammaSectorPre_of_incl]
    have hveq : (v : SymHilbert n ℌ) = SymHilbert.ofTensor n (inclTensorPre n TB.domain a) := by
      rw [← huv, ← ha]; rfl
    change SymHilbert.ofTensor n (dGammaAlg n TB a) = dGammaSectorBounded n B (v : SymHilbert n ℌ)
    rw [hveq]
    have hstep : ∀ q : TensorPowerPre n TB.domain,
        SymHilbert.ofTensor n (dGammaAlg n TB q) =
          dGammaSectorBounded n B (SymHilbert.ofTensor n (inclTensorPre n TB.domain q)) := fun q => by
      induction q using TensorPowerPre.induction_on with
      | smul_tprod r x =>
        rw [map_smul, map_smul, map_smul, map_smul, map_smul, dGammaAlg_tprod, inclTensorPre_tprod,
          map_sum]
        congr 1
        change ∑ j : Fin n, SymHilbert.symTprod (Function.update (fun i => (x i : ℌ)) j (B (x j))) =
          dGammaSectorBounded n B (SymHilbert.symTprod (fun i => (x i : ℌ)))
        exact (dGammaSectorBounded_symTprod n B (fun i => (x i : ℌ))).symm
      | add a₁ a₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, map_add, h₁, h₂]
    exact hstep a
  have hcl_le : (dGammaSector n (SelfAdjointOperator.ofCLM B hB)).toPMap ≤
      (SelfAdjointOperator.ofCLM (dGammaSectorBounded n B)
        (dGammaSectorBounded_isSelfAdjoint n hB)).toPMap := by
    have hcl_rhs := (SelfAdjointOperator.ofCLM (dGammaSectorBounded n B)
      (dGammaSectorBounded_isSelfAdjoint n hB)).isClosed
    have h1 := hcl_rhs.isClosable.closure_mono hle
    rwa [isClosed_closure_eq hcl_rhs] at h1
  exact isSelfAdjoint_eq_of_isSelfAdjoint_of_le
    (dGammaSector n (SelfAdjointOperator.ofCLM B hB)).isSelfAdjoint
    (SelfAdjointOperator.ofCLM (dGammaSectorBounded n B)
      (dGammaSectorBounded_isSelfAdjoint n hB)).isSelfAdjoint hcl_le

end EssentialSelfAdjoint

end UnboundedSector

/-! ### Full Fock-space additive second quantization `dGamma T` and `numberOp` -/

section FullDGamma

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

/-- Domain of `dΓ(T)` as the Hilbert-space direct sum of `D(dΓ_n(T))`. -/
def dGammaDomain (T : SelfAdjointOperator ℌ) : Submodule ℂ (FockSpace ℌ) where
  carrier := {ψ : FockSpace ℌ |
    ∃ (hmem : ∀ n : ℕ, ψ n ∈ (dGammaSector n T).toPMap.domain),
      Summable (fun n : ℕ => ‖(dGammaSector n T).toPMap ⟨ψ n, hmem n⟩‖ ^ 2)}
  zero_mem' := by
    refine ⟨fun n => Submodule.zero_mem _, ?_⟩
    have h0 : ∀ n : ℕ, ‖(dGammaSector n T).toPMap ⟨(0 : FockSpace ℌ) n, Submodule.zero_mem _⟩‖ ^ 2 = 0 := fun n => by
      have : (⟨(0 : FockSpace ℌ) n, Submodule.zero_mem _⟩ : (dGammaSector n T).toPMap.domain) = 0 := rfl
      rw [this, LinearPMap.map_zero, norm_zero, zero_pow two_ne_zero]
    simp_rw [h0]
    exact summable_zero
  add_mem' := by
    rintro ψ φ ⟨hψ, hsψ⟩ ⟨hφ, hsφ⟩
    refine ⟨fun n => Submodule.add_mem _ (hψ n) (hφ n), ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hsψ.add hsφ).mul_left 2)
    have hadd : (dGammaSector n T).toPMap ⟨(ψ + φ) n, Submodule.add_mem _ (hψ n) (hφ n)⟩ =
        (dGammaSector n T).toPMap ⟨ψ n, hψ n⟩ + (dGammaSector n T).toPMap ⟨φ n, hφ n⟩ :=
      LinearPMap.map_add (dGammaSector n T).toPMap ⟨ψ n, hψ n⟩ ⟨φ n, hφ n⟩
    rw [hadd]
    have htri := norm_add_le ((dGammaSector n T).toPMap ⟨ψ n, hψ n⟩)
      ((dGammaSector n T).toPMap ⟨φ n, hφ n⟩)
    nlinarith [htri, sq_nonneg (‖(dGammaSector n T).toPMap ⟨ψ n, hψ n⟩‖ -
      ‖(dGammaSector n T).toPMap ⟨φ n, hφ n⟩‖), norm_nonneg ((dGammaSector n T).toPMap ⟨ψ n, hψ n⟩),
      norm_nonneg ((dGammaSector n T).toPMap ⟨φ n, hφ n⟩),
      norm_nonneg ((dGammaSector n T).toPMap ⟨ψ n, hψ n⟩ + (dGammaSector n T).toPMap ⟨φ n, hφ n⟩)]
  smul_mem' := by
    rintro c ψ ⟨hψ, hsψ⟩
    refine ⟨fun n => Submodule.smul_mem _ c (hψ n), ?_⟩
    have heq : ∀ n : ℕ,
        ‖(dGammaSector n T).toPMap ⟨(c • ψ) n, Submodule.smul_mem _ c (hψ n)⟩‖ ^ 2 =
          ‖c‖ ^ 2 * ‖(dGammaSector n T).toPMap ⟨ψ n, hψ n⟩‖ ^ 2 := fun n => by
      have hsm : (dGammaSector n T).toPMap ⟨(c • ψ) n, Submodule.smul_mem _ c (hψ n)⟩ =
          c • (dGammaSector n T).toPMap ⟨ψ n, hψ n⟩ :=
        LinearPMap.map_smul (dGammaSector n T).toPMap c ⟨ψ n, hψ n⟩
      rw [hsm, norm_smul, mul_pow]
    simp_rw [heq]
    exact hsψ.mul_left (‖c‖ ^ 2)

/-- Underlying `LinearPMap` of `dΓ(T)` on `FockSpace ℌ`. -/
def dGammaPMap (T : SelfAdjointOperator ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ where
  domain := dGammaDomain T
  toFun :=
    { toFun := fun ψ =>
        ⟨fun n => (dGammaSector n T).toPMap ⟨ψ.1 n, ψ.2.1 n⟩, by
          refine memℓp_gen ?_
          simpa using ψ.2.2⟩
      map_add' := fun ψ φ => by
        ext n
        exact LinearPMap.map_add (dGammaSector n T).toPMap ⟨ψ.1 n, ψ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩
      map_smul' := fun c ψ => by
        ext n
        exact LinearPMap.map_smul (dGammaSector n T).toPMap c ⟨ψ.1 n, ψ.2.1 n⟩ }

lemma dGammaPMap_apply (T : SelfAdjointOperator ℌ) (ψ : (dGammaPMap T).domain) (n : ℕ) :
    (dGammaPMap T ψ) n = (dGammaSector n T).toPMap ⟨ψ.1 n, ψ.2.1 n⟩ :=
  rfl

lemma dGammaPMap_isSymmetric (T : SelfAdjointOperator ℌ) : (dGammaPMap T).IsSymmetric := by
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  exact (dGammaSector n T).isSymmetric ⟨φ.1 n, φ.2.1 n⟩ ⟨ψ.1 n, ψ.2.1 n⟩

lemma dGammaPMap_isSelfAdjoint (T : SelfAdjointOperator ℌ) : IsSelfAdjoint (dGammaPMap T) := by
  have hrange : ∀ z : ℂ, z.im ≠ 0 → 1 ≤ |z.im| →
      LinearMap.range ((dGammaPMap T).subScalar z).toFun = ⊤ := by
    intro z hz hzim
    rw [Submodule.eq_top_iff']
    intro η
    have hres : ∀ n : ℕ, z ∈ operatorResolventSet (dGammaSector n T).toPMap ∧
        ‖resolvent (dGammaSector n T).toPMap z‖ ≤ 1 := fun n => by
      have h := mem_operatorResolventSet_of_im_ne_zero (dGammaSector n T).isSelfAdjoint hz
      exact ⟨h.1, h.2.trans (inv_le_one_of_one_le₀ hzim)⟩
    let ψ_fun : ∀ n : ℕ, SymHilbert n ℌ := fun n =>
      resolvent (dGammaSector n T).toPMap z (η n)
    have hψ_norm : ∀ n : ℕ, ‖ψ_fun n‖ ≤ ‖η n‖ := fun n =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hres n).2)
    let ψ : FockSpace ℌ := ⟨ψ_fun, (lp.memℓp η).mono' hψ_norm⟩
    have hψ_dom : ∀ n : ℕ, ψ n ∈ (dGammaSector n T).toPMap.domain := fun n =>
      resolvent_mem_domain (hres n).1 (η n)
    have hψ_val : ∀ n : ℕ,
        (dGammaSector n T).toPMap ⟨ψ n, hψ_dom n⟩ = η n + z • ψ n := fun n => by
      have h := subScalar_resolvent_apply (hres n).1 (η n)
      exact eq_add_of_sub_eq h
    have hψ_sum : Summable (fun n : ℕ => ‖(dGammaSector n T).toPMap ⟨ψ n, hψ_dom n⟩‖ ^ 2) := by
      have hη_sum : Summable (fun n : ℕ => ‖η n‖ ^ 2) := by
        simpa using (lp.memℓp η).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        (hη_sum.mul_left (2 * (1 + ‖z‖ ^ 2)))
      rw [hψ_val n]
      have h1 : ‖η n + z • ψ n‖ ≤ ‖η n‖ + ‖z‖ * ‖η n‖ := by
        calc ‖η n + z • ψ n‖ ≤ ‖η n‖ + ‖z • ψ n‖ := norm_add_le _ _
          _ = ‖η n‖ + ‖z‖ * ‖ψ n‖ := by rw [norm_smul]
          _ ≤ ‖η n‖ + ‖z‖ * ‖η n‖ := by gcongr; exact hψ_norm n
      have h2 : (‖η n‖ + ‖z‖ * ‖η n‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) * ‖η n‖ ^ 2 := by
        nlinarith [sq_nonneg (‖η n‖ - ‖z‖ * ‖η n‖)]
      nlinarith [norm_nonneg (η n + z • ψ n), norm_nonneg (η n), norm_nonneg z]
    refine ⟨⟨ψ, hψ_dom, hψ_sum⟩, ?_⟩
    ext n
    change (dGammaSector n T).toPMap ⟨ψ n, hψ_dom n⟩ - z • ψ n = η n
    rw [hψ_val n, add_sub_cancel_right]
  exact isSelfAdjoint_of_range_subScalar_pm_I (dGammaPMap_isSymmetric T) (μ := 1) one_ne_zero
    (by rw [Complex.ofReal_one, one_mul]; exact hrange Complex.I (by simp) (by simp))
    (by rw [Complex.ofReal_one, one_mul]; exact hrange (-Complex.I) (by simp) (by simp))

/-- Additive second quantization `dΓ(T)` of an arbitrary self-adjoint operator `T` on `ℌ`. -/
def dGamma (T : SelfAdjointOperator ℌ) : SelfAdjointOperator (FockSpace ℌ) where
  toPMap := dGammaPMap T
  isSelfAdjoint := dGammaPMap_isSelfAdjoint T

lemma dGamma_mem_domain_iff (T : SelfAdjointOperator ℌ) (ψ : FockSpace ℌ) :
    ψ ∈ (dGamma T).toPMap.domain ↔
      ∃ (hmem : ∀ n : ℕ, ψ n ∈ (dGammaSector n T).toPMap.domain),
        Summable (fun n : ℕ => ‖(dGammaSector n T).toPMap ⟨ψ n, hmem n⟩‖ ^ 2) :=
  Iff.rfl

lemma dGamma_apply (T : SelfAdjointOperator ℌ) (ψ : (dGamma T).toPMap.domain) (n : ℕ) :
    ((dGamma T).toPMap ψ) n = (dGammaSector n T).toPMap ⟨ψ.1 n, ψ.2.1 n⟩ :=
  rfl

lemma sectorIncl_mem_dGamma (T : SelfAdjointOperator ℌ) (n : ℕ) {u : SymHilbert n ℌ}
    (hu : u ∈ (dGammaSector n T).toPMap.domain) :
    sectorIncl n u ∈ (dGamma T).toPMap.domain := by
  have hmem : ∀ m : ℕ, sectorIncl n u m ∈ (dGammaSector m T).toPMap.domain := fun m => by
    by_cases hmn : m = n
    · subst hmn; simpa [sectorIncl_apply_same] using hu
    · rw [sectorIncl_apply_ne hmn]; exact Submodule.zero_mem _
  refine ⟨hmem, ?_⟩
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  have hne : m ≠ n := Finset.notMem_singleton.mp hm
  have h0 : (⟨sectorIncl n u m, hmem m⟩ : (dGammaSector m T).toPMap.domain) = 0 :=
    Subtype.ext (sectorIncl_apply_ne hne u)
  rw [h0, LinearPMap.map_zero, norm_zero, zero_pow two_ne_zero]

lemma dGamma_sectorIncl (T : SelfAdjointOperator ℌ) (n : ℕ)
    (u : (dGammaSector n T).toPMap.domain) :
    (dGamma T).toPMap ⟨sectorIncl n u.1, sectorIncl_mem_dGamma T n u.2⟩ =
      sectorIncl n ((dGammaSector n T).toPMap u) := by
  ext m
  rw [dGamma_apply]
  by_cases hmn : m = n
  · subst hmn
    have heq : (⟨sectorIncl m u.1 m, (sectorIncl_mem_dGamma T m u.2).1 m⟩ :
        (dGammaSector m T).toPMap.domain) = u := Subtype.ext (sectorIncl_apply_same m u.1)
    rw [heq, sectorIncl_apply_same]
  · have h0 : (⟨sectorIncl n u.1 m, (sectorIncl_mem_dGamma T n u.2).1 m⟩ :
        (dGammaSector m T).toPMap.domain) = 0 :=
      Subtype.ext (sectorIncl_apply_ne hmn u.1)
    rw [h0, LinearPMap.map_zero, sectorIncl_apply_ne hmn]

lemma finiteParticleCore_le_dGamma_domain (T : SelfAdjointOperator ℌ) :
    finiteParticleCore T.toPMap.domain ≤ (dGamma T).toPMap.domain := by
  refine iSup_le fun n => Submodule.map_le_iff_le_comap.mpr fun u hu => ?_
  exact sectorIncl_mem_dGamma T n ((dGammaSectorPre_le_dGammaSector n T).1 hu)

/-- `finiteParticleCore T.toPMap.domain` is a core of `dGamma T`. -/
theorem dGamma_hasCore_finiteParticleCore (T : SelfAdjointOperator ℌ) :
    (dGamma T).toPMap.HasCore (finiteParticleCore T.toPMap.domain) := by
  let S₀ : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
    (dGamma T).toPMap.domRestrict (finiteParticleCore T.toPMap.domain)
  have hS₀_le : S₀ ≤ (dGamma T).toPMap := LinearPMap.domRestrict_le
  have hS₀_D : S₀.IsDenselyDefined := by
    have hdom : S₀.domain = finiteParticleCore T.toPMap.domain :=
      inf_eq_left.mpr (finiteParticleCore_le_dGamma_domain T)
    change Dense (S₀.domain : Set (FockSpace ℌ))
    rw [hdom]
    exact dense_finiteParticleCore T.dense_domain
  have hS₀_sym : S₀.IsSymmetric := (dGamma T).isSymmetric.mono hS₀_le
  have hrange : ∀ z : ℂ, z.im ≠ 0 → 1 ≤ |z.im| →
      Dense (LinearMap.range (S₀.subScalar z).toFun : Set (FockSpace ℌ)) := by
    intro z hz hzim
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : (LinearMap.range (S₀.subScalar z).toFun).topologicalClosure = ⊤ by
      rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro η hη
    ext n
    change η n = 0
    -- Show `η n` is orthogonal to `range ((dGammaSectorPre n T).subScalar z)`.
    have horth_n : ∀ u : (dGammaSectorPre n T.toPMap).domain,
        ⟪η n, (dGammaSectorPre n T.toPMap).subScalar z u⟫_ℂ = 0 := by
      intro u
      have hu_core : sectorIncl n u.1 ∈ finiteParticleCore T.toPMap.domain :=
        Submodule.mem_iSup_of_mem n ⟨u.1, u.2, rfl⟩
      have hu_S₀ : sectorIncl n u.1 ∈ S₀.domain :=
        ⟨hu_core, finiteParticleCore_le_dGamma_domain T hu_core⟩
      have h0 : ⟪η, S₀.subScalar z ⟨sectorIncl n u.1, hu_S₀⟩⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ η).mp hη _ ⟨⟨sectorIncl n u.1, hu_S₀⟩, rfl⟩
      have hval : S₀.subScalar z ⟨sectorIncl n u.1, hu_S₀⟩ =
          sectorIncl n ((dGammaSectorPre n T.toPMap).subScalar z u) := by
        change (dGamma T).toPMap ⟨sectorIncl n u.1, hu_S₀.2⟩ - z • sectorIncl n u.1 =
          sectorIncl n ((dGammaSectorPre n T.toPMap) u - z • u.1)
        have h1 := dGamma_sectorIncl T n ⟨u.1, (dGammaSectorPre_le_dGammaSector n T).1 u.2⟩
        have h2 : (dGammaSector n T).toPMap ⟨u.1, (dGammaSectorPre_le_dGammaSector n T).1 u.2⟩ =
            dGammaSectorPre n T.toPMap u :=
          ((dGammaSectorPre_le_dGammaSector n T).2 rfl).symm
        rw [h1, h2, map_sub, map_smul]
      rw [hval, inner_sectorIncl_right] at h0
      exact h0
    have hcl_n := (dGammaSectorPre_isEssentiallySelfAdjoint n T).1
    have hres_n := mem_operatorResolventSet_of_im_ne_zero (dGammaSector n T).isSelfAdjoint hz
    have hgraph_n : ∀ w : (dGammaSector n T).toPMap.domain,
        ⟪η n, (dGammaSector n T).toPMap.subScalar z w⟫_ℂ = 0 := by
      intro w
      have hmem : (w.1, (dGammaSector n T).toPMap w) ∈
          (dGammaSectorPre n T.toPMap).graph.topologicalClosure := by
        rw [hcl_n.graph_closure_eq_closure_graph]
        exact (dGammaSector n T).toPMap.mem_graph w
      obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem
      have hseq0 : ∀ k, ⟪η n, (seq k).2 - z • (seq k).1⟫_ℂ = 0 := fun k => by
        have hmk : seq k ∈ (dGammaSectorPre n T.toPMap).graph := hseq_mem k
        rw [LinearPMap.mem_graph_iff] at hmk
        obtain ⟨u, hu1, hu2⟩ := hmk
        rw [← hu1, ← hu2]
        exact horth_n u
      have ht1 : Tendsto (fun k => (seq k).1) atTop (𝓝 w.1) :=
        (continuous_fst.tendsto _).comp hseq_tend
      have ht2 : Tendsto (fun k => (seq k).2) atTop (𝓝 ((dGammaSector n T).toPMap w)) :=
        (continuous_snd.tendsto _).comp hseq_tend
      have ht : Tendsto (fun k => ⟪η n, (seq k).2 - z • (seq k).1⟫_ℂ) atTop
          (𝓝 ⟪η n, (dGammaSector n T).toPMap w - z • w.1⟫_ℂ) :=
        tendsto_const_nhds.inner (ht2.sub (tendsto_const_nhds.smul ht1))
      exact tendsto_nhds_unique ht (by simp [hseq0])
    have hself := hgraph_n ⟨resolvent (dGammaSector n T).toPMap z (η n),
      resolvent_mem_domain hres_n.1 (η n)⟩
    have hspec : (dGammaSector n T).toPMap.subScalar z
        ⟨resolvent (dGammaSector n T).toPMap z (η n), resolvent_mem_domain hres_n.1 (η n)⟩ =
        η n := subScalar_resolvent_apply hres_n.1 (η n)
    have hself' : ⟪η n, η n⟫_ℂ = 0 := by
      have harg : (dGammaSector n T).toPMap.subScalar z
          ⟨resolvent (dGammaSector n T).toPMap z (η n), resolvent_mem_domain hres_n.1 (η n)⟩ =
          η n := hspec
      exact (congrArg (inner ℂ (η n)) harg).symm.trans hself
    exact inner_self_eq_zero.mp hself'
  have hesa : S₀.IsEssentiallySelfAdjoint :=
    isEssentiallySelfAdjoint_of_dense_range_pm_I hS₀_D hS₀_sym (μ := 1) one_ne_zero
      (by rw [Complex.ofReal_one, one_mul]; exact hrange Complex.I (by simp) (by simp))
      (by rw [Complex.ofReal_one, one_mul]; exact hrange (-Complex.I) (by simp) (by simp))
  have hcl_le : S₀.closure ≤ (dGamma T).toPMap := by
    have h := (dGamma T).isClosed.isClosable.closure_mono hS₀_le
    rwa [isClosed_closure_eq (dGamma T).isClosed] at h
  have heq : S₀.closure = (dGamma T).toPMap :=
    isSelfAdjoint_eq_of_isSelfAdjoint_of_le hesa.2 (dGamma T).isSelfAdjoint hcl_le
  exact ⟨finiteParticleCore_le_dGamma_domain T, heq⟩

/-- If `T ≥ 0`, then `dGamma T ≥ 0`. -/
theorem dGamma_isSemiboundedBelow_zero (T : SelfAdjointOperator ℌ)
    (hT : T.toPMap.IsSemiboundedBelow 0) :
    (dGamma T).toPMap.IsSemiboundedBelow 0 := by
  refine ⟨(dGamma T).isSymmetric, fun ψ => ?_⟩
  rw [zero_mul, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 ((dGamma T).toPMap ψ))]
  refine tsum_nonneg fun n => ?_
  have hn := (dGammaSector_isSemiboundedBelow n T hT).2 ⟨ψ.1 n, ψ.2.1 n⟩
  rw [mul_zero, zero_mul] at hn
  exact hn

lemma dGamma_bddBelow_of_nonneg (T : SelfAdjointOperator ℌ)
    (hT : T.toPMap.IsSemiboundedBelow 0) :
    (dGamma T).toPMap.BddBelow :=
  ⟨0, dGamma_isSemiboundedBelow_zero T hT⟩

/-! #### Action of `dGamma T` on exponential vectors and core property of `expVec` span -/

lemma expVec_mem_dGamma (T : SelfAdjointOperator ℌ) (h : T.toPMap.domain) :
    expVec (h : ℌ) ∈ (dGamma T).toPMap.domain := by
  have hmem : ∀ n : ℕ, expVec (h : ℌ) n ∈ (dGammaSector n T).toPMap.domain := fun n => by
    rw [expVec_apply]
    exact Submodule.smul_mem _ _ ((dGammaSectorPre_le_dGammaSector n T).1 (symPow_mem_symCore h))
  refine ⟨hmem, ?_⟩
  have hval : ∀ n : ℕ,
      (dGammaSector n T).toPMap ⟨expVec (h : ℌ) n, hmem n⟩ =
        (create (T.toPMap h) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩) n := by
    intro n
    cases n with
    | zero =>
      have h0 : (dGammaSector 0 T).toPMap ⟨expVec (h : ℌ) 0, hmem 0⟩ =
          dGammaSectorPre 0 T.toPMap ⟨expVec (h : ℌ) 0,
            Submodule.smul_mem _ _ (symPow_mem_symCore h)⟩ :=
        ((dGammaSectorPre_le_dGammaSector 0 T).2 rfl).symm
      rw [h0, dGammaSectorPre_zero]
      rfl
    | succ n =>
      have h1 : (dGammaSector (n + 1) T).toPMap ⟨expVec (h : ℌ) (n + 1), hmem (n + 1)⟩ =
          dGammaSectorPre (n + 1) T.toPMap ⟨expVec (h : ℌ) (n + 1),
            Submodule.smul_mem _ _ (symPow_mem_symCore h)⟩ :=
        ((dGammaSectorPre_le_dGammaSector (n + 1) T).2 rfl).symm
      rw [h1]
      have hsm : (⟨expVec (h : ℌ) (n + 1), Submodule.smul_mem _ _ (symPow_mem_symCore h)⟩ :
            (dGammaSectorPre (n + 1) T.toPMap).domain) =
          ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹) •
            ⟨SymHilbert.symPow (n + 1) (h : ℌ), symPow_mem_symCore h⟩ := rfl
      rw [hsm, LinearPMap.map_smul, dGammaSectorPre_symPow_succ]
      change ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹) •
          ((Real.sqrt (n + 1 : ℝ) : ℂ) • createSector n (T.toPMap h) (SymHilbert.symPow n (h : ℌ))) =
        createSector n (T.toPMap h) (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n (h : ℌ))
      rw [map_smul, smul_smul]
      congr 1
      have hfac : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
          Real.sqrt (n + 1 : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        push_cast; rfl
      have hne1 : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
      have hne2 : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
      rw [hfac, Complex.ofReal_mul]
      field_simp [hne1, hne2]
  simp_rw [hval]
  simpa using (lp.memℓp (create (T.toPMap h) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩)).summable
    (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

/-- Fundamental exponential-vector identity: `dΓ(T) Exp(h) = a*(T h) Exp(h)`. -/
theorem dGamma_expVec (T : SelfAdjointOperator ℌ) (h : T.toPMap.domain) :
    (dGamma T).toPMap ⟨expVec (h : ℌ), expVec_mem_dGamma T h⟩ =
      create (T.toPMap h) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ := by
  ext n
  rw [dGamma_apply]
  cases n with
  | zero =>
    have h0 : (dGammaSector 0 T).toPMap ⟨expVec (h : ℌ) 0, (expVec_mem_dGamma T h).1 0⟩ =
        dGammaSectorPre 0 T.toPMap ⟨expVec (h : ℌ) 0,
          Submodule.smul_mem _ _ (symPow_mem_symCore h)⟩ :=
      ((dGammaSectorPre_le_dGammaSector 0 T).2 rfl).symm
    rw [h0, dGammaSectorPre_zero]
    rfl
  | succ n =>
    have h1 : (dGammaSector (n + 1) T).toPMap ⟨expVec (h : ℌ) (n + 1), (expVec_mem_dGamma T h).1 (n + 1)⟩ =
        dGammaSectorPre (n + 1) T.toPMap ⟨expVec (h : ℌ) (n + 1),
          Submodule.smul_mem _ _ (symPow_mem_symCore h)⟩ :=
      ((dGammaSectorPre_le_dGammaSector (n + 1) T).2 rfl).symm
    rw [h1]
    have hsm : (⟨expVec (h : ℌ) (n + 1), Submodule.smul_mem _ _ (symPow_mem_symCore h)⟩ :
          (dGammaSectorPre (n + 1) T.toPMap).domain) =
        ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹) •
          ⟨SymHilbert.symPow (n + 1) (h : ℌ), symPow_mem_symCore h⟩ := rfl
    rw [hsm, LinearPMap.map_smul, dGammaSectorPre_symPow_succ]
    change ((Real.sqrt (Nat.factorial (n + 1)) : ℂ)⁻¹) •
        ((Real.sqrt (n + 1 : ℝ) : ℂ) • createSector n (T.toPMap h) (SymHilbert.symPow n (h : ℌ))) =
      createSector n (T.toPMap h) (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n (h : ℌ))
    rw [map_smul, smul_smul]
    congr 1
    have hfac : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
        Real.sqrt (n + 1 : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      push_cast; rfl
    have hne1 : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
    have hne2 : (Real.sqrt (Nat.factorial n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    rw [hfac, Complex.ofReal_mul]
    field_simp [hne1, hne2]

/-- Power-series coefficient vanishing: if `∑' n, c n * (t : ℂ)^n = 0` for all `t ∈ (0, 1]` and
`∑' n, ‖c n‖ < ∞`, then `c n = 0` for all `n`. -/
private lemma coeff_eq_zero_of_tsum_pow_eq_zero {c : ℕ → ℂ} (hsum : Summable (fun n => ‖c n‖))
    (h0 : ∀ t : ℝ, 0 < t → t ≤ 1 → ∑' n : ℕ, c n * (t : ℂ) ^ n = 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h k ih =>
    -- For `0 < t ≤ 1`, `c k + t * ∑' m, c (k + 1 + m) * t^m = 0`.
    have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖c k‖ ≤ t * ∑' m : ℕ, ‖c (k + 1 + m)‖ := by
      intro t ht ht1
      have hsumm_t : Summable (fun n : ℕ => c n * (t : ℂ) ^ n) := by
        refine Summable.of_norm_bounded (g := fun n => ‖c n‖) hsum fun n => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht1)
      have hsplit := hsumm_t.sum_add_tsum_nat_add (k + 1)
      have h0t := h0 t ht ht1
      rw [h0t] at hsplit
      have hfin : ∑ i ∈ Finset.range (k + 1), c i * (t : ℂ) ^ i = c k * (t : ℂ) ^ k := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ i ∈ Finset.range k, c i * (t : ℂ) ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
        rw [hprev, zero_add]
      rw [hfin] at hsplit
      have htail : ∑' m : ℕ, c (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)) =
          (t : ℂ) ^ k * ((t : ℂ) * ∑' m : ℕ, c (k + 1 + m) * (t : ℂ) ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [add_comm m (k + 1), pow_add, pow_add, pow_one]
        ring
      rw [htail] at hsplit
      have hfactor : (t : ℂ) ^ k * (c k + (t : ℂ) * ∑' m : ℕ, c (k + 1 + m) * (t : ℂ) ^ m) = 0 := by
        linear_combination hsplit
      have htk : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht.ne')
      have hck : c k = -((t : ℂ) * ∑' m : ℕ, c (k + 1 + m) * (t : ℂ) ^ m) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfactor).resolve_left htk)
      rw [hck, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      gcongr
      have hshift : Summable (fun m : ℕ => ‖c (k + 1 + m)‖) :=
        (summable_nat_add_iff (k + 1)).mpr hsum |>.congr fun m => by rw [add_comm m (k + 1)]
      refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded (g := fun m => ‖c (k + 1 + m)‖) hshift fun m => ?_)).trans ?_
      · rw [norm_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_right (norm_nonneg (c (k + 1 + m))) (pow_le_one₀ ht.le ht1)
      · refine Summable.tsum_le_tsum (fun m => ?_) ?_ hshift
        · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact mul_le_of_le_one_right (norm_nonneg (c (k + 1 + m))) (pow_le_one₀ ht.le ht1)
        · exact Summable.of_norm_bounded (g := fun m => ‖c (k + 1 + m)‖) hshift fun m => by
            rw [norm_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
            exact mul_le_of_le_one_right (norm_nonneg (c (k + 1 + m))) (pow_le_one₀ ht.le ht1)
    by_contra hne
    have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
    let M : ℝ := ∑' m : ℕ, ‖c (k + 1 + m)‖
    have hM0 : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
    let t : ℝ := min 1 (‖c k‖ / (2 * (M + 1)))
    have ht : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hle := hbound t ht ht1
    have hlt : t * M < ‖c k‖ := by
      have ht2 : t ≤ ‖c k‖ / (2 * (M + 1)) := min_le_right _ _
      calc t * M ≤ (‖c k‖ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right ht2 hM0
        _ < (‖c k‖ / (2 * (M + 1))) * (2 * (M + 1)) := by
            gcongr; linarith
        _ = ‖c k‖ := div_mul_cancel₀ _ (by positivity)
    linarith

/-- The linear span of `{ expVec h | h ∈ T.toPMap.domain }` is a core of `dGamma T`. -/
theorem dGamma_hasCore_expVec (T : SelfAdjointOperator ℌ) :
    (dGamma T).toPMap.HasCore
      (Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : T.toPMap.domain, ψ = expVec (h : ℌ)}) := by
  let E : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {ψ : FockSpace ℌ | ∃ h : T.toPMap.domain, ψ = expVec (h : ℌ)}
  have hE_le : E ≤ (dGamma T).toPMap.domain := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact expVec_mem_dGamma T h
  have hE_dense : Dense (E : Set (FockSpace ℌ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : E.topologicalClosure = ⊤ by rw [htop]; rfl
    rw [eq_top_iff, ← dense_span_expVec ℌ]
    refine Submodule.topologicalClosure_minimal _ ?_ E.isClosed_topologicalClosure
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ closure (T.toPMap.domain : Set ℌ) := by
      rw [dense_iff_closure_eq.mp T.dense_domain]; trivial
    exact (E.isClosed_topologicalClosure.preimage continuous_expVec).closure_subset_iff.mpr
      (fun g hg => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)) hf
  let S₀ : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ := (dGamma T).toPMap.domRestrict E
  have hS₀_le : S₀ ≤ (dGamma T).toPMap := LinearPMap.domRestrict_le
  have hS₀_D : S₀.IsDenselyDefined := by
    have hdom : S₀.domain = E := inf_eq_left.mpr hE_le
    change Dense (S₀.domain : Set (FockSpace ℌ))
    rw [hdom]; exact hE_dense
  have hS₀_sym : S₀.IsSymmetric := (dGamma T).isSymmetric.mono hS₀_le
  have hrange : ∀ z : ℂ, z.im ≠ 0 → 1 ≤ |z.im| →
      Dense (LinearMap.range (S₀.subScalar z).toFun : Set (FockSpace ℌ)) := by
    intro z hz hzim
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    suffices htop : (LinearMap.range (S₀.subScalar z).toFun).topologicalClosure = ⊤ by
      rw [htop]; rfl
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro η hη
    apply lp.ext; funext n
    let ηn : SymHilbert n ℌ := η n
    change ηn = 0
    -- For any `h ∈ D(T)`, extract the `n`-th Taylor coefficient of `t ↦ ⟪η, (dΓ(T) - z) Exp(t h)⟫ = 0`.
    have hsymPow0 : ∀ h : T.toPMap.domain,
        ⟪ηn, (dGammaSectorPre n T.toPMap).subScalar z
          ⟨SymHilbert.symPow n (h : ℌ), symPow_mem_symCore h⟩⟫_ℂ = 0 := by
      intro h
      let c : ℕ → ℂ := fun m =>
        ((Real.sqrt (Nat.factorial m) : ℂ)⁻¹) *
          ⟪η m, (dGammaSectorPre m T.toPMap).subScalar z
            ⟨SymHilbert.symPow m (h : ℌ), symPow_mem_symCore h⟩⟫_ℂ
      have hterm_eq : ∀ (t : ℝ) (m : ℕ),
          ⟪η m, (((dGamma T).toPMap.subScalar z)
              ⟨expVec ((t : ℂ) • (h : ℌ)), expVec_mem_dGamma T ((t : ℂ) • h)⟩) m⟫_ℂ =
            c m * (t : ℂ) ^ m := by
        intro t m
        have hcomp : (((dGamma T).toPMap.subScalar z)
              ⟨expVec ((t : ℂ) • (h : ℌ)), expVec_mem_dGamma T ((t : ℂ) • h)⟩) m =
            ((Real.sqrt (Nat.factorial m) : ℂ)⁻¹ * (t : ℂ) ^ m) •
              (dGammaSectorPre m T.toPMap).subScalar z
                ⟨SymHilbert.symPow m (h : ℌ), symPow_mem_symCore h⟩ := by
          change (dGammaSector m T).toPMap ⟨expVec ((t : ℂ) • (h : ℌ)) m, _⟩ -
              z • expVec ((t : ℂ) • (h : ℌ)) m = _
          have hpre : (dGammaSector m T).toPMap ⟨expVec ((t : ℂ) • (h : ℌ)) m,
                (expVec_mem_dGamma T ((t : ℂ) • h)).1 m⟩ =
              dGammaSectorPre m T.toPMap ⟨expVec ((t : ℂ) • (h : ℌ)) m,
                Submodule.smul_mem _ _ (symPow_mem_symCore ((t : ℂ) • h))⟩ :=
            ((dGammaSectorPre_le_dGammaSector m T).2 rfl).symm
          rw [hpre]
          have hvec : expVec ((t : ℂ) • (h : ℌ)) m =
              ((Real.sqrt (Nat.factorial m) : ℂ)⁻¹ * (t : ℂ) ^ m) •
                SymHilbert.symPow m (h : ℌ) := by
            rw [expVec_apply, SymHilbert.symPow_smul, smul_smul]
          have hsub : (⟨expVec ((t : ℂ) • (h : ℌ)) m,
                Submodule.smul_mem _ _ (symPow_mem_symCore ((t : ℂ) • h))⟩ :
                (dGammaSectorPre m T.toPMap).domain) =
              ((Real.sqrt (Nat.factorial m) : ℂ)⁻¹ * (t : ℂ) ^ m) •
                ⟨SymHilbert.symPow m (h : ℌ), symPow_mem_symCore h⟩ :=
            Subtype.ext hvec
          rw [hsub, LinearPMap.map_smul, hvec]
          change _ - z • (_ • _) = _ • (dGammaSectorPre m T.toPMap _ - z • _)
          rw [smul_sub, smul_comm z]
          rfl
        rw [hcomp, inner_smul_right]
        dsimp only [c]
        ring
      have hsum_c : Summable (fun m => ‖c m‖) := by
        have h1 := lp.summable_inner (𝕜 := ℂ) η
          ((dGamma T).toPMap.subScalar z ⟨expVec (h : ℌ), expVec_mem_dGamma T h⟩)
        have heq1 : ∀ m, ‖c m‖ =
            ‖⟪η m, (((dGamma T).toPMap.subScalar z)
              ⟨expVec (h : ℌ), expVec_mem_dGamma T h⟩) m⟫_ℂ‖ := fun m => by
          have ht := hterm_eq 1 m
          simp only [Complex.ofReal_one, one_smul, one_pow, mul_one] at ht
          rw [ht]
        simp_rw [heq1]
        exact h1.norm
      have hzero_t : ∀ t : ℝ, 0 < t → t ≤ 1 → ∑' m : ℕ, c m * (t : ℂ) ^ m = 0 := by
        intro t _ _
        have hmem_E : expVec ((t : ℂ) • (h : ℌ)) ∈ E :=
          Submodule.subset_span ⟨(t : ℂ) • h, rfl⟩
        have hmem_S₀ : expVec ((t : ℂ) • (h : ℌ)) ∈ S₀.domain :=
          ⟨hmem_E, expVec_mem_dGamma T ((t : ℂ) • h)⟩
        have h0 : ⟪η, (S₀.subScalar z) ⟨expVec ((t : ℂ) • (h : ℌ)), hmem_S₀⟩⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' _ η).mp hη _ ⟨⟨expVec ((t : ℂ) • (h : ℌ)), hmem_S₀⟩, rfl⟩
        have hS₀_eq : (S₀.subScalar z) ⟨expVec ((t : ℂ) • (h : ℌ)), hmem_S₀⟩ =
            ((dGamma T).toPMap.subScalar z)
              ⟨expVec ((t : ℂ) • (h : ℌ)), expVec_mem_dGamma T ((t : ℂ) • h)⟩ := rfl
        rw [hS₀_eq, lp.inner_eq_tsum] at h0
        simpa only [hterm_eq t] using h0
      have hcn := coeff_eq_zero_of_tsum_pow_eq_zero hsum_c hzero_t n
      have hfac_ne : ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')
      exact (mul_eq_zero.mp hcn).resolve_left hfac_ne
    -- Polarize from `symPow n h` to `symTprod x` via `polarization_symTprod`.
    have hsymTprod0 : ∀ x : Fin n → T.toPMap.domain,
        ⟪ηn, (dGammaSectorPre n T.toPMap).subScalar z
          ⟨SymHilbert.symTprod (fun i => (x i : ℌ)), symTprod_mem_symCore x⟩⟫_ℂ = 0 := by
      intro x
      have hpol := polarization_symTprod (fun i => (x i : ℌ))
      have hsub : (Nat.factorial n : ℂ) •
            (⟨SymHilbert.symTprod (fun i => (x i : ℌ)), symTprod_mem_symCore x⟩ :
              ((dGammaSectorPre n T.toPMap).subScalar z).domain) =
          ∑ s : Finset (Fin n), ((-1 : ℂ) ^ (n - s.card)) •
            (⟨SymHilbert.symPow n ((∑ i ∈ s, x i : T.toPMap.domain) : ℌ),
              symPow_mem_symCore (∑ i ∈ s, x i)⟩ :
              ((dGammaSectorPre n T.toPMap).subScalar z).domain) := by
        apply Subtype.ext
        simpa only [Submodule.coe_smul, Submodule.coe_sum] using hpol.symm
      have h0 : (Nat.factorial n : ℂ) *
          ⟪ηn, (dGammaSectorPre n T.toPMap).subScalar z
            ⟨SymHilbert.symTprod (fun i => (x i : ℌ)), symTprod_mem_symCore x⟩⟫_ℂ = 0 := by
        rw [← inner_smul_right, ← LinearPMap.map_smul, hsub]
        change ⟪ηn, ((dGammaSectorPre n T.toPMap).subScalar z).toFun _⟫_ℂ = 0
        rw [map_sum, inner_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        change ⟪ηn, ((dGammaSectorPre n T.toPMap).subScalar z) _⟫_ℂ = 0
        rw [LinearPMap.map_smul, inner_smul_right, hsymPow0 (∑ i ∈ s, x i), mul_zero]
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have horth_n : ∀ u : (dGammaSectorPre n T.toPMap).domain,
        ⟪ηn, (dGammaSectorPre n T.toPMap).subScalar z u⟫_ℂ = 0 := by
      intro u
      have hu : u.1 ∈ symCore n T.toPMap.domain := u.2
      refine Submodule.span_induction (p := fun v hv =>
          ⟪ηn, (dGammaSectorPre n T.toPMap).subScalar z ⟨v, hv⟩⟫_ℂ = 0)
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, hx, rfl⟩
        exact hsymTprod0 (fun i => ⟨x i, hx i⟩)
      · change ⟪ηn, (dGammaSectorPre n T.toPMap).subScalar z 0⟫_ℂ = 0
        rw [LinearPMap.map_zero, inner_zero_right]
      · intro v₁ v₂ hv₁ hv₂ h₁ h₂
        have hadd : (⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂⟩ :
            ((dGammaSectorPre n T.toPMap).subScalar z).domain) = ⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩ := rfl
        rw [hadd, LinearPMap.map_add, inner_add_right, h₁, h₂, add_zero]
      · intro c v₁ hv₁ h₁
        have hsm : (⟨c • v₁, Submodule.smul_mem _ c hv₁⟩ :
            ((dGammaSectorPre n T.toPMap).subScalar z).domain) = c • ⟨v₁, hv₁⟩ := rfl
        rw [hsm, LinearPMap.map_smul, inner_smul_right, h₁, mul_zero]
    -- Close to `dGammaSector n T` and evaluate at `resolvent (dGammaSector n T) z ηn`.
    have hcl_n := (dGammaSectorPre_isEssentiallySelfAdjoint n T).1
    have hres_n := mem_operatorResolventSet_of_im_ne_zero (dGammaSector n T).isSelfAdjoint hz
    have hgraph_n : ∀ w : (dGammaSector n T).toPMap.domain,
        ⟪ηn, (dGammaSector n T).toPMap.subScalar z w⟫_ℂ = 0 := by
      intro w
      have hmem : (w.1, (dGammaSector n T).toPMap w) ∈
          (dGammaSectorPre n T.toPMap).graph.topologicalClosure := by
        rw [hcl_n.graph_closure_eq_closure_graph]
        exact (dGammaSector n T).toPMap.mem_graph w
      obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem
      have hseq0 : ∀ k, ⟪ηn, (seq k).2 - z • (seq k).1⟫_ℂ = 0 := fun k => by
        have hmk : seq k ∈ (dGammaSectorPre n T.toPMap).graph := hseq_mem k
        rw [LinearPMap.mem_graph_iff] at hmk
        obtain ⟨u, hu1, hu2⟩ := hmk
        rw [← hu1, ← hu2]
        exact horth_n u
      have ht1 : Tendsto (fun k => (seq k).1) atTop (𝓝 w.1) :=
        (continuous_fst.tendsto _).comp hseq_tend
      have ht2 : Tendsto (fun k => (seq k).2) atTop (𝓝 ((dGammaSector n T).toPMap w)) :=
        (continuous_snd.tendsto _).comp hseq_tend
      have ht : Tendsto (fun k => ⟪ηn, (seq k).2 - z • (seq k).1⟫_ℂ) atTop
          (𝓝 ⟪ηn, (dGammaSector n T).toPMap w - z • w.1⟫_ℂ) :=
        tendsto_const_nhds.inner (ht2.sub (tendsto_const_nhds.smul ht1))
      exact tendsto_nhds_unique ht (by simp [hseq0])
    have hself := hgraph_n ⟨resolvent (dGammaSector n T).toPMap z ηn,
      resolvent_mem_domain hres_n.1 ηn⟩
    have hspec : (dGammaSector n T).toPMap.subScalar z
        ⟨resolvent (dGammaSector n T).toPMap z ηn, resolvent_mem_domain hres_n.1 ηn⟩ =
        ηn := subScalar_resolvent_apply hres_n.1 ηn
    have hself' : ⟪ηn, ηn⟫_ℂ = 0 := (congrArg (inner ℂ ηn) hspec).symm.trans hself
    exact inner_self_eq_zero.mp hself'
  have hesa : S₀.IsEssentiallySelfAdjoint :=
    isEssentiallySelfAdjoint_of_dense_range_pm_I hS₀_D hS₀_sym (μ := 1) one_ne_zero
      (by rw [Complex.ofReal_one, one_mul]; exact hrange Complex.I (by simp) (by simp))
      (by rw [Complex.ofReal_one, one_mul]; exact hrange (-Complex.I) (by simp) (by simp))
  have hcl_le : S₀.closure ≤ (dGamma T).toPMap := by
    have h := (dGamma T).isClosed.isClosable.closure_mono hS₀_le
    rwa [isClosed_closure_eq (dGamma T).isClosed] at h
  exact ⟨hE_le, isSelfAdjoint_eq_of_isSelfAdjoint_of_le hesa.2 (dGamma T).isSelfAdjoint hcl_le⟩

/-! #### Unitary covariance `Γ(U) dΓ(T) Γ(U)* = dΓ(U T U*)` -/

theorem dGamma_conjUnitary {ℌ₁ : Type u} {ℌ₂ : Type v}
    [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁] [CompleteSpace ℌ₁]
    [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂] [CompleteSpace ℌ₂]
    (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (T : SelfAdjointOperator ℌ₁) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T) =
      dGamma (SelfAdjointOperator.conjUnitary U T) := by
  ext1
  let T₂ : SelfAdjointOperator ℌ₂ := SelfAdjointOperator.conjUnitary U T
  let E₂ : Submodule ℂ (FockSpace ℌ₂) :=
    Submodule.span ℂ {ψ : FockSpace ℌ₂ | ∃ h : T₂.toPMap.domain, ψ = expVec (h : ℌ₂)}
  have hE₂_le : E₂ ≤ (dGamma T₂).toPMap.domain := by
    rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩; exact expVec_mem_dGamma T₂ h
  -- Both self-adjoint operators agree on the core `E₂` of `dGamma T₂`.
  have hle_core : (dGamma T₂).toPMap.domRestrict E₂ ≤
      (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap := by
    have hdom_le : E₂ ≤ (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rcases Submodule.mem_map.mp h.2 with ⟨g, hg, hgh⟩
      have hgh' : U g = (h : ℌ₂) := hgh
      have heq : expVec (h : ℌ₂) = secondQuantUnitary U (expVec g) := by
        rw [expVec_apply_secondQuantUnitary, hgh']
      rw [heq]
      exact conjUnitary_mem (secondQuantUnitary U) (dGamma T).toPMap (expVec_mem_dGamma T ⟨g, hg⟩)
    refine ⟨inf_le_left.trans hdom_le, fun u v huv => ?_⟩
    have hu_E : u.1 ∈ E₂ := u.2.1
    have hveq : v = ⟨u.1, huv.symm ▸ v.2⟩ := Subtype.ext huv.symm
    rw [hveq]
    refine Submodule.span_induction (p := fun w _ =>
        ∀ (hu' : w ∈ ((dGamma T₂).toPMap.domRestrict E₂).domain)
          (hv' : w ∈ (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain),
          ((dGamma T₂).toPMap.domRestrict E₂) ⟨w, hu'⟩ =
            (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap ⟨w, hv'⟩)
      ?_ ?_ ?_ ?_ hu_E u.2 (huv.symm ▸ v.2)
    · rintro _ ⟨h, rfl⟩ hu' hv'
      rcases Submodule.mem_map.mp h.2 with ⟨g, hg, hgh⟩
      have hgh' : U g = (h : ℌ₂) := hgh
      have hT₂ : T₂.toPMap h = U (T.toPMap ⟨g, hg⟩) := by
        have hh : h = ⟨U g, conjUnitary_mem U T.toPMap hg⟩ := Subtype.ext hgh'.symm
        rw [hh]
        exact conjUnitary_apply U T.toPMap ⟨g, hg⟩
      have hexp : expVec (h : ℌ₂) = secondQuantUnitary U (expVec g) :=
        (congrArg expVec hgh'.symm).trans (expVec_apply_secondQuantUnitary U g).symm
      have heq2 : (⟨expVec (h : ℌ₂), hv'⟩ :
            (LinearPMap.conjUnitary (secondQuantUnitary U) (dGamma T).toPMap).domain) =
          ⟨secondQuantUnitary U (expVec g),
            conjUnitary_mem (secondQuantUnitary U) (dGamma T).toPMap
              (expVec_mem_dGamma T ⟨g, hg⟩)⟩ :=
        Subtype.ext hexp
      have hcr : create (U (T.toPMap ⟨g, hg⟩))
            ⟨secondQuantUnitary U (expVec g),
              secondQuantUnitary_mem_createDomain U (T.toPMap ⟨g, hg⟩)
                (expVec_mem_createDomain (T.toPMap ⟨g, hg⟩) g)⟩ =
          secondQuantUnitary U
            (create (T.toPMap ⟨g, hg⟩) ⟨expVec g, expVec_mem_createDomain _ _⟩) :=
        (secondQuantUnitary_create U (T.toPMap ⟨g, hg⟩)
          ⟨expVec g, expVec_mem_createDomain _ _⟩).symm
      have hrhs : LinearPMap.conjUnitary (secondQuantUnitary U) (dGamma T).toPMap
            ⟨expVec (h : ℌ₂), hv'⟩ =
          secondQuantUnitary U
            (create (T.toPMap ⟨g, hg⟩) ⟨expVec g, expVec_mem_createDomain _ _⟩) :=
        (congrArg (LinearPMap.conjUnitary (secondQuantUnitary U) (dGamma T).toPMap) heq2).trans
          ((conjUnitary_apply (secondQuantUnitary U) (dGamma T).toPMap
            ⟨expVec g, expVec_mem_dGamma T ⟨g, hg⟩⟩).trans
            (congrArg (secondQuantUnitary U) (dGamma_expVec T ⟨g, hg⟩)))
      change (dGamma T₂).toPMap ⟨expVec (h : ℌ₂), hu'.2⟩ =
        LinearPMap.conjUnitary (secondQuantUnitary U) (dGamma T).toPMap ⟨expVec (h : ℌ₂), hv'⟩
      rw [hrhs, ← hcr]
      have hlhs : (dGamma T₂).toPMap ⟨expVec (h : ℌ₂), hu'.2⟩ =
          create (T₂.toPMap h) ⟨expVec (h : ℌ₂), expVec_mem_createDomain _ _⟩ :=
        dGamma_expVec T₂ h
      rw [hlhs]
      revert hexp
      rw [hT₂]
      intro hexp
      congr 1
      exact Subtype.ext hexp
    · intro hu' hv'
      have h1 : (⟨0, hu'⟩ : ((dGamma T₂).toPMap.domRestrict E₂).domain) = 0 := rfl
      have h2 : (⟨0, hv'⟩ :
          (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain) = 0 := rfl
      rw [h1, h2, LinearPMap.map_zero, LinearPMap.map_zero]
    · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂ hu' hv'
      have h1u : w₁ ∈ ((dGamma T₂).toPMap.domRestrict E₂).domain := ⟨hw₁, hE₂_le hw₁⟩
      have h2u : w₂ ∈ ((dGamma T₂).toPMap.domRestrict E₂).domain := ⟨hw₂, hE₂_le hw₂⟩
      have h1v := hdom_le hw₁
      have h2v := hdom_le hw₂
      have hadd1 : (⟨w₁ + w₂, hu'⟩ : ((dGamma T₂).toPMap.domRestrict E₂).domain) =
          ⟨w₁, h1u⟩ + ⟨w₂, h2u⟩ := rfl
      have hadd2 : (⟨w₁ + w₂, hv'⟩ :
          (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain) =
          ⟨w₁, h1v⟩ + ⟨w₂, h2v⟩ := rfl
      rw [hadd1, hadd2, LinearPMap.map_add, LinearPMap.map_add, ih₁ h1u h1v, ih₂ h2u h2v]
    · intro c w₁ hw₁ ih₁ hu' hv'
      have h1u : w₁ ∈ ((dGamma T₂).toPMap.domRestrict E₂).domain := ⟨hw₁, hE₂_le hw₁⟩
      have h1v := hdom_le hw₁
      have hsm1 : (⟨c • w₁, hu'⟩ : ((dGamma T₂).toPMap.domRestrict E₂).domain) =
          c • ⟨w₁, h1u⟩ := rfl
      have hsm2 : (⟨c • w₁, hv'⟩ :
          (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap.domain) =
          c • ⟨w₁, h1v⟩ := rfl
      rw [hsm1, hsm2, LinearPMap.map_smul, LinearPMap.map_smul, ih₁ h1u h1v]
  have hcl_le : (dGamma T₂).toPMap ≤
      (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).toPMap := by
    have hcore := LinearPMap.hasCore_def (dGamma_hasCore_expVec T₂)
    have h := (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).isClosed.isClosable.closure_mono hle_core
    rwa [hcore, isClosed_closure_eq (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).isClosed] at h
  exact (isSelfAdjoint_eq_of_isSelfAdjoint_of_le (dGamma T₂).isSelfAdjoint
    (SelfAdjointOperator.conjUnitary (secondQuantUnitary U) (dGamma T)).isSelfAdjoint hcl_le).symm

/-! #### Number operator `numberOp` and projection inequality `1 - Γ(P) ≤ dΓ(1 - P)` -/

/-- The identity operator as a `SelfAdjointOperator ℌ`. -/
def idSelfAdjoint (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] :
    SelfAdjointOperator ℌ :=
  SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ ℌ)
    (show IsSelfAdjoint (ContinuousLinearMap.id ℂ ℌ) from ContinuousLinearMap.adjoint_id)

/-- The bosonic number operator `N = dΓ(1)` on `FockSpace ℌ`. -/
def numberOp (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ] :
    SelfAdjointOperator (FockSpace ℌ) :=
  dGamma (idSelfAdjoint ℌ)

lemma dGammaSector_idSelfAdjoint (n : ℕ) :
    dGammaSector n (idSelfAdjoint ℌ) =
      SelfAdjointOperator.ofCLM ((n : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert n ℌ))
        (by
          rw [← dGammaSectorBounded_id]
          exact dGammaSectorBounded_isSelfAdjoint n
            (show IsSelfAdjoint (ContinuousLinearMap.id ℂ ℌ) from ContinuousLinearMap.adjoint_id)) := by
  have h := dGammaSector_ofCLM n (ContinuousLinearMap.id ℂ ℌ)
    (show IsSelfAdjoint (ContinuousLinearMap.id ℂ ℌ) from ContinuousLinearMap.adjoint_id)
  change dGammaSector n (SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ ℌ) _) = _
  rw [h]
  ext1
  simp [SelfAdjointOperator.ofCLM, dGammaSectorBounded_id]

private lemma dGammaSector_idSelfAdjoint_apply (n : ℕ)
    (u : (dGammaSector n (idSelfAdjoint ℌ)).toPMap.domain) :
    (dGammaSector n (idSelfAdjoint ℌ)).toPMap u = (n : ℂ) • (u : SymHilbert n ℌ) := by
  have h : (dGammaSector n (idSelfAdjoint ℌ)).toPMap =
      (SelfAdjointOperator.ofCLM ((n : ℂ) • ContinuousLinearMap.id ℂ (SymHilbert n ℌ))
        (by
          rw [← dGammaSectorBounded_id]
          exact dGammaSectorBounded_isSelfAdjoint n
            (show IsSelfAdjoint (ContinuousLinearMap.id ℂ ℌ) from ContinuousLinearMap.adjoint_id))).toPMap :=
    congrArg SelfAdjointOperator.toPMap (dGammaSector_idSelfAdjoint n)
  have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
  exact @hfun u.1 u.2 trivial

lemma numberOp_mem_domain_iff (ψ : FockSpace ℌ) :
    ψ ∈ (numberOp ℌ).toPMap.domain ↔ Summable (fun n : ℕ => ((n : ℝ) ^ 2) * ‖ψ n‖ ^ 2) := by
  unfold numberOp
  rw [dGamma_mem_domain_iff]
  constructor
  · rintro ⟨hmem, hsum⟩
    refine hsum.congr fun n => ?_
    rw [dGammaSector_idSelfAdjoint_apply n ⟨ψ n, hmem n⟩, norm_smul, Complex.norm_natCast, mul_pow]
  · intro hsum
    have hmem : ∀ n : ℕ, ψ n ∈ (dGammaSector n (idSelfAdjoint ℌ)).toPMap.domain := fun n => by
      have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ) => S.toPMap.domain)
        (dGammaSector_idSelfAdjoint (ℌ := ℌ) n)
      rw [h]; trivial
    refine ⟨hmem, hsum.congr fun n => ?_⟩
    rw [dGammaSector_idSelfAdjoint_apply n ⟨ψ n, hmem n⟩, norm_smul, Complex.norm_natCast, mul_pow]

lemma numberOp_apply (ψ : (numberOp ℌ).toPMap.domain) (n : ℕ) :
    ((numberOp ℌ).toPMap ψ) n = (n : ℂ) • ψ.1 n :=
  dGammaSector_idSelfAdjoint_apply n ⟨ψ.1 n, ψ.2.1 n⟩

lemma numberOp_isSemiboundedBelow_zero :
    (numberOp ℌ).toPMap.IsSemiboundedBelow 0 :=
  dGamma_isSemiboundedBelow_zero (idSelfAdjoint ℌ)
    ⟨(idSelfAdjoint ℌ).isSymmetric, fun x => by
      change 0 * ‖(x : ℌ)‖ ^ 2 ≤ (⟪(x : ℌ), (x : ℌ)⟫_ℂ).re
      rw [zero_mul, inner_self_re_eq_norm_sq]
      exact sq_nonneg _⟩

lemma numberOp_bddBelow : (numberOp ℌ).toPMap.BddBelow :=
  ⟨0, numberOp_isSemiboundedBelow_zero⟩

/-- Exact identification of the number operator quadratic form with `‖totalAnnihilate ψ‖²` on
`numFormDomain ℌ`. -/
theorem numberOp_form_eq_ofLinearPMap_totalAnnihilate :
    (numberOp ℌ).form (numberOp_bddBelow (ℌ := ℌ)) =
      SemiboundedForm.ofLinearPMap (totalAnnihilate (ℌ := ℌ)) := by
  have hcl_tot : (totalAnnihilate (ℌ := ℌ)).IsClosed := by
    have heq : ((totalAnnihilate (ℌ := ℌ)).graph :
          Set (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ))) =
        (WithLp.toLp 2) ⁻¹' (graphTotalAnnihilate (ℌ := ℌ) :
          Set (WithLp 2 (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)))) := by
      ext ⟨ψ, η⟩
      simp only [SetLike.mem_coe, Set.mem_preimage, LinearPMap.mem_graph_iff]
      constructor
      · rintro ⟨x, hx1, hx2⟩
        exact ⟨hx1.symm ▸ x.2, by
          have hx' : (⟨ψ, hx1.symm ▸ x.2⟩ : (totalAnnihilate (ℌ := ℌ)).domain) = x :=
            Subtype.ext hx1.symm
          rw [← hx2, hx']⟩
      · rintro ⟨hdom, heq⟩
        exact ⟨⟨ψ, hdom⟩, rfl, heq.symm⟩
    change IsClosed ((totalAnnihilate (ℌ := ℌ)).graph :
      Set (FockSpace ℌ × HilbertTensor ℌ (FockSpace ℌ)))
    rw [heq]
    exact (isClosed_graphTotalAnnihilate (ℌ := ℌ)).preimage
      (WithLp.prod_continuous_toLp 2 (FockSpace ℌ) (HilbertTensor ℌ (FockSpace ℌ)))
  have hq_closed : (SemiboundedForm.ofLinearPMap (totalAnnihilate (ℌ := ℌ))).IsClosed :=
    SemiboundedForm.ofLinearPMap_isClosed hcl_tot
  have hdom_le : (numberOp ℌ).toPMap.domain ≤ numFormDomain ℌ := by
    intro ψ hψ
    rw [numberOp_mem_domain_iff] at hψ
    rw [mem_numFormDomain_iff]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hψ
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ k =>
        have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have heval_eq : ∀ ψ : (numberOp ℌ).toPMap.domain,
      (⟪(ψ : FockSpace ℌ), (numberOp ℌ).toPMap ψ⟫_ℂ).re =
        ‖totalAnnihilate (ℌ := ℌ) ⟨ψ.1, hdom_le ψ.2⟩‖ ^ 2 := fun ψ => by
    have hnt : ‖totalAnnihilate (ℌ := ℌ) ⟨ψ.1, hdom_le ψ.2⟩‖ ^ 2 =
        ∑' n : ℕ, (n : ℝ) * ‖ψ.1 n‖ ^ 2 := norm_totalAnnihilate_sq ⟨ψ.1, hdom_le ψ.2⟩
    rw [hnt, lp.inner_eq_tsum,
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 ((numberOp ℌ).toPMap ψ))]
    refine tsum_congr fun n => ?_
    rw [numberOp_apply ψ n, inner_smul_right, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul, inner_self_re_eq_norm_sq]
  have hcore_q : (SemiboundedForm.ofLinearPMap (totalAnnihilate (ℌ := ℌ))).HasFormCore
      (numberOp ℌ).toPMap.domain := by
    refine ⟨hdom_le, fun γ hγ ψ => ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- Truncate `ψ ∈ numFormDomain ℌ` to its first `N` sectors (which lies in `finiteParticle ℌ ⊆ D(N)`).
    have hsum1 : Summable (fun n : ℕ => (n : ℝ) * ‖ψ.val.1 n‖ ^ 2) :=
      mem_numFormDomain_iff.mp ψ.val.2
    have hsum0 : Summable (fun n : ℕ => ‖ψ.val.1 n‖ ^ 2) := by
      simpa using (lp.memℓp ψ.val.1).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have htend : Tendsto (fun N : ℕ => ∑' n : ℕ, ((n + N : ℕ) : ℝ) * ‖ψ.val.1 (n + N)‖ ^ 2 +
          γ * ∑' n : ℕ, ‖ψ.val.1 (n + N)‖ ^ 2) atTop (𝓝 0) := by
      have ht1 := tendsto_sum_nat_add (fun n : ℕ => (n : ℝ) * ‖ψ.val.1 n‖ ^ 2)
      have ht0 := tendsto_sum_nat_add (fun n : ℕ => ‖ψ.val.1 n‖ ^ 2)
      simpa using ht1.add (ht0.const_mul γ)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2) (sq_pos_of_pos hε)
    let φ : FockSpace ℌ := ∑ n ∈ Finset.range N, sectorIncl n (ψ.val.1 n)
    have hφ_dom : φ ∈ (numberOp ℌ).toPMap.domain := by
      rw [numberOp_mem_domain_iff]
      refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
      have hφn : φ n = 0 := by
        simp only [φ, lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k ≠ n := fun h => hn (h ▸ hk)
        exact sectorIncl_apply_ne hkn.symm _
      rw [hφn, norm_zero, zero_pow two_ne_zero, mul_zero]
    let φ_fs : SemiboundedForm.FormSpace (SemiboundedForm.ofLinearPMap (totalAnnihilate (ℌ := ℌ)))
        γ hγ := ⟨⟨φ, hdom_le hφ_dom⟩⟩
    refine ⟨φ_fs, hφ_dom, ?_⟩
    rw [dist_eq_norm]
    have hdiff_coord : ∀ n : ℕ, (ψ.val.1 - φ) n = if n < N then 0 else ψ.val.1 n := fun n => by
      simp only [lp.coeFn_sub, Pi.sub_apply, φ, lp.coeFn_sum, Finset.sum_apply]
      by_cases hn : n < N
      · have hsum_eq : ∑ k ∈ Finset.range N, sectorIncl k (ψ.val.1 k) n = ψ.val.1 n := by
          rw [Finset.sum_eq_single n]
          · exact sectorIncl_apply_same n _
          · intro k _ hkn; exact sectorIncl_apply_ne hkn.symm _
          · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
        rw [hsum_eq, sub_self]
        simp [hn]
      · have hsum_eq : ∑ k ∈ Finset.range N, sectorIncl k (ψ.val.1 k) n = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hkn : k ≠ n := fun h => hn (h ▸ Finset.mem_range.mp hk)
            exact sectorIncl_apply_ne hkn.symm _
        rw [hsum_eq, sub_zero]
        simp [hn]
    have hsq : ‖ψ - φ_fs‖ ^ 2 < ε ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]
      have hev_diff : (SemiboundedForm.ofLinearPMap (totalAnnihilate (ℌ := ℌ))).eval (ψ - φ_fs).val =
          ∑' n : ℕ, (n : ℝ) * ‖(ψ.val.1 - φ) n‖ ^ 2 :=
        (SemiboundedForm.ofLinearPMap_eval (totalAnnihilate (ℌ := ℌ))
            ⟨(ψ - φ_fs).val.1, (ψ - φ_fs).val.2⟩).trans
          (norm_totalAnnihilate_sq ⟨(ψ - φ_fs).val.1, (ψ - φ_fs).val.2⟩)
      rw [hev_diff, norm_sq_eq_tsum]
      have htail1 : ∑' n : ℕ, (n : ℝ) * ‖(ψ.val.1 - φ) n‖ ^ 2 =
          ∑' n : ℕ, ((n + N : ℕ) : ℝ) * ‖ψ.val.1 (n + N)‖ ^ 2 := by
        have hsum_d1 : Summable (fun n : ℕ => (n : ℝ) * ‖(ψ.val.1 - φ) n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
            by_cases hn : n < N
            · simp [hdiff_coord n, hn]; positivity
            · simp [hdiff_coord n, hn]) hsum1
        rw [← hsum_d1.sum_add_tsum_nat_add N]
        have h0 : ∑ n ∈ Finset.range N, (n : ℝ) * ‖(ψ.val.1 - φ) n‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun n hn => by simp [hdiff_coord n, Finset.mem_range.mp hn]
        rw [h0, zero_add]
        refine tsum_congr fun n => by
          have : ¬(n + N < N) := by omega
          simp [hdiff_coord (n + N), this]
      have htail0 : ∑' n : ℕ, ‖(ψ.val.1 - φ) n‖ ^ 2 = ∑' n : ℕ, ‖ψ.val.1 (n + N)‖ ^ 2 := by
        have hsum_d : Summable (fun n : ℕ => ‖(ψ.val.1 - φ) n‖ ^ 2) := by
          simpa using (lp.memℓp (ψ.val.1 - φ)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        rw [← hsum_d.sum_add_tsum_nat_add N]
        have h0 : ∑ n ∈ Finset.range N, ‖(ψ.val.1 - φ) n‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun n hn => by simp [hdiff_coord n, Finset.mem_range.mp hn]
        rw [h0, zero_add]
        refine tsum_congr fun n => by
          have : ¬(n + N < N) := by omega
          simp [hdiff_coord (n + N), this]
      change (∑' n : ℕ, (n : ℝ) * ‖(ψ.val.1 - φ) n‖ ^ 2) +
          γ * (∑' n : ℕ, ‖(ψ.val.1 - φ) n‖ ^ 2) < ε ^ 2
      rw [htail1, htail0]
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt
    nlinarith [norm_nonneg (ψ - φ_fs), hε]
  exact SemiboundedForm.eq_of_hasFormCore_eq
    ((numberOp ℌ).form_isClosed _) hq_closed
    ((numberOp ℌ).form_hasFormCore_domain _) hcore_q fun ψ => by
      rw [(numberOp ℌ).form_eval_domain]
      have hev := SemiboundedForm.ofLinearPMap_eval (totalAnnihilate (ℌ := ℌ))
        ⟨ψ.1, hdom_le ψ.2⟩
      exact (heval_eq ψ).trans hev.symm

/-- Projection inequality on Fock space: for any orthogonal projection `P` (`P† = P`, `P² = P`)
and `ψ ∈ D(dΓ(1 - P))`,
`Re ⟪ψ, (1 - Γ(P)) ψ⟫ ≤ Re ⟪ψ, dΓ(1 - P) ψ⟫`. -/
theorem one_sub_secondQuant_proj_le_dGamma (P : ℌ →L[ℂ] ℌ) (hP_sa : IsSelfAdjoint P)
    (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1) :
    let Q : SelfAdjointOperator ℌ :=
      SelfAdjointOperator.ofCLM (ContinuousLinearMap.id ℂ ℌ - P)
        (by
          change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ ℌ - P) = _
          have hPa : ContinuousLinearMap.adjoint P = P := hP_sa
          rw [map_sub, ContinuousLinearMap.adjoint_id, hPa])
    ∀ ψ : (dGamma Q).toPMap.domain,
      (⟪(ψ : FockSpace ℌ), (ψ : FockSpace ℌ) - secondQuantContraction P hP_norm ψ.1⟫_ℂ).re ≤
        (⟪(ψ : FockSpace ℌ), (dGamma Q).toPMap ψ⟫_ℂ).re := by
  intro Q ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 (ψ.1 - secondQuantContraction P hP_norm ψ.1)),
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 ((dGamma Q).toPMap ψ))]
  have h1 := (lp.summable_inner (𝕜 := ℂ) ψ.1 (ψ.1 - secondQuantContraction P hP_norm ψ.1)).map
    Complex.reCLM.toAddMonoidHom Complex.continuous_re
  have h2 := (lp.summable_inner (𝕜 := ℂ) ψ.1 ((dGamma Q).toPMap ψ)).map
    Complex.reCLM.toAddMonoidHom Complex.continuous_re
  refine Summable.tsum_le_tsum (fun n => ?_) h1 h2
  rw [dGamma_apply]
  have hval : (dGammaSector n Q).toPMap ⟨ψ.1 n, ψ.2.1 n⟩ =
      dGammaSectorBounded n (ContinuousLinearMap.id ℂ ℌ - P) (ψ.1 n) := by
    have h := congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ) => S.toPMap)
      (dGammaSector_ofCLM n (ContinuousLinearMap.id ℂ ℌ - P)
        (by
          change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ ℌ - P) = _
          have hPa : ContinuousLinearMap.adjoint P = P := hP_sa
          rw [map_sub, ContinuousLinearMap.adjoint_id, hPa]))
    have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
    exact @hfun (ψ.1 n) (ψ.2.1 n) trivial
  rw [hval]
  exact one_sub_map_proj_le_dGammaSectorBounded n P hP_sa hP_idem (ψ.1 n)

end FullDGamma

/-! ### Positive Real Scaling and Form Monotonicity of `dΓ(T)` -/

section ScalingAndMonotonicity

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
lemma symCore_mono (n : ℕ) {D₁ D₂ : Submodule ℂ ℌ} (h : D₁ ≤ D₂) :
    symCore n D₁ ≤ symCore n D₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, fun i => h (hx i), rfl⟩

omit [CompleteSpace ℌ] in
lemma finiteParticleCore_mono {D₁ D₂ : Submodule ℂ ℌ} (h : D₁ ≤ D₂) :
    finiteParticleCore D₁ ≤ finiteParticleCore D₂ :=
  iSup_mono fun n => Submodule.map_mono (symCore_mono n h)

omit [CompleteSpace ℌ] in
lemma mem_finiteParticleCore_coord {D : Submodule ℂ ℌ} {ψ : FockSpace ℌ}
    (hψ : ψ ∈ finiteParticleCore D) (n : ℕ) :
    ψ n ∈ symCore n D := by
  have hle : finiteParticleCore D ≤
      (symCore n D).comap (sectorProj n).toLinearMap := by
    refine iSup_le fun m => Submodule.map_le_iff_le_comap.mpr fun u hu => ?_
    change sectorIncl m u n ∈ symCore n D
    by_cases hmn : m = n
    · subst hmn; rwa [sectorIncl_apply_same]
    · rw [sectorIncl_apply_ne (Ne.symm hmn)]; exact Submodule.zero_mem _
  exact hle hψ

omit [CompleteSpace ℌ] in
lemma mem_finiteParticleCore_iff {D : Submodule ℂ ℌ} {ψ : FockSpace ℌ} :
    ψ ∈ finiteParticleCore D ↔ ψ ∈ finiteParticle ℌ ∧ ∀ n : ℕ, ψ n ∈ symCore n D := by
  constructor
  · intro hψ
    exact ⟨finiteParticleCore_le_finiteParticle D hψ, mem_finiteParticleCore_coord hψ⟩
  · rintro ⟨hfin, hcoord⟩
    obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hfin
    have hsum : ψ = ∑ n ∈ Finset.range N, sectorIncl n (ψ n) := by
      refine lp.ext (funext fun m => ?_)
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hm : m < N
      · rw [Finset.sum_eq_single m]
        · exact (sectorIncl_apply_same m (ψ m)).symm
        · intro k _ hkm; exact sectorIncl_apply_ne hkm.symm (ψ k)
        · intro hnot; exact (hnot (Finset.mem_range.mpr hm)).elim
      · rw [hN m (not_lt.mp hm)]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkm : k ≠ m := fun h => hm (h ▸ Finset.mem_range.mp hk)
        exact sectorIncl_apply_ne hkm.symm (ψ k)
    rw [hsum]
    exact Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem n ⟨ψ n, hcoord n, rfl⟩

/-- Positive real scalar multiple `c • T` (`c > 0`) of a self-adjoint operator `T`. -/
def smulRealSelfAdjoint (c : ℝ) (hc : 0 < c) (T : SelfAdjointOperator ℌ) :
    SelfAdjointOperator ℌ where
  toPMap :=
    { domain := T.toPMap.domain
      toFun := (c : ℂ) • T.toPMap.toFun }
  isSelfAdjoint := by
    let S : ℌ →ₗ.[ℂ] ℌ := { domain := T.toPMap.domain, toFun := (c : ℂ) • T.toPMap.toFun }
    have hsym : S.IsSymmetric := fun x y => by
      change ⟪(c : ℂ) • T.toPMap x, (y : ℌ)⟫_ℂ = ⟪(x : ℌ), (c : ℂ) • T.toPMap y⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, T.isSymmetric x y]
    have hrange : ∀ s : ℝ, s ≠ 0 →
        LinearMap.range (S.subScalar (((s * c : ℝ) : ℂ) * Complex.I)).toFun = ⊤ := by
      intro s hs
      have hz : ((s : ℂ) * Complex.I).im ≠ 0 := by
        simp [hs]
      have hres := mem_operatorResolventSet_of_im_ne_zero T.isSelfAdjoint hz
      rw [eq_top_iff]
      intro y _
      let w : ℌ := resolvent T.toPMap ((s : ℂ) * Complex.I) ((c⁻¹ : ℝ) • y)
      have hw : w ∈ T.toPMap.domain := resolvent_mem_domain hres.1 _
      have hspec : T.toPMap ⟨w, hw⟩ - ((s : ℂ) * Complex.I) • w = (c⁻¹ : ℝ) • y :=
        subScalar_resolvent_apply hres.1 _
      refine ⟨⟨w, hw⟩, ?_⟩
      change (c : ℂ) • T.toPMap ⟨w, hw⟩ - (((s * c : ℝ) : ℂ) * Complex.I) • w = y
      have hsc : (((s * c : ℝ) : ℂ) * Complex.I) • w = (c : ℂ) • (((s : ℂ) * Complex.I) • w) := by
        rw [smul_smul]; congr 1; push_cast; ring
      rw [hsc, ← smul_sub, hspec, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    have hplus : LinearMap.range (S.subScalar ((c : ℂ) * Complex.I)).toFun = ⊤ := by
      have h := hrange 1 one_ne_zero
      rwa [one_mul] at h
    have hminus : LinearMap.range (S.subScalar (-((c : ℂ) * Complex.I))).toFun = ⊤ := by
      have h := hrange (-1) (by norm_num)
      rwa [neg_one_mul, Complex.ofReal_neg, neg_mul] at h
    exact isSelfAdjoint_of_range_subScalar_pm_I hsym (μ := c) hc.ne' hplus hminus

@[simp]
lemma smulRealSelfAdjoint_domain (c : ℝ) (hc : 0 < c) (T : SelfAdjointOperator ℌ) :
    (smulRealSelfAdjoint c hc T).toPMap.domain = T.toPMap.domain := rfl

@[simp]
lemma smulRealSelfAdjoint_apply (c : ℝ) (hc : 0 < c) (T : SelfAdjointOperator ℌ)
    (x : T.toPMap.domain) :
    (smulRealSelfAdjoint c hc T).toPMap x = (c : ℂ) • T.toPMap x := rfl

lemma smulRealSelfAdjoint_isSemiboundedBelow {c : ℝ} (hc : 0 < c)
    {T : SelfAdjointOperator ℌ} {m : ℝ} (hT : T.toPMap.IsSemiboundedBelow m) :
    (smulRealSelfAdjoint c hc T).toPMap.IsSemiboundedBelow (c * m) := by
  refine ⟨(smulRealSelfAdjoint c hc T).isSymmetric, fun x => ?_⟩
  change c * m * ‖(x : ℌ)‖ ^ 2 ≤ (⟪(x : ℌ), (c : ℂ) • T.toPMap x⟫_ℂ).re
  rw [inner_smul_right, Complex.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT.2 x) hc.le

lemma dGammaSector_smulReal (n : ℕ) {c : ℝ} (hc : 0 < c) (T : SelfAdjointOperator ℌ) :
    dGammaSector n (smulRealSelfAdjoint c hc T) =
      smulRealSelfAdjoint c hc (dGammaSector n T) := by
  ext1
  have hpre_le : dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap ≤
      (smulRealSelfAdjoint c hc (dGammaSector n T)).toPMap := by
    refine ⟨(dGammaSectorPre_le_dGammaSector n T).1, fun u v huv => ?_⟩
    have hpre_eq : dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap u =
        (c : ℂ) • dGammaSectorPre n T.toPMap ⟨u.1, u.2⟩ := by
      have hu : u.1 ∈ symCore n T.toPMap.domain := u.2
      refine Submodule.span_induction (p := fun w hw =>
          dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap ⟨w, hw⟩ =
            (c : ℂ) • dGammaSectorPre n T.toPMap ⟨w, hw⟩) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, hx, rfl⟩
        let xd : Fin n → T.toPMap.domain := fun i => ⟨x i, hx i⟩
        have h1 := dGammaSectorPre_symTprod n (smulRealSelfAdjoint c hc T).toPMap xd
        have h2 := dGammaSectorPre_symTprod n T.toPMap xd
        rw [h1, h2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change SymHilbert.ofTensor n
            (TensorPowerHilbert.ofPre n
              (TensorPowerPre.tprod
                (Function.update (fun i => (xd i : ℌ)) j ((c : ℂ) • T.toPMap (xd j))))) =
          (c : ℂ) • SymHilbert.ofTensor n
            (TensorPowerHilbert.ofPre n
              (TensorPowerPre.tprod
                (Function.update (fun i => (xd i : ℌ)) j (T.toPMap (xd j)))))
        rw [← map_smul, ← map_smul]
        congr 2
        exact MultilinearMap.map_update_smul
          (PiTensorProduct.tprod ℂ (s := fun _ : Fin n => ℌ))
          (fun i => (xd i : ℌ)) j (c : ℂ) (T.toPMap (xd j))
      · change dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap 0 =
          (c : ℂ) • dGammaSectorPre n T.toPMap 0
        rw [LinearPMap.map_zero, LinearPMap.map_zero, smul_zero]
      · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
        change dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap (⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩) =
          (c : ℂ) • dGammaSectorPre n T.toPMap (⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩)
        rw [LinearPMap.map_add, LinearPMap.map_add, ih₁, ih₂, smul_add]
      · intro r w₁ hw₁ ih₁
        change dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap (r • ⟨w₁, hw₁⟩) =
          (c : ℂ) • dGammaSectorPre n T.toPMap (r • ⟨w₁, hw₁⟩)
        rw [LinearPMap.map_smul, LinearPMap.map_smul, ih₁, smul_comm]
    change dGammaSectorPre n (smulRealSelfAdjoint c hc T).toPMap u =
      (c : ℂ) • (dGammaSector n T).toPMap v
    have hle : dGammaSectorPre n T.toPMap ⟨u.1, u.2⟩ = (dGammaSector n T).toPMap v :=
      (dGammaSectorPre_le_dGammaSector n T).2 huv
    exact hpre_eq.trans (congrArg ((c : ℂ) • ·) hle)
  have hcl_le : (dGammaSector n (smulRealSelfAdjoint c hc T)).toPMap ≤
      (smulRealSelfAdjoint c hc (dGammaSector n T)).toPMap := by
    have hcl := (smulRealSelfAdjoint c hc (dGammaSector n T)).isClosed
    have h := hcl.isClosable.closure_mono hpre_le
    rwa [isClosed_closure_eq hcl] at h
  exact isSelfAdjoint_eq_of_isSelfAdjoint_of_le
    (dGammaSector n (smulRealSelfAdjoint c hc T)).isSelfAdjoint
    (smulRealSelfAdjoint c hc (dGammaSector n T)).isSelfAdjoint hcl_le

theorem dGamma_smulReal {c : ℝ} (hc : 0 < c) (T : SelfAdjointOperator ℌ) :
    dGamma (smulRealSelfAdjoint c hc T) = smulRealSelfAdjoint c hc (dGamma T) := by
  ext1
  have hsec_eq : ∀ (n : ℕ) (u : (dGammaSector n (smulRealSelfAdjoint c hc T)).toPMap.domain)
      (v : (dGammaSector n T).toPMap.domain), (u : SymHilbert n ℌ) = v →
      (dGammaSector n (smulRealSelfAdjoint c hc T)).toPMap u =
        (c : ℂ) • (dGammaSector n T).toPMap v := fun n u v huv => by
    have h := congrArg SelfAdjointOperator.toPMap (dGammaSector_smulReal n hc T)
    have ⟨_, hfun⟩ := LinearPMap.ext_iff.mp h
    have hv' : v = ⟨u.1, huv.symm ▸ v.2⟩ := Subtype.ext huv.symm
    rw [hv']
    exact @hfun u.1 u.2 (huv.symm ▸ v.2)
  have hdom_sec : ∀ n : ℕ,
      (dGammaSector n (smulRealSelfAdjoint c hc T)).toPMap.domain =
        (dGammaSector n T).toPMap.domain := fun n =>
    (congrArg (fun S : SelfAdjointOperator (SymHilbert n ℌ) => S.toPMap.domain)
      (dGammaSector_smulReal n hc T)).trans rfl
  have hle : (dGamma (smulRealSelfAdjoint c hc T)).toPMap ≤
      (smulRealSelfAdjoint c hc (dGamma T)).toPMap := by
    refine ⟨fun ψ hψ => ?_, fun ψ φ hψφ => ?_⟩
    · rcases hψ with ⟨hmem, hsum⟩
      have hmem' : ∀ n : ℕ, ψ n ∈ (dGammaSector n T).toPMap.domain := fun n => by
        rw [← hdom_sec n]; exact hmem n
      refine ⟨hmem', ?_⟩
      have hscaled : Summable fun n : ℕ => c ^ 2 * ‖(dGammaSector n T).toPMap ⟨ψ n, hmem' n⟩‖ ^ 2 := by
        refine hsum.congr fun n => ?_
        rw [hsec_eq n ⟨ψ n, hmem n⟩ ⟨ψ n, hmem' n⟩ rfl, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc.le, mul_pow]
      have hinv := hscaled.mul_left ((c ^ 2)⁻¹)
      refine hinv.congr fun n => ?_
      field_simp [hc.ne']
    · refine lp.ext (funext fun n => ?_)
      have h1 : ((dGamma (smulRealSelfAdjoint c hc T)).toPMap ψ) n =
          (dGammaSector n (smulRealSelfAdjoint c hc T)).toPMap ⟨ψ.1 n, ψ.2.1 n⟩ :=
        dGamma_apply (smulRealSelfAdjoint c hc T) ψ n
      have h2 : ((dGamma T).toPMap ⟨φ.1, φ.2⟩) n =
          (dGammaSector n T).toPMap ⟨φ.1 n, φ.2.1 n⟩ :=
        dGamma_apply T ⟨φ.1, φ.2⟩ n
      have h3 : ((smulRealSelfAdjoint c hc (dGamma T)).toPMap φ) n =
          (c : ℂ) • ((dGamma T).toPMap ⟨φ.1, φ.2⟩) n := rfl
      rw [h1, h3, h2]
      exact hsec_eq n ⟨ψ.1 n, ψ.2.1 n⟩ ⟨φ.1 n, φ.2.1 n⟩ (congrArg (fun ξ : FockSpace ℌ => ξ n) hψφ)
  exact isSelfAdjoint_eq_of_isSelfAdjoint_of_le
    (dGamma (smulRealSelfAdjoint c hc T)).isSelfAdjoint
    (smulRealSelfAdjoint c hc (dGamma T)).isSelfAdjoint hle

omit [CompleteSpace ℌ] in
/-- Sector monotonicity of `dGammaSectorPre` via the orthonormal Gram-Schmidt decomposition
applied to the difference operator `T₂ - T₁|_{D(T₂)}`. -/
lemma dGammaSectorPre_mono (n : ℕ) {T₁ T₂ : ℌ →ₗ.[ℂ] ℌ}
    (hdom : T₂.domain ≤ T₁.domain)
    (hle : ∀ x : T₂.domain,
      (⟪(x : ℌ), T₁ ⟨x.1, hdom x.2⟩⟫_ℂ).re ≤ (⟪(x : ℌ), T₂ x⟫_ℂ).re)
    (u : (dGammaSectorPre n T₂).domain) :
    (⟪(u : SymHilbert n ℌ),
      dGammaSectorPre n T₁ ⟨u.1, symCore_mono n hdom u.2⟩⟫_ℂ).re ≤
      (⟪(u : SymHilbert n ℌ), dGammaSectorPre n T₂ u⟫_ℂ).re := by
  cases n with
  | zero =>
    rw [dGammaSectorPre_zero, dGammaSectorPre_zero]
  | succ k =>
    let T₃ : ℌ →ₗ.[ℂ] ℌ :=
      { domain := T₂.domain
        toFun := T₂.toFun - T₁.toFun.comp (Submodule.inclusion hdom) }
    have hdiff : dGammaSectorPre (k + 1) T₃ u =
        dGammaSectorPre (k + 1) T₂ u -
          dGammaSectorPre (k + 1) T₁ ⟨u.1, symCore_mono (k + 1) hdom u.2⟩ := by
      have hu : u.1 ∈ symCore (k + 1) T₂.domain := u.2
      refine Submodule.span_induction (p := fun w hw =>
          dGammaSectorPre (k + 1) T₃ ⟨w, hw⟩ =
            dGammaSectorPre (k + 1) T₂ ⟨w, hw⟩ -
              dGammaSectorPre (k + 1) T₁ ⟨w, symCore_mono (k + 1) hdom hw⟩) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, hx, rfl⟩
        let xd : Fin (k + 1) → T₂.domain := fun i => ⟨x i, hx i⟩
        let xd₁ : Fin (k + 1) → T₁.domain := fun i => ⟨x i, hdom (hx i)⟩
        have h3 := dGammaSectorPre_symTprod (k + 1) T₃ xd
        have h2 := dGammaSectorPre_symTprod (k + 1) T₂ xd
        have h1 := dGammaSectorPre_symTprod (k + 1) T₁ xd₁
        rw [h3, h2, h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change SymHilbert.ofTensor (k + 1)
            (TensorPowerHilbert.ofPre (k + 1)
              (TensorPowerPre.tprod
                (Function.update (fun i => (xd i : ℌ)) j (T₂ (xd j) - T₁ (xd₁ j))))) =
          SymHilbert.ofTensor (k + 1)
            (TensorPowerHilbert.ofPre (k + 1)
              (TensorPowerPre.tprod
                (Function.update (fun i => (xd i : ℌ)) j (T₂ (xd j))))) -
          SymHilbert.ofTensor (k + 1)
            (TensorPowerHilbert.ofPre (k + 1)
              (TensorPowerPre.tprod
                (Function.update (fun i => (xd₁ i : ℌ)) j (T₁ (xd₁ j)))))
        rw [← map_sub, ← map_sub]
        congr 2
        exact MultilinearMap.map_update_sub
          (PiTensorProduct.tprod ℂ (s := fun _ : Fin (k + 1) => ℌ))
          (fun i => (xd i : ℌ)) j (T₂ (xd j)) (T₁ (xd₁ j))
      · change dGammaSectorPre (k + 1) T₃ 0 =
          dGammaSectorPre (k + 1) T₂ 0 - dGammaSectorPre (k + 1) T₁ 0
        rw [LinearPMap.map_zero, LinearPMap.map_zero, LinearPMap.map_zero, sub_self]
      · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
        change dGammaSectorPre (k + 1) T₃ (⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩) =
          dGammaSectorPre (k + 1) T₂ (⟨w₁, hw₁⟩ + ⟨w₂, hw₂⟩) -
            dGammaSectorPre (k + 1) T₁
              (⟨w₁, symCore_mono (k + 1) hdom hw₁⟩ + ⟨w₂, symCore_mono (k + 1) hdom hw₂⟩)
        rw [LinearPMap.map_add, LinearPMap.map_add, LinearPMap.map_add, ih₁, ih₂]
        abel
      · intro r w₁ hw₁ ih₁
        change dGammaSectorPre (k + 1) T₃ (r • ⟨w₁, hw₁⟩) =
          dGammaSectorPre (k + 1) T₂ (r • ⟨w₁, hw₁⟩) -
            dGammaSectorPre (k + 1) T₁ (r • ⟨w₁, symCore_mono (k + 1) hdom hw₁⟩)
        rw [LinearPMap.map_smul, LinearPMap.map_smul, LinearPMap.map_smul, ih₁, smul_sub]
    obtain ⟨m, x, _, hdG, _⟩ := dGammaSectorPre_and_annihilate_orthonormal_decomp k T₃ u
    have hnonneg : 0 ≤ (⟪(u : SymHilbert (k + 1) ℌ), dGammaSectorPre (k + 1) T₃ u⟫_ℂ).re := by
      rw [hdG, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ => ?_)
      change 0 ≤ (⟪(x r : ℌ), T₂ (x r) - T₁ ⟨(x r).1, hdom (x r).2⟩⟫_ℂ).re
      rw [inner_sub_right, Complex.sub_re]
      linarith [hle (x r)]
    rw [hdiff, inner_sub_right, Complex.sub_re] at hnonneg
    linarith

/-- If a self-adjoint operator `S` is semibounded below by `0`, then `1` is a coercive shift for
its quadratic form `S.form`. -/
private lemma selfAdjoint_form_isCoerciveShift_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : SelfAdjointOperator H) (hS : S.toPMap.IsSemiboundedBelow 0)
    (hbdd : S.toPMap.BddBelow) :
    (S.form hbdd).IsCoerciveShift 1 := by
  let q := S.form hbdd
  intro x
  have h0 : 0 ≤ q.eval x := by
    have hcore := S.form_hasFormCore_domain hbdd
    obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
    have hcl := hcore.2 γ hγ ⟨x⟩
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨u, huD, hulim⟩ := hcl
    have hge : ∀ k, 0 ≤ q.eval (u k).val := fun k => by
      have h := S.form_eval_domain hbdd ⟨(u k).val.1, huD k⟩
      have hnn := hS.2 ⟨(u k).val.1, huD k⟩
      rw [zero_mul] at hnn
      have heq : (u k).val = ⟨(u k).val.1, hcore.le_domain (huD k)⟩ := rfl
      rw [heq, h]; exact hnn
    have ht : Tendsto (fun k => q.eval (u k).val) atTop (𝓝 (q.eval x)) := by
      have hnorm : Tendsto (fun k => ‖u k‖ ^ 2) atTop
          (𝓝 (‖(⟨x⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2)) := hulim.norm.pow 2
      have hH : Tendsto (fun k => ‖((u k).val : H)‖ ^ 2) atTop (𝓝 (‖(x : H)‖ ^ 2)) :=
        (((SemiboundedForm.FormSpace.toHilbert q γ hγ).continuous.tendsto ⟨x⟩).comp hulim).norm.pow 2
      have hsub := hnorm.sub (hH.const_mul γ)
      have heq1 : ∀ k, ‖u k‖ ^ 2 - γ * ‖((u k).val : H)‖ ^ 2 = q.eval (u k).val := fun k => by
        rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
      have heq2 : ‖(⟨x⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 - γ * ‖(x : H)‖ ^ 2 =
          q.eval x := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
      simpa only [heq1, heq2] using hsub
    exact ge_of_tendsto ht (Eventually.of_forall hge)
  linarith

/-- Abstract form monotonicity extension from an approximating submodule `D`:
if `q₁` is closed, `1` is a coercive shift for both `q₁` and `q₂`, `q₁ ≤ q₂` on `D`, and `D`
approximates every vector in `q₂.domain` in the `q₂`-form norm, then `q₂.domain ≤ q₁.domain`
and `q₁ ≤ q₂` on `q₂.domain`. -/
private lemma semiboundedForm_mono_of_approx {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q₁ q₂ : SemiboundedForm H) (hcl₁ : q₁.IsClosed)
    (h1₁ : q₁.IsCoerciveShift 1) (h1₂ : q₂.IsCoerciveShift 1)
    (D : Submodule ℂ H) (hD₁ : D ≤ q₁.domain) (hD₂ : D ≤ q₂.domain)
    (hcore_le : ∀ φ : D, q₁.eval ⟨φ.1, hD₁ φ.2⟩ ≤ q₂.eval ⟨φ.1, hD₂ φ.2⟩)
    (hD_approx : ∀ ψ : q₂.domain, ∃ u : ℕ → D,
      Tendsto (fun k => (⟨⟨(u k).1, hD₂ (u k).2⟩⟩ : SemiboundedForm.FormSpace q₂ 1 h1₂))
        atTop (𝓝 ⟨ψ⟩)) :
    ∃ hqdom : q₂.domain ≤ q₁.domain,
      ∀ ψ : q₂.domain, q₁.eval ⟨ψ.1, hqdom ψ.2⟩ ≤ q₂.eval ψ := by
  have : CompleteSpace (SemiboundedForm.FormSpace q₁ 1 h1₁) := hcl₁.completeSpace h1₁
  have hmain : ∀ ψ : q₂.domain,
      ∃ hmem : ψ.1 ∈ q₁.domain, q₁.eval ⟨ψ.1, hmem⟩ ≤ q₂.eval ψ := by
    intro ψ
    obtain ⟨u, hulim⟩ := hD_approx ψ
    let u₁ : ℕ → SemiboundedForm.FormSpace q₁ 1 h1₁ := fun k => ⟨⟨(u k).1, hD₁ (u k).2⟩⟩
    let u₂ : ℕ → SemiboundedForm.FormSpace q₂ 1 h1₂ := fun k => ⟨⟨(u k).1, hD₂ (u k).2⟩⟩
    have hulim2 : Tendsto u₂ atTop (𝓝 ⟨ψ⟩) := hulim
    have hnorm_le : ∀ φ : D,
        ‖(⟨⟨φ.1, hD₁ φ.2⟩⟩ : SemiboundedForm.FormSpace q₁ 1 h1₁)‖ ≤
          ‖(⟨⟨φ.1, hD₂ φ.2⟩⟩ : SemiboundedForm.FormSpace q₂ 1 h1₂)‖ := fun φ => by
      have hsq : ‖(⟨⟨φ.1, hD₁ φ.2⟩⟩ : SemiboundedForm.FormSpace q₁ 1 h1₁)‖ ^ 2 ≤
          ‖(⟨⟨φ.1, hD₂ φ.2⟩⟩ : SemiboundedForm.FormSpace q₂ 1 h1₂)‖ ^ 2 := by
        rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
        linarith [hcore_le φ]
      nlinarith [norm_nonneg (⟨⟨φ.1, hD₁ φ.2⟩⟩ : SemiboundedForm.FormSpace q₁ 1 h1₁),
        norm_nonneg (⟨⟨φ.1, hD₂ φ.2⟩⟩ : SemiboundedForm.FormSpace q₂ 1 h1₂)]
    have hcauchy2 : CauchySeq u₂ := hulim2.cauchySeq
    have hcauchy1 : CauchySeq u₁ := by
      rw [Metric.cauchySeq_iff] at hcauchy2 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy2 ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd ⊢
      exact (hnorm_le (u m - u n)).trans_lt hd
    obtain ⟨w₁, hw₁⟩ := cauchySeq_tendsto_of_complete hcauchy1
    have hH1 : Tendsto ((SemiboundedForm.FormSpace.toHilbert q₁ 1 h1₁) ∘ u₁) atTop
        (𝓝 (w₁.val : H)) :=
      ((SemiboundedForm.FormSpace.toHilbert q₁ 1 h1₁).continuous.tendsto w₁).comp hw₁
    have hH2 : Tendsto ((SemiboundedForm.FormSpace.toHilbert q₂ 1 h1₂) ∘ u₂) atTop
        (𝓝 (ψ : H)) :=
      ((SemiboundedForm.FormSpace.toHilbert q₂ 1 h1₂).continuous.tendsto ⟨ψ⟩).comp hulim2
    have hweq : (w₁.val : H) = ψ.1 := tendsto_nhds_unique hH1 hH2
    refine ⟨hweq ▸ w₁.val.2, ?_⟩
    have ht1 : Tendsto (fun k => ‖u₁ k‖ ^ 2) atTop (𝓝 (‖w₁‖ ^ 2)) := hw₁.norm.pow 2
    have ht2 : Tendsto (fun k => ‖u₂ k‖ ^ 2) atTop
        (𝓝 (‖(⟨ψ⟩ : SemiboundedForm.FormSpace q₂ 1 h1₂)‖ ^ 2)) := hulim2.norm.pow 2
    have hle_lim : ‖w₁‖ ^ 2 ≤ ‖(⟨ψ⟩ : SemiboundedForm.FormSpace q₂ 1 h1₂)‖ ^ 2 :=
      le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun k =>
        pow_le_pow_left₀ (norm_nonneg _) (hnorm_le (u k)) 2)
    rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq] at hle_lim
    have heval_eq : q₁.eval ⟨ψ.1, hweq ▸ w₁.val.2⟩ = q₁.eval w₁.val := by
      congr 1; exact Subtype.ext hweq.symm
    rw [heval_eq]
    rw [hweq] at hle_lim
    linarith
  exact ⟨fun ψ hψ => (hmain ⟨ψ, hψ⟩).1, fun ψ => (hmain ψ).2⟩

/-- Operator-core approximation in the `S.form` form norm: if `D` is an operator core for a
nonnegative self-adjoint operator `S`, then `D` approximates every element of `Q(S)` in the
form norm with shift `1`. -/
private lemma selfAdjoint_form_approx_of_hasCore {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : SelfAdjointOperator H)
    (hbdd : S.toPMap.BddBelow) {D : Submodule ℂ H}
    (hD_le : D ≤ S.toPMap.domain) (hcore_S : S.toPMap.HasCore D)
    (h1 : (S.form hbdd).IsCoerciveShift 1)
    (hD_q : D ≤ (S.form hbdd).domain) (ψ : (S.form hbdd).domain) :
    ∃ u : ℕ → D,
      Tendsto (fun k => (⟨⟨(u k).1, hD_q (u k).2⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1))
        atTop (𝓝 ⟨ψ⟩) := by
  have hcore_dom := S.form_hasFormCore_domain hbdd
  have hcl_dom := hcore_dom.2 1 h1 ⟨ψ⟩
  have hcore_op := LinearPMap.hasCore_def hcore_S
  have happrox_eps : ∀ ε : ℝ, 0 < ε → ∃ φ : D,
      ‖(⟨⟨φ.1, hD_q φ.2⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - ⟨ψ⟩‖ < ε := by
    intro ε hε
    obtain ⟨v, hv_dom, hv_dist⟩ := Metric.mem_closure_iff.mp hcl_dom (ε / 2) (half_pos hε)
    have hv_graph : (v.val.1, S.toPMap ⟨v.val.1, hv_dom⟩) ∈
        (S.toPMap.domRestrict D).graph.topologicalClosure := by
      have hcl_S : (S.toPMap.domRestrict D).IsClosable :=
        LinearPMap.isClosable_iff_exists_closed_extension.mpr
          ⟨S.toPMap, S.isClosed, LinearPMap.domRestrict_le⟩
      rw [hcl_S.graph_closure_eq_closure_graph, hcore_op]
      exact S.toPMap.mem_graph ⟨v.val.1, hv_dom⟩
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hv_graph
    have hseq_form : Tendsto (fun k =>
        (⟪(seq k).1 - v.val.1, (seq k).2 - S.toPMap ⟨v.val.1, hv_dom⟩⟫_ℂ).re +
          1 * ‖(seq k).1 - v.val.1‖ ^ 2) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun k => (seq k).1 - v.val.1) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          ((continuous_fst.tendsto _).comp hseq_tend).sub (tendsto_const_nhds (x := v.val.1))
      have ht2 : Tendsto (fun k => (seq k).2 - S.toPMap ⟨v.val.1, hv_dom⟩) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          ((continuous_snd.tendsto _).comp hseq_tend).sub
            (tendsto_const_nhds (x := S.toPMap ⟨v.val.1, hv_dom⟩))
      have htin : Tendsto (fun k => (⟪(seq k).1 - v.val.1,
          (seq k).2 - S.toPMap ⟨v.val.1, hv_dom⟩⟫_ℂ).re) atTop (𝓝 0) := by
        simpa only [Function.comp_def, inner_zero_left, Complex.zero_re] using
          (Complex.continuous_re.tendsto _).comp (ht1.inner ht2)
      have htn : Tendsto (fun k => 1 * ‖(seq k).1 - v.val.1‖ ^ 2) atTop (𝓝 0) := by
        simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
          (ht1.norm.pow 2).const_mul (1 : ℝ)
      simpa only [add_zero] using htin.add htn
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hseq_form ((ε / 2) ^ 2) (by positivity)
    have hmk : seq k ∈ (S.toPMap.domRestrict D).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    refine ⟨⟨w.1, w.2.1⟩, ?_⟩
    have hsq_diff : ‖(⟨⟨w.1, hD_q w.2.1⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - v‖ ^ 2 <
        (ε / 2) ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]
      let diff_d : S.toPMap.domain := ⟨w.1, hD_le w.2.1⟩ - ⟨v.val.1, hv_dom⟩
      have hev := S.form_eval_domain hbdd diff_d
      have hsub_val : ((⟨⟨w.1, hD_q w.2.1⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - v).val =
          ⟨diff_d.1, hcore_dom.le_domain diff_d.2⟩ := rfl
      rw [hsub_val, hev]
      have hmap_sub : S.toPMap diff_d =
          S.toPMap ⟨w.1, hD_le w.2.1⟩ - S.toPMap ⟨v.val.1, hv_dom⟩ :=
        LinearPMap.map_sub _ _ _
      rw [hmap_sub]
      have hlt := hk k le_rfl
      rw [Real.dist_eq, sub_zero] at hlt
      have h1eq : (seq k).1 = w.1 := hw1.symm
      have h2eq : (seq k).2 = S.toPMap ⟨w.1, hD_le w.2.1⟩ := hw2.symm
      rw [h1eq, h2eq] at hlt
      exact (le_abs_self _).trans_lt hlt
    have hnorm_diff : ‖(⟨⟨w.1, hD_q w.2.1⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - v‖ <
        ε / 2 := by
      nlinarith [norm_nonneg ((⟨⟨w.1, hD_q w.2.1⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - v)]
    rw [dist_eq_norm, norm_sub_rev] at hv_dist
    calc ‖(⟨⟨w.1, hD_q w.2.1⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - ⟨ψ⟩‖
        ≤ ‖(⟨⟨w.1, hD_q w.2.1⟩⟩ : SemiboundedForm.FormSpace (S.form hbdd) 1 h1) - v‖ + ‖v - ⟨ψ⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hnorm_diff hv_dist
      _ = ε := add_halves ε
  choose u hu using fun k : ℕ => happrox_eps (((k : ℝ) + 1)⁻¹) (by positivity)
  refine ⟨u, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  refine (hu k).trans ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hgt : ε⁻¹ < (k : ℝ) + 1 := by
    have hNle : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  exact (inv_lt_comm₀ hε hk_pos).mp hgt

/-- Form monotonicity of `dΓ`: if `0 ≤ T₁ ≤ T₂` (with `D(T₂) ≤ D(T₁)`), then
`Q(dΓ(T₂)) ≤ Q(dΓ(T₁))` and `q_{dΓ(T₁)}[ψ] ≤ q_{dΓ(T₂)}[ψ]` on `Q(dΓ(T₂))`. -/
theorem dGamma_form_mono {T₁ T₂ : SelfAdjointOperator ℌ}
    (hT₁ : T₁.toPMap.IsSemiboundedBelow 0) (hT₂ : T₂.toPMap.IsSemiboundedBelow 0)
    (hdom : T₂.toPMap.domain ≤ T₁.toPMap.domain)
    (hle : ∀ x : T₂.toPMap.domain,
      (⟪(x : ℌ), T₁.toPMap ⟨x.1, hdom x.2⟩⟫_ℂ).re ≤ (⟪(x : ℌ), T₂.toPMap x⟫_ℂ).re) :
    let q₁ := (dGamma T₁).form (dGamma_bddBelow_of_nonneg T₁ hT₁)
    let q₂ := (dGamma T₂).form (dGamma_bddBelow_of_nonneg T₂ hT₂)
    ∃ hqdom : q₂.domain ≤ q₁.domain,
      ∀ ψ : q₂.domain, q₁.eval ⟨ψ.1, hqdom ψ.2⟩ ≤ q₂.eval ψ := by
  intro q₁ q₂
  let D : Submodule ℂ (FockSpace ℌ) := finiteParticleCore T₂.toPMap.domain
  have hD_le1 : D ≤ (dGamma T₁).toPMap.domain :=
    (finiteParticleCore_mono hdom).trans (finiteParticleCore_le_dGamma_domain T₁)
  have hD_le2 : D ≤ (dGamma T₂).toPMap.domain := finiteParticleCore_le_dGamma_domain T₂
  have hD_le_q1 : D ≤ q₁.domain := hD_le1.trans ((dGamma T₁).form_hasFormCore_domain _).le_domain
  have hD_le_q2 : D ≤ q₂.domain := hD_le2.trans ((dGamma T₂).form_hasFormCore_domain _).le_domain
  have hcore_le : ∀ φ : D,
      q₁.eval ⟨φ.1, hD_le_q1 φ.2⟩ ≤ q₂.eval ⟨φ.1, hD_le_q2 φ.2⟩ := by
    intro φ
    rw [(dGamma T₁).form_eval_domain _ ⟨φ.1, hD_le1 φ.2⟩,
      (dGamma T₂).form_eval_domain _ ⟨φ.1, hD_le2 φ.2⟩]
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) φ.1 ((dGamma T₁).toPMap ⟨φ.1, hD_le1 φ.2⟩)),
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) φ.1 ((dGamma T₂).toPMap ⟨φ.1, hD_le2 φ.2⟩))]
    have hs1 := (lp.summable_inner (𝕜 := ℂ) φ.1 ((dGamma T₁).toPMap ⟨φ.1, hD_le1 φ.2⟩)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re
    have hs2 := (lp.summable_inner (𝕜 := ℂ) φ.1 ((dGamma T₂).toPMap ⟨φ.1, hD_le2 φ.2⟩)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re
    refine Summable.tsum_le_tsum (fun n => ?_) hs1 hs2
    have hφn : φ.1 n ∈ symCore n T₂.toPMap.domain :=
      mem_finiteParticleCore_coord φ.2 n
    have h1 : ((dGamma T₁).toPMap ⟨φ.1, hD_le1 φ.2⟩) n =
        dGammaSectorPre n T₁.toPMap ⟨φ.1 n, symCore_mono n hdom hφn⟩ := by
      rw [dGamma_apply]
      exact ((dGammaSectorPre_le_dGammaSector n T₁).2 rfl).symm
    have h2 : ((dGamma T₂).toPMap ⟨φ.1, hD_le2 φ.2⟩) n =
        dGammaSectorPre n T₂.toPMap ⟨φ.1 n, hφn⟩ := by
      rw [dGamma_apply]
      exact ((dGammaSectorPre_le_dGammaSector n T₂).2 rfl).symm
    rw [h1, h2]
    exact dGammaSectorPre_mono n hdom hle ⟨φ.1 n, hφn⟩
  have h1_coerc1 : q₁.IsCoerciveShift 1 :=
    selfAdjoint_form_isCoerciveShift_one (dGamma T₁)
      (dGamma_isSemiboundedBelow_zero T₁ hT₁) (dGamma_bddBelow_of_nonneg T₁ hT₁)
  have h1_coerc2 : q₂.IsCoerciveShift 1 :=
    selfAdjoint_form_isCoerciveShift_one (dGamma T₂)
      (dGamma_isSemiboundedBelow_zero T₂ hT₂) (dGamma_bddBelow_of_nonneg T₂ hT₂)
  exact semiboundedForm_mono_of_approx q₁ q₂ ((dGamma T₁).form_isClosed _)
    h1_coerc1 h1_coerc2 D hD_le_q1 hD_le_q2 hcore_le
    (selfAdjoint_form_approx_of_hasCore (dGamma T₂)
      (dGamma_bddBelow_of_nonneg T₂ hT₂)
      hD_le2 (dGamma_hasCore_finiteParticleCore T₂) h1_coerc2 hD_le_q2)

end ScalingAndMonotonicity

/-! ### Sharp Energy-Relative Bounds for `a(f)`, `a*(f)`, `Φ(f)`, `φ(f)` -/

section EnergyRelativeBounds

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
/-- Cauchy-Schwarz inequality for a nonnegative symmetric operator `T ≥ 0`:
for every `g, x ∈ D(T)`, `‖⟪T g, x⟫‖² ≤ Re ⟪g, T g⟫ · Re ⟪x, T x⟫`. -/
lemma inner_sq_le_of_isSemiboundedBelow_zero {T : ℌ →ₗ.[ℂ] ℌ}
    (hT0 : T.IsSemiboundedBelow 0) (g x : T.domain) :
    ‖⟪T g, (x : ℌ)⟫_ℂ‖ ^ 2 ≤
      (⟪(g : ℌ), T g⟫_ℂ).re * (⟪(x : ℌ), T x⟫_ℂ).re := by
  have hsym := hT0.1
  have hq : ∀ y : T.domain, 0 ≤ (⟪(y : ℌ), T y⟫_ℂ).re := fun y => by
    have h := hT0.2 y; rwa [zero_mul] at h
  have hgx : ⟪T g, (x : ℌ)⟫_ℂ = ⟪(g : ℌ), T x⟫_ℂ := hsym g x
  let a : ℝ := (⟪(x : ℌ), T x⟫_ℂ).re
  let c : ℝ := (⟪(g : ℌ), T g⟫_ℂ).re
  let b : ℝ := ‖⟪(g : ℌ), T x⟫_ℂ‖
  have ha0 : 0 ≤ a := hq x
  have hc0 : 0 ≤ c := hq g
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    by_cases h0 : ⟪(g : ℌ), T x⟫_ℂ = 0
    · have hb0 : b = 0 := by simp [b, h0]
      rw [hb0]; nlinarith [sq_nonneg t]
    · let θ : ℂ := (b : ℂ) / ⟪(g : ℌ), T x⟫_ℂ
      have hθ_norm : ‖θ‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact div_self (norm_ne_zero_iff.mpr h0)
      have hθ_mul : θ * ⟪(g : ℌ), T x⟫_ℂ = (b : ℂ) := div_mul_cancel₀ _ h0
      have hpos := hq (g + ((t : ℂ) * θ) • x)
      have hexp : ⟪((g + ((t : ℂ) * θ) • x : T.domain) : ℌ),
          T (g + ((t : ℂ) * θ) • x)⟫_ℂ =
          ⟪(g : ℌ), T g⟫_ℂ + ((t : ℂ) * θ) * ⟪(g : ℌ), T x⟫_ℂ +
            starRingEnd ℂ ((t : ℂ) * θ) * ⟪(x : ℌ), T g⟫_ℂ +
            ((t ^ 2 : ℝ) : ℂ) * ⟪(x : ℌ), T x⟫_ℂ := by
        rw [LinearPMap.map_add, LinearPMap.map_smul]
        change ⟪(g : ℌ) + ((t : ℂ) * θ) • (x : ℌ), T g + ((t : ℂ) * θ) • T x⟫_ℂ = _
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right]
        have hmul : starRingEnd ℂ ((t : ℂ) * θ) * ((t : ℂ) * θ) = ((t ^ 2 : ℝ) : ℂ) := by
          rw [map_mul, Complex.conj_ofReal]
          have hθsq : starRingEnd ℂ θ * θ = 1 := by
            rw [Complex.conj_mul', hθ_norm]; simp
          calc (t : ℂ) * starRingEnd ℂ θ * ((t : ℂ) * θ)
              = (t : ℂ) * (t : ℂ) * (starRingEnd ℂ θ * θ) := by ring
            _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hθsq, mul_one]; push_cast; ring
        rw [← mul_assoc (starRingEnd ℂ ((t : ℂ) * θ)), hmul]
        ring
      have hre : (⟪((g + ((t : ℂ) * θ) • x : T.domain) : ℌ),
          T (g + ((t : ℂ) * θ) • x)⟫_ℂ).re = a * t ^ 2 + 2 * b * t + c := by
        rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
        have h1 : (((t : ℂ) * θ) * ⟪(g : ℌ), T x⟫_ℂ).re = b * t := by
          rw [mul_assoc, hθ_mul, mul_comm, Complex.re_ofReal_mul, Complex.ofReal_re]
        have h2 : (starRingEnd ℂ ((t : ℂ) * θ) * ⟪(x : ℌ), T g⟫_ℂ).re = b * t := by
          have hsym' : ⟪(x : ℌ), T g⟫_ℂ = starRingEnd ℂ ⟪(g : ℌ), T x⟫_ℂ := by
            rw [← inner_conj_symm, hsym g x]
          rw [hsym', ← map_mul, Complex.conj_re]
          exact h1
        rw [h1, h2]
        dsimp only [a, c]
        ring
      linarith
  rw [hgx]
  change b ^ 2 ≤ c * a
  by_cases ha : a = 0
  · rw [ha, mul_zero]
    by_contra hgt
    push Not at hgt
    have hbpos : 0 < b := by nlinarith [norm_nonneg ⟪(g : ℌ), T x⟫_ℂ]
    have hneg := hquad (-(c + 1) / (2 * b))
    rw [ha, zero_mul, zero_add] at hneg
    have hcalc : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
      field_simp [hbpos.ne']; ring
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hmin := hquad (-b / a)
    have hcalc : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (c * a - b ^ 2) / a := by
      field_simp [hapos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Sector energy-relative bound for `annihilateSector`:
if `T ≥ 0` and `‖⟪f, x⟫‖² ≤ C² Re ⟪x, T x⟫` on `D(T)`, then for every `n : ℕ` and
`u ∈ D(dΓ_{n+1}(T))`, `‖a_n(f) u‖² ≤ C² Re ⟪u, dΓ_{n+1}(T) u⟫`. -/
theorem norm_annihilateSector_sq_le_dGammaSector (n : ℕ) (T : SelfAdjointOperator ℌ)
    (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (u : (dGammaSector (n + 1) T).toPMap.domain) :
    ‖annihilateSector n f u.1‖ ^ 2 ≤
      C ^ 2 * (⟪(u : SymHilbert (n + 1) ℌ), (dGammaSector (n + 1) T).toPMap u⟫_ℂ).re := by
  have hpre : ∀ w : (dGammaSectorPre (n + 1) T.toPMap).domain,
      ‖annihilateSector n f w.1‖ ^ 2 ≤
        C ^ 2 * (⟪(w : SymHilbert (n + 1) ℌ), dGammaSectorPre (n + 1) T.toPMap w⟫_ℂ).re := by
    intro w
    obtain ⟨m, x, _, hdG, hann⟩ := dGammaSectorPre_and_annihilate_orthonormal_decomp n T.toPMap w
    rw [hann f, hdG, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum,
      ← mul_assoc, mul_comm (C ^ 2), mul_assoc]
    push_cast
    rw [Finset.mul_sum (a := C ^ 2)]
    exact mul_le_mul_of_nonneg_left (a := (n : ℝ) + 1)
      (Finset.sum_le_sum fun r _ => hf (x r)) (by positivity)
  have hcl := (dGammaSectorPre_isEssentiallySelfAdjoint (n + 1) T).1
  have hgraph : (u.1, (dGammaSector (n + 1) T).toPMap u) ∈
      (dGammaSectorPre (n + 1) T.toPMap).graph.topologicalClosure := by
    rw [hcl.graph_closure_eq_closure_graph]
    exact (dGammaSector (n + 1) T).toPMap.mem_graph u
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hle_seq : ∀ k, ‖annihilateSector n f (seq k).1‖ ^ 2 ≤
      C ^ 2 * (⟪(seq k).1, (seq k).2⟫_ℂ).re := fun k => by
    have hmk : seq k ∈ (dGammaSectorPre (n + 1) T.toPMap).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    rw [← hw1, ← hw2]
    exact hpre w
  have ht_fst : Tendsto (fun k => (seq k).1) atTop (𝓝 u.1) :=
    (continuous_fst.tendsto _).comp hseq_tend
  have ht_snd : Tendsto (fun k => (seq k).2) atTop (𝓝 ((dGammaSector (n + 1) T).toPMap u)) :=
    (continuous_snd.tendsto _).comp hseq_tend
  have ht1 : Tendsto (fun k => ‖annihilateSector n f (seq k).1‖ ^ 2) atTop
      (𝓝 (‖annihilateSector n f u.1‖ ^ 2)) :=
    (((annihilateSector n f).continuous.tendsto u.1).comp ht_fst).norm.pow 2
  have ht2 : Tendsto (fun k => C ^ 2 * (⟪(seq k).1, (seq k).2⟫_ℂ).re) atTop
      (𝓝 (C ^ 2 * (⟪(u : SymHilbert (n + 1) ℌ), (dGammaSector (n + 1) T).toPMap u⟫_ℂ).re)) :=
    ((Complex.continuous_re.tendsto _).comp (ht_fst.inner ht_snd)).const_mul (C ^ 2)
  exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hle_seq)

/-- Domain inclusion `D(dΓ(T)) ≤ createDomain f` when `T ≥ 0` and `f` satisfies the one-particle
energy bound `‖⟪f, x⟫‖² ≤ C² Re ⟪x, T x⟫`. -/
theorem dGamma_domain_le_createDomain (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re) :
    (dGamma T).toPMap.domain ≤ createDomain f := by
  have _ := hT0
  intro ψ hψ
  rw [mem_createDomain_iff_summable]
  have hsum_all : Summable fun n : ℕ =>
      (⟪ψ n, ((dGamma T).toPMap ⟨ψ, hψ⟩) n⟫_ℂ).re :=
    (lp.summable_inner (𝕜 := ℂ) ψ ((dGamma T).toPMap ⟨ψ, hψ⟩)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re
  have hsum_shift : Summable fun n : ℕ =>
      C ^ 2 * (⟪ψ (n + 1), (dGammaSector (n + 1) T).toPMap ⟨ψ (n + 1), hψ.1 (n + 1)⟩⟫_ℂ).re := by
    refine (((summable_nat_add_iff 1).mpr hsum_all).mul_left (C ^ 2)).congr fun n => ?_
    rw [dGamma_apply]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hsum_shift
  exact norm_annihilateSector_sq_le_dGammaSector n T f hf ⟨ψ (n + 1), hψ.1 (n + 1)⟩

/-- Sharp energy-relative annihilation bound on `D(dΓ(T))`:
`‖a(f) ψ‖² ≤ C² Re ⟪ψ, dΓ(T) ψ⟫`. -/
theorem norm_annihilate_sq_le_dGamma (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : (dGamma T).toPMap.domain) :
    ‖annihilate f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ^ 2 ≤
      C ^ 2 * (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re := by
  have hdom : ψ.1 ∈ createDomain f := dGamma_domain_le_createDomain T hT0 f hf ψ.2
  have hlhs : ‖annihilate f ⟨ψ.1, hdom⟩‖ ^ 2 =
      ∑' n : ℕ, ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2 := by
    rw [norm_sq_eq_tsum]
    exact tsum_congr fun n => by rw [annihilate_apply]
  have hrhs : C ^ 2 * (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re =
      ∑' n : ℕ, C ^ 2 * (⟪ψ.1 n, ((dGamma T).toPMap ψ) n⟫_ℂ).re := by
    rw [lp.inner_eq_tsum,
      Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) ψ.1 ((dGamma T).toPMap ψ)), ← tsum_mul_left]
  have hsum_a : Summable fun n : ℕ => ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2 :=
    mem_createDomain_iff_summable.mp hdom
  have hsum_dG : Summable fun n : ℕ => C ^ 2 * (⟪ψ.1 n, ((dGamma T).toPMap ψ) n⟫_ℂ).re :=
    ((lp.summable_inner (𝕜 := ℂ) ψ.1 ((dGamma T).toPMap ψ)).map
      Complex.reCLM.toAddMonoidHom Complex.continuous_re).mul_left (C ^ 2)
  have h0_nn : 0 ≤ C ^ 2 * (⟪ψ.1 0, ((dGamma T).toPMap ψ) 0⟫_ℂ).re := by
    rw [dGamma_apply]
    have hsec0 := (dGammaSector_isSemiboundedBelow 0 T hT0).2 ⟨ψ.1 0, ψ.2.1 0⟩
    simp only [Nat.cast_zero, zero_mul] at hsec0
    exact mul_nonneg (sq_nonneg C) hsec0
  have hsum_dG_shift : Summable fun n : ℕ =>
      C ^ 2 * (⟪ψ.1 (n + 1), ((dGamma T).toPMap ψ) (n + 1)⟫_ℂ).re :=
    (summable_nat_add_iff
      (f := fun n : ℕ => C ^ 2 * (⟪ψ.1 n, ((dGamma T).toPMap ψ) n⟫_ℂ).re) 1).mpr hsum_dG
  have htail : ∑' n : ℕ, ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2 ≤
      ∑' n : ℕ, C ^ 2 * (⟪ψ.1 (n + 1), ((dGamma T).toPMap ψ) (n + 1)⟫_ℂ).re := by
    refine Summable.tsum_le_tsum (fun n => ?_) hsum_a hsum_dG_shift
    rw [dGamma_apply]
    exact norm_annihilateSector_sq_le_dGammaSector n T f hf ⟨ψ.1 (n + 1), ψ.2.1 (n + 1)⟩
  have hsplit := hsum_dG.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  calc ‖annihilate f ⟨ψ.1, hdom⟩‖ ^ 2
      = ∑' n : ℕ, ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2 := hlhs
    _ ≤ ∑' n : ℕ, C ^ 2 * (⟪ψ.1 (n + 1), ((dGamma T).toPMap ψ) (n + 1)⟫_ℂ).re := htail
    _ ≤ C ^ 2 * (⟪ψ.1 0, ((dGamma T).toPMap ψ) 0⟫_ℂ).re +
          ∑' n : ℕ, C ^ 2 * (⟪ψ.1 (n + 1), ((dGamma T).toPMap ψ) (n + 1)⟫_ℂ).re :=
        le_add_of_nonneg_left h0_nn
    _ = ∑' n : ℕ, C ^ 2 * (⟪ψ.1 n, ((dGamma T).toPMap ψ) n⟫_ℂ).re := hsplit
    _ = C ^ 2 * (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re := hrhs.symm

/-- Sharp energy-relative creation bound on `D(dΓ(T))`:
`‖a*(f) ψ‖² ≤ C² Re ⟪ψ, dΓ(T) ψ⟫ + ‖f‖² ‖ψ‖²`. -/
theorem norm_create_sq_le_dGamma (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : (dGamma T).toPMap.domain) :
    ‖create f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ^ 2 ≤
      C ^ 2 * (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re + ‖f‖ ^ 2 * ‖(ψ : FockSpace ℌ)‖ ^ 2 :=
  (norm_create_sq_eq f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩).le.trans
    (add_le_add (norm_annihilate_sq_le_dGamma T hT0 f hf ψ) le_rfl)

/-- Sharp energy-relative field bound on `D(dΓ(T))` with exact constant `4`:
`‖Φ(f) ψ‖² ≤ 4 C² Re ⟪ψ, dΓ(T) ψ⟫ + 2 ‖f‖² ‖ψ‖²`. -/
theorem norm_fieldOp_sq_le_dGamma (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : (dGamma T).toPMap.domain) :
    ‖fieldOp f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ^ 2 ≤
      4 * C ^ 2 * (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re +
        2 * ‖f‖ ^ 2 * ‖(ψ : FockSpace ℌ)‖ ^ 2 := by
  have h1 := norm_fieldOp_sq_le_annihilate f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩
  have h2 := mul_le_mul_of_nonneg_left (norm_annihilate_sq_le_dGamma T hT0 f hf ψ) (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_assoc] at h2
  exact h1.trans (add_le_add h2 le_rfl)

/-- Linear energy-relative field bound on `D(dΓ(T))`:
`‖Φ(f) ψ‖ ≤ 2 C √(Re ⟪ψ, dΓ(T) ψ⟫) + ‖f‖ ‖ψ‖`. -/
theorem norm_fieldOp_le_dGamma (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : (dGamma T).toPMap.domain) :
    ‖fieldOp f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ≤
      2 * C * Real.sqrt (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re +
        ‖f‖ * ‖(ψ : FockSpace ℌ)‖ := by
  have hdom := dGamma_domain_le_createDomain T hT0 f hf ψ.2
  have ha_sq := norm_annihilate_sq_le_dGamma T hT0 f hf ψ
  have hdG_nn : 0 ≤ (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re := by
    have h := (dGamma_isSemiboundedBelow_zero T hT0).2 ψ; rwa [zero_mul] at h
  let a : ℝ := ‖annihilate f ⟨ψ.1, hdom⟩‖
  let c : ℝ := ‖create f ⟨ψ.1, hdom⟩‖
  let r : ℝ := ‖f‖ * ‖(ψ : FockSpace ℌ)‖
  have ha : a ≤ C * Real.sqrt (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re := by
    have hsq : a ^ 2 ≤ (C * Real.sqrt (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdG_nn]; exact ha_sq
    nlinarith [norm_nonneg (annihilate f ⟨ψ.1, hdom⟩),
      mul_nonneg hC (Real.sqrt_nonneg (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re)]
  have hc : c ≤ a + r := by
    have hsq : c ^ 2 = a ^ 2 + r ^ 2 := by
      dsimp only [c, a, r]
      rw [mul_pow]
      exact norm_create_sq_eq f ⟨ψ.1, hdom⟩
    have ha0 : 0 ≤ a := norm_nonneg _
    have hc0 : 0 ≤ c := norm_nonneg _
    have hr0 : 0 ≤ r := mul_nonneg (norm_nonneg f) (norm_nonneg (ψ : FockSpace ℌ))
    nlinarith [mul_nonneg ha0 hr0]
  have htr : ‖fieldOp f ⟨ψ.1, hdom⟩‖ ≤ c + a := by
    have hf_eq : fieldOp f ⟨ψ.1, hdom⟩ = create f ⟨ψ.1, hdom⟩ + annihilate f ⟨ψ.1, hdom⟩ :=
      fieldOp_apply f ⟨ψ.1, hdom⟩
    rw [hf_eq]; exact norm_add_le _ _
  linarith

/-- Energy-relative bound for Segal field `φ(f) = (√2)⁻¹ Φ(f)` on `D(dΓ(T))`. -/
theorem norm_segalField_sq_le_dGamma (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : (dGamma T).toPMap.domain) :
    ‖segalField f ⟨ψ.1, dGamma_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ^ 2 ≤
      2 * C ^ 2 * (⟪(ψ : FockSpace ℌ), (dGamma T).toPMap ψ⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖(ψ : FockSpace ℌ)‖ ^ 2 := by
  have hdom := dGamma_domain_le_createDomain T hT0 f hf ψ.2
  have hseg : segalField f ⟨ψ.1, hdom⟩ =
      ((Real.sqrt 2 : ℂ)⁻¹) • fieldOp f ⟨ψ.1, hdom⟩ := segalField_apply f ⟨ψ.1, hdom⟩
  rw [hseg, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  linarith [norm_fieldOp_sq_le_dGamma T hT0 f hf ψ]

/-- Form-domain extension of the energy-relative annihilation bound to ALL `ψ ∈ Q(dΓ(T))`:
`Q(dΓ(T)) ≤ createDomain f` and `‖a(f) ψ‖² ≤ C² q_{dΓ(T)}[ψ]`. -/
theorem dGamma_form_domain_le_createDomain_and_bound (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain) :
    ∃ hmem : ψ.1 ∈ createDomain f,
      ‖annihilate f ⟨ψ.1, hmem⟩‖ ^ 2 ≤
        C ^ 2 * ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval ψ := by
  let q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
  have hcore := (dGamma T).form_hasFormCore_domain (dGamma_bddBelow_of_nonneg T hT0)
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hcl := hcore.2 γ hγ ⟨ψ⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, hu_dom, hulim⟩ := hcl
  have hHlim : Tendsto (fun k => ((u k).val : FockSpace ℌ)) atTop (𝓝 ψ.1) :=
    ((SemiboundedForm.FormSpace.toHilbert q γ hγ).continuous.tendsto ⟨ψ⟩).comp hulim
  have hqlim : Tendsto (fun k => q.eval (u k).val) atTop (𝓝 (q.eval ψ)) := by
    have hnorm : Tendsto (fun k => ‖u k‖ ^ 2) atTop
        (𝓝 (‖(⟨ψ⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2)) := hulim.norm.pow 2
    have hH : Tendsto (fun k => ‖((u k).val : FockSpace ℌ)‖ ^ 2) atTop
        (𝓝 (‖(ψ : FockSpace ℌ)‖ ^ 2)) := hHlim.norm.pow 2
    have hsub := hnorm.sub (hH.const_mul γ)
    have heq1 : ∀ k, ‖u k‖ ^ 2 - γ * ‖((u k).val : FockSpace ℌ)‖ ^ 2 = q.eval (u k).val := fun k => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    have heq2 : ‖(⟨ψ⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 - γ * ‖(ψ : FockSpace ℌ)‖ ^ 2 =
        q.eval ψ := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    simpa only [heq1, heq2] using hsub
  -- For every finite truncation `s : Finset ℕ`, pass `∑_{n ∈ s} ‖a_n(f) (u_k (n+1))‖² ≤ C² q[u_k]` to the limit.
  have hfin : ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2 ≤ C ^ 2 * q.eval ψ := by
    intro s
    have hle_k : ∀ k, ∑ n ∈ s, ‖annihilateSector n f ((u k).val.1 (n + 1))‖ ^ 2 ≤
        C ^ 2 * q.eval (u k).val := fun k => by
      have hdom_k := dGamma_domain_le_createDomain T hT0 f hf (hu_dom k)
      have hsum_k : Summable fun n : ℕ => ‖annihilateSector n f ((u k).val.1 (n + 1))‖ ^ 2 :=
        mem_createDomain_iff_summable.mp hdom_k
      have hbd_k := norm_annihilate_sq_le_dGamma T hT0 f hf ⟨(u k).val.1, hu_dom k⟩
      rw [norm_sq_eq_tsum] at hbd_k
      have hev_k := (dGamma T).form_eval_domain (dGamma_bddBelow_of_nonneg T hT0)
        ⟨(u k).val.1, hu_dom k⟩
      have hu_eq : (u k).val = ⟨(u k).val.1, hcore.le_domain (hu_dom k)⟩ := rfl
      rw [hu_eq, hev_k]
      exact (hsum_k.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hbd_k
    have ht_lhs : Tendsto (fun k => ∑ n ∈ s, ‖annihilateSector n f ((u k).val.1 (n + 1))‖ ^ 2)
        atTop (𝓝 (∑ n ∈ s, ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2)) := by
      refine tendsto_finsetSum s fun n _ => ?_
      have hcoord : Tendsto (fun k => ((u k).val.1 : FockSpace ℌ) (n + 1)) atTop (𝓝 (ψ.1 (n + 1))) :=
        ((sectorProj (n + 1)).continuous.tendsto ψ.1).comp hHlim
      exact (((annihilateSector n f).continuous.tendsto _).comp hcoord).norm.pow 2
    exact le_of_tendsto_of_tendsto ht_lhs (hqlim.const_mul (C ^ 2)) (Eventually.of_forall hle_k)
  have hsum : Summable fun n : ℕ => ‖annihilateSector n f (ψ.1 (n + 1))‖ ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  have hmem : ψ.1 ∈ createDomain f := mem_createDomain_iff_summable.mpr hsum
  refine ⟨hmem, ?_⟩
  rw [norm_sq_eq_tsum]
  exact hsum.tsum_le_of_sum_le hfin

theorem dGamma_form_domain_le_createDomain (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re) :
    ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain ≤ createDomain f :=
  fun ψ hψ => (dGamma_form_domain_le_createDomain_and_bound T hT0 f hf ⟨ψ, hψ⟩).1

theorem norm_annihilate_sq_le_dGamma_form (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain) :
    ‖annihilate f ⟨ψ.1, dGamma_form_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ^ 2 ≤
      C ^ 2 * ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval ψ :=
  (dGamma_form_domain_le_createDomain_and_bound T hT0 f hf ψ).2

theorem norm_fieldOp_sq_le_dGamma_form (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (f : ℌ) {C : ℝ}
    (hf : ∀ x : T.toPMap.domain, ‖⟪f, (x : ℌ)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re)
    (ψ : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain) :
    ‖fieldOp f ⟨ψ.1, dGamma_form_domain_le_createDomain T hT0 f hf ψ.2⟩‖ ^ 2 ≤
      4 * C ^ 2 * ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).eval ψ +
        2 * ‖f‖ ^ 2 * ‖(ψ : FockSpace ℌ)‖ ^ 2 := by
  have h1 := norm_fieldOp_sq_le_annihilate f
    ⟨ψ.1, dGamma_form_domain_le_createDomain T hT0 f hf ψ.2⟩
  have h2 := mul_le_mul_of_nonneg_left (norm_annihilate_sq_le_dGamma_form T hT0 f hf ψ)
    (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_assoc] at h2
  exact h1.trans (add_le_add h2 le_rfl)

end EnergyRelativeBounds

/-! ### Pull-Through Commutators and Exact Weyl Shift of `dΓ(T)` -/

section PullThroughAndWeylShift

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] [CompleteSpace ℌ]

omit [CompleteSpace ℌ] in
/-- Creation preserves `symCore`: if `f ∈ D` and `u ∈ symCore n D`, then
`createSector n f u ∈ symCore (n + 1) D`. -/
lemma createSector_mem_symCore (n : ℕ) {D : Submodule ℂ ℌ} {f : ℌ} (hf : f ∈ D)
    {u : SymHilbert n ℌ} (hu : u ∈ symCore n D) :
    createSector n f u ∈ symCore (n + 1) D := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, hx, rfl⟩
    rw [createSector_symTprod]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨Fin.cons f x, fun i => ?_, rfl⟩
    refine Fin.cases hf (fun j => hx j) i
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro c u₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁

omit [CompleteSpace ℌ] in
/-- Explicit action of sector annihilation on a symmetrized pure tensor:
`a_n(f) (symTprod x) = (√(n + 1))⁻¹ • ∑ j : Fin (n + 1), ⟪f, x j⟫ • symTprod (x ∘ j.succAbove)`. -/
theorem annihilateSector_symTprod (n : ℕ) (f : ℌ) (x : Fin (n + 1) → ℌ) :
    annihilateSector n f (SymHilbert.symTprod x) =
      ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) •
        ∑ j : Fin (n + 1), ⟪f, x j⟫_ℂ • SymHilbert.symTprod (fun i => x (j.succAbove i)) := by
  have hsplit : SymHilbert.splitHead n ℌ (SymHilbert.symTprod x) =
      (((n + 1 : ℕ) : ℂ)⁻¹) •
        ∑ j : Fin (n + 1),
          tmulHilbert (x j) (SymHilbert.symTprod (fun i => x (j.succAbove i))) := by
    change HilbertTensor.lTensor ℌ (SymHilbert.ofTensor n)
      (TensorPowerHilbert.splitHead n ℌ (symProj (n + 1) ℌ (TensorPowerHilbert.tprodH x))) = _
    rw [symProj_apply, map_smul, map_sum, map_smul, map_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        HilbertTensor.lTensor ℌ (SymHilbert.ofTensor n)
          (TensorPowerHilbert.splitHead n ℌ
            (permUnitary (n + 1) ℌ σ (TensorPowerHilbert.tprodH x))) =
        tmulHilbert (x (σ.symm 0)) (SymHilbert.symTprod (fun i => x (σ.symm i.succ))) := fun σ => by
      rw [permUnitary_tprodH, TensorPowerHilbert.splitHead_tprodH]
      exact HilbertTensor.lTensor_tmulHilbert (SymHilbert.ofTensor n) _ _
    simp_rw [hterm]
    let α : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun j =>
      Equiv.ofBijective (Fin.cases j j.succAbove) <| by
        refine Finite.injective_iff_bijective.mp fun a b hab => ?_
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' => exact ((Fin.succAbove_ne j b').symm hab).elim
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact (Fin.succAbove_ne j a' hab).elim
          | succ b' => exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
    let Φ_fn : Fin (n + 1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) :=
      fun p => (α p.1 * extendPerm p.2).symm
    have hΦ_inj : Function.Injective Φ_fn := by
      rintro ⟨j₁, τ₁⟩ ⟨j₂, τ₂⟩ h
      have hsym : α j₁ * extendPerm τ₁ = α j₂ * extendPerm τ₂ := Equiv.symm_bijective.injective h
      have hj : j₁ = j₂ := by
        have h0 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0) hsym
        simpa [α, extendPerm] using h0
      subst hj
      have hτ_ext : extendPerm τ₁ = extendPerm τ₂ := mul_left_cancel hsym
      have hτ : τ₁ = τ₂ := by
        apply Equiv.ext
        intro i
        have hi := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i.succ) hτ_ext
        exact Fin.succ_injective _ hi
      exact Prod.ext rfl hτ
    have hΦ_bij : Function.Bijective Φ_fn := by
      refine (Fintype.bijective_iff_injective_and_card Φ_fn).mpr ⟨hΦ_inj, ?_⟩
      simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
    let Φ : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
      Equiv.ofBijective Φ_fn hΦ_bij
    rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type]
    have hinner : ∀ (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
        tmulHilbert (x ((Φ (j, τ)).symm 0))
            (SymHilbert.symTprod (fun i => x ((Φ (j, τ)).symm i.succ))) =
          tmulHilbert (x j) (SymHilbert.symTprod (fun i => x (j.succAbove i))) := fun j τ => by
      have h0 : (Φ (j, τ)).symm 0 = j := by
        change ((α j * extendPerm τ).symm).symm 0 = j
        simp [α, extendPerm]
      have hs : (fun i : Fin n => x ((Φ (j, τ)).symm i.succ)) =
          (fun i : Fin n => x (j.succAbove i)) ∘ τ := by
        funext i
        change x (((α j * extendPerm τ).symm).symm i.succ) = x (j.succAbove (τ i))
        simp [α, extendPerm]
      rw [h0, hs, SymHilbert.symTprod_perm]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]
  rw [annihilateSector_eq_contractLeft_splitHead, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hsplit,
    map_smul, map_sum, smul_smul]
  have hcoeff : (Real.sqrt (n + 1 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ)⁻¹) =
      ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hne : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Real.sqrt (n + 1 : ℝ) : ℂ) * (Real.sqrt (n + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
    rw [← hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hcoeff]
  congr 1
  refine Finset.sum_congr rfl fun j _ => contractLeft_tmulHilbert f _ _

omit [CompleteSpace ℌ] in
/-- Annihilation preserves `symCore`: if `u ∈ symCore (n + 1) D`, then
`annihilateSector n f u ∈ symCore n D`. -/
lemma annihilateSector_mem_symCore (n : ℕ) {D : Submodule ℂ ℌ} (f : ℌ)
    {u : SymHilbert (n + 1) ℌ} (hu : u ∈ symCore (n + 1) D) :
    annihilateSector n f u ∈ symCore n D := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, hx, rfl⟩
    rw [annihilateSector_symTprod]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨fun i => x (j.succAbove i), fun i => hx _, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro c u₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁

omit [CompleteSpace ℌ] in
/-- Sector pull-through identity `[dΓ(T), a*(f)] = a*(T f)` on `symCore n D(T)`. -/
theorem commutator_dGammaSectorPre_createSector (n : ℕ) (T : ℌ →ₗ.[ℂ] ℌ) (f : T.domain)
    (u : (dGammaSectorPre n T).domain) :
    dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) u.1, createSector_mem_symCore n f.2 u.2⟩ -
        createSector n (f : ℌ) (dGammaSectorPre n T u) =
      createSector n (T f) u.1 := by
  have hu : u.1 ∈ symCore n T.domain := u.2
  refine Submodule.span_induction (p := fun v hv =>
      dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) v, createSector_mem_symCore n f.2 hv⟩ -
          createSector n (f : ℌ) (dGammaSectorPre n T ⟨v, hv⟩) =
        createSector n (T f) v) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, hx, rfl⟩
    let xd : Fin n → T.domain := fun i => ⟨x i, hx i⟩
    let fxd : Fin (n + 1) → T.domain := Fin.cons f xd
    have h1 : dGammaSectorPre (n + 1) T
        ⟨createSector n (f : ℌ) (SymHilbert.symTprod x),
          createSector_mem_symCore n f.2 (symTprod_mem_symCore xd)⟩ =
        (Real.sqrt (n + 1 : ℝ) : ℂ) •
          ∑ j : Fin (n + 1), SymHilbert.symTprod
            (Function.update (Fin.cons (f : ℌ) x) j (T (fxd j))) := by
      have heq : (⟨createSector n (f : ℌ) (SymHilbert.symTprod x),
            createSector_mem_symCore n f.2 (symTprod_mem_symCore xd)⟩ :
            (dGammaSectorPre (n + 1) T).domain) =
          (Real.sqrt (n + 1 : ℝ) : ℂ) •
            ⟨SymHilbert.symTprod (fun i => (fxd i : ℌ)),
              symTprod_mem_symCore fxd⟩ := by
        apply Subtype.ext
        change createSector n (f : ℌ) (SymHilbert.symTprod x) =
          (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.symTprod (fun i => (fxd i : ℌ))
        rw [createSector_symTprod]
        congr 2; funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [heq, LinearPMap.map_smul, dGammaSectorPre_symTprod]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Function.update_of_ne hij]; refine Fin.cases rfl (fun _ => rfl) i
    have h2 : createSector n (f : ℌ)
        (dGammaSectorPre n T ⟨SymHilbert.symTprod x, symTprod_mem_symCore xd⟩) =
        (Real.sqrt (n + 1 : ℝ) : ℂ) •
          ∑ j : Fin n, SymHilbert.symTprod
            (Fin.cons (f : ℌ) (Function.update x j (T (xd j)))) := by
      have hd := dGammaSectorPre_symTprod n T xd
      change createSector n (f : ℌ)
          (dGammaSectorPre n T ⟨SymHilbert.symTprod (fun i => (xd i : ℌ)), symTprod_mem_symCore xd⟩) = _
      rw [hd, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [createSector_symTprod]
    rw [h1, h2, Fin.sum_univ_succ, smul_add, add_sub_assoc]
    have hhead : (Real.sqrt (n + 1 : ℝ) : ℂ) •
        SymHilbert.symTprod (Function.update (Fin.cons (f : ℌ) x) 0 (T (fxd 0))) =
        createSector n (T f) (SymHilbert.symTprod x) := by
      rw [createSector_symTprod]
      congr 2; funext i
      refine Fin.cases (by simp [fxd]) (fun k => by simp [Fin.succ_ne_zero]) i
    have htail : (Real.sqrt (n + 1 : ℝ) : ℂ) •
          ∑ k : Fin n, SymHilbert.symTprod
            (Function.update (Fin.cons (f : ℌ) x) k.succ (T (fxd k.succ))) =
        (Real.sqrt (n + 1 : ℝ) : ℂ) •
          ∑ k : Fin n, SymHilbert.symTprod
            (Fin.cons (f : ℌ) (Function.update x k (T (xd k)))) := by
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; funext i
      refine Fin.cases (by simp [(Fin.succ_ne_zero k).symm]) (fun m => ?_) i
      by_cases hmk : m = k
      · subst hmk; simp [fxd]
      · simp [hmk, (Fin.succ_injective _).ne hmk]
    rw [hhead, htail, sub_self, add_zero]
  · change dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) 0, _⟩ -
        createSector n (f : ℌ) (dGammaSectorPre n T 0) = createSector n (T f) 0
    have h0 : (⟨createSector n (f : ℌ) 0, createSector_mem_symCore n f.2 (Submodule.zero_mem _)⟩ :
        (dGammaSectorPre (n + 1) T).domain) = 0 := Subtype.ext (map_zero _)
    rw [h0, LinearPMap.map_zero, LinearPMap.map_zero, map_zero, map_zero, sub_self]
  · intro v₁ v₂ hv₁ hv₂ ih₁ ih₂
    have h1 : (⟨createSector n (f : ℌ) (v₁ + v₂),
          createSector_mem_symCore n f.2 (Submodule.add_mem _ hv₁ hv₂)⟩ :
          (dGammaSectorPre (n + 1) T).domain) =
        ⟨createSector n (f : ℌ) v₁, createSector_mem_symCore n f.2 hv₁⟩ +
        ⟨createSector n (f : ℌ) v₂, createSector_mem_symCore n f.2 hv₂⟩ :=
      Subtype.ext (map_add _ _ _)
    have h2 : (⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂⟩ : (dGammaSectorPre n T).domain) =
        ⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩ := rfl
    rw [h1, h2, LinearPMap.map_add, LinearPMap.map_add, map_add, map_add]
    calc (dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) v₁, createSector_mem_symCore n f.2 hv₁⟩ +
            dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) v₂, createSector_mem_symCore n f.2 hv₂⟩) -
          (createSector n (f : ℌ) (dGammaSectorPre n T ⟨v₁, hv₁⟩) +
            createSector n (f : ℌ) (dGammaSectorPre n T ⟨v₂, hv₂⟩))
        = (dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) v₁, createSector_mem_symCore n f.2 hv₁⟩ -
            createSector n (f : ℌ) (dGammaSectorPre n T ⟨v₁, hv₁⟩)) +
          (dGammaSectorPre (n + 1) T ⟨createSector n (f : ℌ) v₂, createSector_mem_symCore n f.2 hv₂⟩ -
            createSector n (f : ℌ) (dGammaSectorPre n T ⟨v₂, hv₂⟩)) := by abel
      _ = createSector n (T f) v₁ + createSector n (T f) v₂ := by rw [ih₁, ih₂]
  · intro c v₁ hv₁ ih₁
    have h1 : (⟨createSector n (f : ℌ) (c • v₁),
          createSector_mem_symCore n f.2 (Submodule.smul_mem _ c hv₁)⟩ :
          (dGammaSectorPre (n + 1) T).domain) =
        c • ⟨createSector n (f : ℌ) v₁, createSector_mem_symCore n f.2 hv₁⟩ :=
      Subtype.ext (map_smul _ _ _)
    have h2 : (⟨c • v₁, Submodule.smul_mem _ c hv₁⟩ : (dGammaSectorPre n T).domain) =
        c • ⟨v₁, hv₁⟩ := rfl
    rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul, map_smul, map_smul, ← smul_sub, ih₁]

omit [CompleteSpace ℌ] in
/-- Sector pull-through identity `[dΓ(T), a(f)] = -a(T f)` on `symCore (n + 1) D(T)` (for
symmetric `T`). -/
theorem commutator_dGammaSectorPre_annihilateSector (n : ℕ) {T : ℌ →ₗ.[ℂ] ℌ}
    (hT : T.IsSymmetric) (f : T.domain) (u : (dGammaSectorPre (n + 1) T).domain) :
    dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) u.1, annihilateSector_mem_symCore n (f : ℌ) u.2⟩ -
        annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T u) =
      -annihilateSector n (T f) u.1 := by
  have hu : u.1 ∈ symCore (n + 1) T.domain := u.2
  refine Submodule.span_induction (p := fun v hv =>
      dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) v, annihilateSector_mem_symCore n (f : ℌ) hv⟩ -
          annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T ⟨v, hv⟩) =
        -annihilateSector n (T f) v) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, hx, rfl⟩
    let xd : Fin (n + 1) → T.domain := fun i => ⟨x i, hx i⟩
    have h1 : dGammaSectorPre n T
        ⟨annihilateSector n (f : ℌ) (SymHilbert.symTprod x),
          annihilateSector_mem_symCore n (f : ℌ) (symTprod_mem_symCore xd)⟩ =
        ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) •
          ∑ j : Fin (n + 1), ⟪(f : ℌ), x j⟫_ℂ •
            ∑ i : Fin n, SymHilbert.symTprod
              (Function.update (fun k => x (j.succAbove k)) i (T (xd (j.succAbove i)))) := by
      have heq : (⟨annihilateSector n (f : ℌ) (SymHilbert.symTprod x),
            annihilateSector_mem_symCore n (f : ℌ) (symTprod_mem_symCore xd)⟩ :
            (dGammaSectorPre n T).domain) =
          ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) •
            ∑ j : Fin (n + 1), ⟪(f : ℌ), x j⟫_ℂ •
              (⟨SymHilbert.symTprod (fun k => (xd (j.succAbove k) : ℌ)),
                symTprod_mem_symCore (fun k => xd (j.succAbove k))⟩ :
                (dGammaSectorPre n T).domain) := by
        apply Subtype.ext
        simpa only [Submodule.coe_smul, Submodule.coe_sum] using
          annihilateSector_symTprod n (f : ℌ) x
      rw [heq, LinearPMap.map_smul]
      congr 1
      change (dGammaSectorPre n T).toFun (∑ j : Fin (n + 1), _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (dGammaSectorPre n T) (⟪(f : ℌ), x j⟫_ℂ • _) = _
      rw [LinearPMap.map_smul]
      congr 1
      exact dGammaSectorPre_symTprod n T (fun k => xd (j.succAbove k))
    have h2 : annihilateSector n (f : ℌ)
        (dGammaSectorPre (n + 1) T ⟨SymHilbert.symTprod x, symTprod_mem_symCore xd⟩) =
        ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) •
          ∑ l : Fin (n + 1), ∑ j : Fin (n + 1),
            ⟪(f : ℌ), Function.update x l (T (xd l)) j⟫_ℂ •
              SymHilbert.symTprod (fun k => Function.update x l (T (xd l)) (j.succAbove k)) := by
      have hd := dGammaSectorPre_symTprod (n + 1) T xd
      change annihilateSector n (f : ℌ)
          (dGammaSectorPre (n + 1) T ⟨SymHilbert.symTprod (fun i => (xd i : ℌ)), symTprod_mem_symCore xd⟩) = _
      rw [hd, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact annihilateSector_symTprod n (f : ℌ) (Function.update x l (T (xd l)))
    rw [h1, h2, ← smul_sub]
    have hsplit : ∑ l : Fin (n + 1), ∑ j : Fin (n + 1),
          ⟪(f : ℌ), Function.update x l (T (xd l)) j⟫_ℂ •
            SymHilbert.symTprod (fun k => Function.update x l (T (xd l)) (j.succAbove k)) =
        (∑ j : Fin (n + 1), ⟪T f, x j⟫_ℂ • SymHilbert.symTprod (fun k => x (j.succAbove k))) +
        (∑ j : Fin (n + 1), ⟪(f : ℌ), x j⟫_ℂ •
          ∑ i : Fin n, SymHilbert.symTprod
            (Function.update (fun k => x (j.succAbove k)) i (T (xd (j.succAbove i))))) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succAbove _ j, Function.update_self]
      congr 1
      · have hsym_j : ⟪(f : ℌ), T (xd j)⟫_ℂ = ⟪T f, x j⟫_ℂ := (hT f (xd j)).symm
        rw [hsym_j]
        congr 2; funext k
        rw [Function.update_of_ne (Fin.succAbove_ne j k)]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Function.update_of_ne (Fin.succAbove_ne j i).symm]
        congr 2; funext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, (Fin.succAbove_right_injective.ne hki)]
    rw [hsplit]
    have hcancel : ∀ a b : SymHilbert n ℌ, a - (b + a) = -b := fun a b => by abel
    rw [hcancel, smul_neg, ← annihilateSector_symTprod]
  · change dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) 0, _⟩ -
        annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T 0) = -annihilateSector n (T f) 0
    have h0 : (⟨annihilateSector n (f : ℌ) 0,
        annihilateSector_mem_symCore n (f : ℌ) (Submodule.zero_mem _)⟩ :
        (dGammaSectorPre n T).domain) = 0 := Subtype.ext (map_zero _)
    rw [h0, LinearPMap.map_zero, LinearPMap.map_zero, map_zero, map_zero, sub_self, neg_zero]
  · intro v₁ v₂ hv₁ hv₂ ih₁ ih₂
    have h1 : (⟨annihilateSector n (f : ℌ) (v₁ + v₂),
          annihilateSector_mem_symCore n (f : ℌ) (Submodule.add_mem _ hv₁ hv₂)⟩ :
          (dGammaSectorPre n T).domain) =
        ⟨annihilateSector n (f : ℌ) v₁, annihilateSector_mem_symCore n (f : ℌ) hv₁⟩ +
        ⟨annihilateSector n (f : ℌ) v₂, annihilateSector_mem_symCore n (f : ℌ) hv₂⟩ :=
      Subtype.ext (map_add _ _ _)
    have h2 : (⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂⟩ : (dGammaSectorPre (n + 1) T).domain) =
        ⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩ := rfl
    rw [h1, h2, LinearPMap.map_add, LinearPMap.map_add, map_add, map_add, neg_add]
    calc (dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) v₁, annihilateSector_mem_symCore n (f : ℌ) hv₁⟩ +
            dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) v₂, annihilateSector_mem_symCore n (f : ℌ) hv₂⟩) -
          (annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T ⟨v₁, hv₁⟩) +
            annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T ⟨v₂, hv₂⟩))
        = (dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) v₁, annihilateSector_mem_symCore n (f : ℌ) hv₁⟩ -
            annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T ⟨v₁, hv₁⟩)) +
          (dGammaSectorPre n T ⟨annihilateSector n (f : ℌ) v₂, annihilateSector_mem_symCore n (f : ℌ) hv₂⟩ -
            annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T ⟨v₂, hv₂⟩)) := by abel
      _ = -annihilateSector n (T f) v₁ + -annihilateSector n (T f) v₂ := by rw [ih₁, ih₂]
  · intro c v₁ hv₁ ih₁
    have h1 : (⟨annihilateSector n (f : ℌ) (c • v₁),
          annihilateSector_mem_symCore n (f : ℌ) (Submodule.smul_mem _ c hv₁)⟩ :
          (dGammaSectorPre n T).domain) =
        c • ⟨annihilateSector n (f : ℌ) v₁, annihilateSector_mem_symCore n (f : ℌ) hv₁⟩ :=
      Subtype.ext (map_smul _ _ _)
    have h2 : (⟨c • v₁, Submodule.smul_mem _ c hv₁⟩ : (dGammaSectorPre (n + 1) T).domain) =
        c • ⟨v₁, hv₁⟩ := rfl
    rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul, map_smul, map_smul, ← smul_sub, ih₁,
      smul_neg]

omit [CompleteSpace ℌ] in
/-- `create f` preserves `finiteParticleCore D` when `f ∈ D`. -/
lemma create_mem_finiteParticleCore {D : Submodule ℂ ℌ} {f : ℌ} (hf : f ∈ D)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticleCore D) :
    create f ⟨ψ, finiteParticle_le_createDomain f (finiteParticleCore_le_finiteParticle D hψ)⟩ ∈
      finiteParticleCore D := by
  have hfin : create f ⟨ψ, finiteParticle_le_createDomain f
      (finiteParticleCore_le_finiteParticle D hψ)⟩ ∈ finiteParticle ℌ :=
    create_mem_finiteParticle f (finiteParticleCore_le_finiteParticle D hψ)
  rw [mem_finiteParticleCore_iff]
  refine ⟨hfin, fun n => ?_⟩
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ k =>
    change createSector k f (ψ k) ∈ symCore (k + 1) D
    exact createSector_mem_symCore k hf (mem_finiteParticleCore_coord hψ k)

omit [CompleteSpace ℌ] in
/-- `annihilate f` preserves `finiteParticleCore D` for any `f : ℌ`. -/
lemma annihilate_mem_finiteParticleCore {D : Submodule ℂ ℌ} (f : ℌ)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticleCore D) :
    annihilate f ⟨ψ, finiteParticle_le_createDomain f (finiteParticleCore_le_finiteParticle D hψ)⟩ ∈
      finiteParticleCore D := by
  have hfin : annihilate f ⟨ψ, finiteParticle_le_createDomain f
      (finiteParticleCore_le_finiteParticle D hψ)⟩ ∈ finiteParticle ℌ :=
    annihilate_mem_finiteParticle f (finiteParticleCore_le_finiteParticle D hψ)
  rw [mem_finiteParticleCore_iff]
  refine ⟨hfin, fun n => ?_⟩
  change annihilateSector n f (ψ (n + 1)) ∈ symCore n D
  exact annihilateSector_mem_symCore n f (mem_finiteParticleCore_coord hψ (n + 1))

/-- Full pull-through commutator `[dΓ(T), a*(f)] = a*(T f)` on `finiteParticleCore D(T)`. -/
theorem commutator_dGamma_create_finiteParticleCore (T : SelfAdjointOperator ℌ)
    (f : T.toPMap.domain) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticleCore T.toPMap.domain) :
    let hψ_c : ψ ∈ createDomain (f : ℌ) :=
      finiteParticle_le_createDomain (f : ℌ) (finiteParticleCore_le_finiteParticle _ hψ)
    let hψ_Tc : ψ ∈ createDomain (T.toPMap f) :=
      finiteParticle_le_createDomain (T.toPMap f) (finiteParticleCore_le_finiteParticle _ hψ)
    let hψ_dG : ψ ∈ (dGamma T).toPMap.domain := finiteParticleCore_le_dGamma_domain T hψ
    let h_cψ_dG : create (f : ℌ) ⟨ψ, hψ_c⟩ ∈ (dGamma T).toPMap.domain :=
      finiteParticleCore_le_dGamma_domain T (create_mem_finiteParticleCore f.2 hψ)
    let h_dGψ_c : (dGamma T).toPMap ⟨ψ, hψ_dG⟩ ∈ createDomain (f : ℌ) := by
      refine finiteParticle_le_createDomain (f : ℌ) ?_
      rw [mem_finiteParticle_iff_exists_bound]
      obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp
        (finiteParticleCore_le_finiteParticle _ hψ)
      refine ⟨N, fun n hn => ?_⟩
      rw [dGamma_apply]
      have h0 : (⟨ψ n, hψ_dG.1 n⟩ : (dGammaSector n T).toPMap.domain) = 0 := Subtype.ext (hN n hn)
      rw [h0, LinearPMap.map_zero]
    (dGamma T).toPMap ⟨create (f : ℌ) ⟨ψ, hψ_c⟩, h_cψ_dG⟩ -
        create (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ =
      create (T.toPMap f) ⟨ψ, hψ_Tc⟩ := by
  intro hψ_c hψ_Tc hψ_dG h_cψ_dG h_dGψ_c
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_sub, Pi.sub_apply]
  cases n with
  | zero =>
    change (dGammaSector 0 T).toPMap ⟨0, h_cψ_dG.1 0⟩ - (0 : SymHilbert 0 ℌ) = 0
    have h0 : (⟨0, h_cψ_dG.1 0⟩ : (dGammaSector 0 T).toPMap.domain) = 0 := rfl
    rw [h0, LinearPMap.map_zero, sub_self]
  | succ k =>
    have hψk : ψ k ∈ symCore k T.toPMap.domain := mem_finiteParticleCore_coord hψ k
    have h1 : ((dGamma T).toPMap ⟨create (f : ℌ) ⟨ψ, hψ_c⟩, h_cψ_dG⟩) (k + 1) =
        dGammaSectorPre (k + 1) T.toPMap
          ⟨createSector k (f : ℌ) (ψ k), createSector_mem_symCore k f.2 hψk⟩ := by
      rw [dGamma_apply]
      exact ((dGammaSectorPre_le_dGammaSector (k + 1) T).2 rfl).symm
    have h2 : (create (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩) (k + 1) =
        createSector k (f : ℌ) (dGammaSectorPre k T.toPMap ⟨ψ k, hψk⟩) := by
      change createSector k (f : ℌ) (((dGamma T).toPMap ⟨ψ, hψ_dG⟩) k) = _
      rw [dGamma_apply]
      congr 1
      exact ((dGammaSectorPre_le_dGammaSector k T).2 rfl).symm
    rw [h1, h2]
    exact commutator_dGammaSectorPre_createSector k T.toPMap f ⟨ψ k, hψk⟩

/-- Full pull-through commutator `[dΓ(T), a(f)] = -a(T f)` on `finiteParticleCore D(T)`. -/
theorem commutator_dGamma_annihilate_finiteParticleCore (T : SelfAdjointOperator ℌ)
    (f : T.toPMap.domain) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticleCore T.toPMap.domain) :
    let hψ_c : ψ ∈ createDomain (f : ℌ) :=
      finiteParticle_le_createDomain (f : ℌ) (finiteParticleCore_le_finiteParticle _ hψ)
    let hψ_Tc : ψ ∈ createDomain (T.toPMap f) :=
      finiteParticle_le_createDomain (T.toPMap f) (finiteParticleCore_le_finiteParticle _ hψ)
    let hψ_dG : ψ ∈ (dGamma T).toPMap.domain := finiteParticleCore_le_dGamma_domain T hψ
    let h_aψ_dG : annihilate (f : ℌ) ⟨ψ, hψ_c⟩ ∈ (dGamma T).toPMap.domain :=
      finiteParticleCore_le_dGamma_domain T (annihilate_mem_finiteParticleCore (f : ℌ) hψ)
    let h_dGψ_c : (dGamma T).toPMap ⟨ψ, hψ_dG⟩ ∈ createDomain (f : ℌ) := by
      refine finiteParticle_le_createDomain (f : ℌ) ?_
      rw [mem_finiteParticle_iff_exists_bound]
      obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp
        (finiteParticleCore_le_finiteParticle _ hψ)
      refine ⟨N, fun n hn => ?_⟩
      rw [dGamma_apply]
      have h0 : (⟨ψ n, hψ_dG.1 n⟩ : (dGammaSector n T).toPMap.domain) = 0 := Subtype.ext (hN n hn)
      rw [h0, LinearPMap.map_zero]
    (dGamma T).toPMap ⟨annihilate (f : ℌ) ⟨ψ, hψ_c⟩, h_aψ_dG⟩ -
        annihilate (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩ =
      -annihilate (T.toPMap f) ⟨ψ, hψ_Tc⟩ := by
  intro hψ_c hψ_Tc hψ_dG h_aψ_dG h_dGψ_c
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply]
  have hψk : ψ (n + 1) ∈ symCore (n + 1) T.toPMap.domain := mem_finiteParticleCore_coord hψ (n + 1)
  have h1 : ((dGamma T).toPMap ⟨annihilate (f : ℌ) ⟨ψ, hψ_c⟩, h_aψ_dG⟩) n =
      dGammaSectorPre n T.toPMap
        ⟨annihilateSector n (f : ℌ) (ψ (n + 1)), annihilateSector_mem_symCore n (f : ℌ) hψk⟩ := by
    rw [dGamma_apply]
    exact ((dGammaSectorPre_le_dGammaSector n T).2 rfl).symm
  have h2 : (annihilate (f : ℌ) ⟨(dGamma T).toPMap ⟨ψ, hψ_dG⟩, h_dGψ_c⟩) n =
      annihilateSector n (f : ℌ) (dGammaSectorPre (n + 1) T.toPMap ⟨ψ (n + 1), hψk⟩) := by
    change annihilateSector n (f : ℌ) (((dGamma T).toPMap ⟨ψ, hψ_dG⟩) (n + 1)) = _
    rw [dGamma_apply]
    congr 1
    exact ((dGammaSectorPre_le_dGammaSector (n + 1) T).2 rfl).symm
  rw [h1, h2]
  exact commutator_dGammaSectorPre_annihilateSector n T.isSymmetric f ⟨ψ (n + 1), hψk⟩

/-- Exact Weyl shift of `dΓ(T)` on exponential vectors `expVec h` (`g, h ∈ D(T)`):
`dΓ(T) (W(g) Exp(h)) = W(g) (dΓ(T) Exp(h) + Φ(T g) Exp(h) + ⟪g, T g⟫ • Exp(h))`. -/
theorem dGamma_weylOp_expVec (T : SelfAdjointOperator ℌ) (g h : T.toPMap.domain) :
    ∃ hmem : weylOp (g : ℌ) (expVec (h : ℌ)) ∈ (dGamma T).toPMap.domain,
      (dGamma T).toPMap ⟨weylOp (g : ℌ) (expVec (h : ℌ)), hmem⟩ =
        weylOp (g : ℌ)
          ((dGamma T).toPMap ⟨expVec (h : ℌ), expVec_mem_dGamma T h⟩ +
            fieldOp (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ +
            ⟪(g : ℌ), T.toPMap g⟫_ℂ • expVec (h : ℌ)) := by
  let c : ℂ := Complex.exp (-((‖(g : ℌ)‖ : ℂ) ^ 2 / 2) - ⟪(g : ℌ), (h : ℌ)⟫_ℂ)
  have hweyl : weylOp (g : ℌ) (expVec (h : ℌ)) = c • expVec ((h + g : T.toPMap.domain) : ℌ) :=
    weylOp_apply_expVec (g : ℌ) (h : ℌ)
  have hmem : weylOp (g : ℌ) (expVec (h : ℌ)) ∈ (dGamma T).toPMap.domain := by
    rw [hweyl]
    exact Submodule.smul_mem _ c (expVec_mem_dGamma T (h + g))
  refine ⟨hmem, ?_⟩
  have hsub : (⟨weylOp (g : ℌ) (expVec (h : ℌ)), hmem⟩ : (dGamma T).toPMap.domain) =
      c • ⟨expVec ((h + g : T.toPMap.domain) : ℌ), expVec_mem_dGamma T (h + g)⟩ :=
    Subtype.ext hweyl
  rw [hsub, LinearPMap.map_smul, dGamma_expVec, LinearPMap.map_add]
  -- Split `a*(T h + T g) (c • Exp(h+g)) = a*(T h) (W(g) Exp(h)) + a*(T g) (W(g) Exp(h))`.
  have hsplit : c • create (T.toPMap h + T.toPMap g)
        ⟨expVec ((h + g : T.toPMap.domain) : ℌ), expVec_mem_createDomain _ _⟩ =
      create (T.toPMap h)
          ⟨weylOp (g : ℌ) (expVec (h : ℌ)), weylOp_mem_createDomain (g : ℌ) _ (expVec_mem_createDomain _ _)⟩ +
        create (T.toPMap g)
          ⟨weylOp (g : ℌ) (expVec (h : ℌ)), weylOp_mem_createDomain (g : ℌ) _ (expVec_mem_createDomain _ _)⟩ := by
    refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply]
    cases n with
    | zero =>
      change c • (0 : SymHilbert 0 ℌ) = 0 + 0
      simp
    | succ k =>
      change c • createSector k (T.toPMap h + T.toPMap g) (expVec ((h + g : T.toPMap.domain) : ℌ) k) =
        createSector k (T.toPMap h) (weylOp (g : ℌ) (expVec (h : ℌ)) k) +
          createSector k (T.toPMap g) (weylOp (g : ℌ) (expVec (h : ℌ)) k)
      rw [hweyl, lp.coeFn_smul, Pi.smul_apply, createSector_add, add_apply,
        smul_add, map_smul, map_smul]
  rw [hsplit, create_weylOp (g : ℌ) (T.toPMap h) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩,
    create_weylOp (g : ℌ) (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩,
    ← map_add]
  congr 1
  rw [dGamma_expVec T h]
  have hf_eq : fieldOp (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ =
      create (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ +
        annihilate (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ :=
    fieldOp_apply (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩
  rw [hf_eq]
  have hann : annihilate (T.toPMap g) ⟨expVec (h : ℌ), expVec_mem_createDomain _ _⟩ =
      ⟪(g : ℌ), T.toPMap h⟫_ℂ • expVec (h : ℌ) := by
    rw [annihilate_expVec, T.isSymmetric g h]
  rw [hann]
  exact (fun a b c d : FockSpace ℌ => by abel : ∀ a b c d : FockSpace ℌ, (a + b) + (c + d) = a + (c + b) + d) _ _ _ _

/-- Exact Weyl shift of `dΓ(T)` on the full operator domain `D(dΓ(T))` for nonnegative `T ≥ 0`
and ANY `g ∈ D(T)`:
`W(g) ψ ∈ D(dΓ(T))` and `dΓ(T) (W(g) ψ) = W(g) (dΓ(T) ψ + Φ(T g) ψ + ⟪g, T g⟫ • ψ)`. -/
theorem weylOp_mem_dGamma_domain_and_apply (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (g : T.toPMap.domain)
    (ψ : (dGamma T).toPMap.domain) :
    let hTg_bd : ∀ x : T.toPMap.domain,
        ‖⟪T.toPMap g, (x : ℌ)⟫_ℂ‖ ^ 2 ≤
          (Real.sqrt (⟪(g : ℌ), T.toPMap g⟫_ℂ).re) ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re := fun x => by
      have hgg : 0 ≤ (⟪(g : ℌ), T.toPMap g⟫_ℂ).re := by
        have h := hT0.2 g; rwa [zero_mul] at h
      rw [Real.sq_sqrt hgg]
      exact inner_sq_le_of_isSemiboundedBelow_zero hT0 g x
    ∃ hmem : weylOp (g : ℌ) ψ.1 ∈ (dGamma T).toPMap.domain,
      (dGamma T).toPMap ⟨weylOp (g : ℌ) ψ.1, hmem⟩ =
        weylOp (g : ℌ)
          ((dGamma T).toPMap ψ +
            fieldOp (T.toPMap g) ⟨ψ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩ +
            ⟪(g : ℌ), T.toPMap g⟫_ℂ • ψ.1) := by
  intro hTg_bd
  have hgg : 0 ≤ (⟪(g : ℌ), T.toPMap g⟫_ℂ).re := by
    have h := hT0.2 g; rwa [zero_mul] at h
  let C : ℝ := Real.sqrt (⟪(g : ℌ), T.toPMap g⟫_ℂ).re
  let E : Submodule ℂ (FockSpace ℌ) :=
    Submodule.span ℂ {φ : FockSpace ℌ | ∃ h : T.toPMap.domain, φ = expVec (h : ℌ)}
  have hE_le : E ≤ (dGamma T).toPMap.domain := (dGamma_hasCore_expVec T).le_domain
  -- First establish the identity on all `φ ∈ E` by `Submodule.span_induction`.
  have hspan : ∀ (φ : FockSpace ℌ) (hφ : φ ∈ E),
      ∃ hmem : weylOp (g : ℌ) φ ∈ (dGamma T).toPMap.domain,
        (dGamma T).toPMap ⟨weylOp (g : ℌ) φ, hmem⟩ =
          weylOp (g : ℌ)
            ((dGamma T).toPMap ⟨φ, hE_le hφ⟩ +
              fieldOp (T.toPMap g) ⟨φ, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le hφ)⟩ +
              ⟪(g : ℌ), T.toPMap g⟫_ℂ • φ) := by
    intro φ hφ
    refine Submodule.span_induction (p := fun φ hφ =>
        ∃ hmem : weylOp (g : ℌ) φ ∈ (dGamma T).toPMap.domain,
          (dGamma T).toPMap ⟨weylOp (g : ℌ) φ, hmem⟩ =
            weylOp (g : ℌ)
              ((dGamma T).toPMap ⟨φ, hE_le hφ⟩ +
                fieldOp (T.toPMap g) ⟨φ, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le hφ)⟩ +
                ⟪(g : ℌ), T.toPMap g⟫_ℂ • φ)) ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨h, rfl⟩
      exact dGamma_weylOp_expVec T g h
    · refine ⟨by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
      have h0a : (⟨weylOp (g : ℌ) 0, by rw [map_zero]; exact Submodule.zero_mem _⟩ :
          (dGamma T).toPMap.domain) = 0 := Subtype.ext (map_zero _)
      have h0b : (⟨0, hE_le (Submodule.zero_mem E)⟩ : (dGamma T).toPMap.domain) = 0 := rfl
      have h0c : (⟨0, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd
          (hE_le (Submodule.zero_mem E))⟩ : (fieldOp (T.toPMap g)).domain) = 0 := rfl
      rw [h0a, h0b, h0c, LinearPMap.map_zero, LinearPMap.map_zero, smul_zero, add_zero, add_zero,
        map_zero]
    · intro φ₁ φ₂ hφ₁ hφ₂ ⟨hm₁, heq₁⟩ ⟨hm₂, heq₂⟩
      have hm : weylOp (g : ℌ) (φ₁ + φ₂) ∈ (dGamma T).toPMap.domain := by
        rw [map_add]; exact Submodule.add_mem _ hm₁ hm₂
      refine ⟨hm, ?_⟩
      have ha1 : (⟨weylOp (g : ℌ) (φ₁ + φ₂), hm⟩ : (dGamma T).toPMap.domain) =
          ⟨weylOp (g : ℌ) φ₁, hm₁⟩ + ⟨weylOp (g : ℌ) φ₂, hm₂⟩ := Subtype.ext (map_add _ _ _)
      have ha2 : (⟨φ₁ + φ₂, hE_le (Submodule.add_mem _ hφ₁ hφ₂)⟩ : (dGamma T).toPMap.domain) =
          ⟨φ₁, hE_le hφ₁⟩ + ⟨φ₂, hE_le hφ₂⟩ := rfl
      have ha3 : (⟨φ₁ + φ₂, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd
            (hE_le (Submodule.add_mem _ hφ₁ hφ₂))⟩ : (fieldOp (T.toPMap g)).domain) =
          ⟨φ₁, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le hφ₁)⟩ +
          ⟨φ₂, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le hφ₂)⟩ := rfl
      rw [ha1, ha2, ha3, LinearPMap.map_add, LinearPMap.map_add, LinearPMap.map_add,
        heq₁, heq₂, ← map_add, smul_add]
      congr 1; abel
    · intro c φ₁ hφ₁ ⟨hm₁, heq₁⟩
      have hm : weylOp (g : ℌ) (c • φ₁) ∈ (dGamma T).toPMap.domain := by
        rw [map_smul]; exact Submodule.smul_mem _ c hm₁
      refine ⟨hm, ?_⟩
      have hs1 : (⟨weylOp (g : ℌ) (c • φ₁), hm⟩ : (dGamma T).toPMap.domain) =
          c • ⟨weylOp (g : ℌ) φ₁, hm₁⟩ := Subtype.ext (map_smul _ _ _)
      have hs2 : (⟨c • φ₁, hE_le (Submodule.smul_mem _ c hφ₁)⟩ : (dGamma T).toPMap.domain) =
          c • ⟨φ₁, hE_le hφ₁⟩ := rfl
      have hs3 : (⟨c • φ₁, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd
            (hE_le (Submodule.smul_mem _ c hφ₁))⟩ : (fieldOp (T.toPMap g)).domain) =
          c • ⟨φ₁, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le hφ₁)⟩ := rfl
      rw [hs1, hs2, hs3, LinearPMap.map_smul, LinearPMap.map_smul, LinearPMap.map_smul,
        heq₁, ← map_smul, smul_add, smul_add, smul_comm c]
  -- Close from the core `E` to all `ψ ∈ D(dΓ(T))` using closedness of `dΓ(T)` and `norm_fieldOp_sq_le_dGamma`.
  have hcore_eq := LinearPMap.hasCore_def (dGamma_hasCore_expVec T)
  have hcl_S : ((dGamma T).toPMap.domRestrict E).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr
      ⟨(dGamma T).toPMap, (dGamma T).isClosed, LinearPMap.domRestrict_le⟩
  have hgraph : (ψ.1, (dGamma T).toPMap ψ) ∈
      ((dGamma T).toPMap.domRestrict E).graph.topologicalClosure := by
    rw [hcl_S.graph_closure_eq_closure_graph, hcore_eq]
    exact (dGamma T).toPMap.mem_graph ψ
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hgraph
  have hseq_E : ∀ k, (seq k).1 ∈ E := fun k => by
    have hmk : seq k ∈ ((dGamma T).toPMap.domRestrict E).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, _⟩ := hmk
    exact hw1 ▸ w.2.1
  have hseq_val : ∀ k, (seq k).2 = (dGamma T).toPMap ⟨(seq k).1, hE_le (hseq_E k)⟩ := fun k => by
    have hmk : seq k ∈ ((dGamma T).toPMap.domRestrict E).graph := hseq_mem k
    rw [LinearPMap.mem_graph_iff] at hmk
    obtain ⟨w, hw1, hw2⟩ := hmk
    have hw_eq : (⟨(seq k).1, hE_le (hseq_E k)⟩ : (dGamma T).toPMap.domain) = ⟨w.1, w.2.2⟩ :=
      Subtype.ext hw1.symm
    rw [← hw2, hw_eq]; rfl
  have ht1 : Tendsto (fun k => (seq k).1) atTop (𝓝 ψ.1) :=
    (continuous_fst.tendsto _).comp hseq_tend
  have ht2 : Tendsto (fun k => (seq k).2) atTop (𝓝 ((dGamma T).toPMap ψ)) :=
    (continuous_snd.tendsto _).comp hseq_tend
  -- Show `fieldOp (T g) (seq k).1 → fieldOp (T g) ψ.1` via `norm_fieldOp_sq_le_dGamma`.
  have ht_field : Tendsto (fun k =>
        fieldOp (T.toPMap g) ⟨(seq k).1,
          dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le (hseq_E k))⟩)
      atTop (𝓝 (fieldOp (T.toPMap g)
        ⟨ψ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun k =>
        4 * C ^ 2 * (‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (dGamma T).toPMap ψ‖) +
          2 * ‖T.toPMap g‖ ^ 2 * ‖(seq k).1 - ψ.1‖ ^ 2) atTop (𝓝 0) := by
      have h10 : Tendsto (fun k => ‖(seq k).1 - ψ.1‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ht1
      have h20 : Tendsto (fun k => ‖(seq k).2 - (dGamma T).toPMap ψ‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ht2
      have ha := (h10.mul h20).const_mul (4 * C ^ 2)
      have hb := (h10.pow 2).const_mul (2 * ‖T.toPMap g‖ ^ 2)
      simpa using ha.add hb
    have hsq_le : ∀ k,
        ‖fieldOp (T.toPMap g) ⟨(seq k).1,
            dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le (hseq_E k))⟩ -
          fieldOp (T.toPMap g) ⟨ψ.1,
            dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩‖ ^ 2 ≤
        4 * C ^ 2 * (‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (dGamma T).toPMap ψ‖) +
          2 * ‖T.toPMap g‖ ^ 2 * ‖(seq k).1 - ψ.1‖ ^ 2 := fun k => by
      let δ : (dGamma T).toPMap.domain := ⟨(seq k).1, hE_le (hseq_E k)⟩ - ψ
      have hdiff_eq : fieldOp (T.toPMap g) ⟨(seq k).1,
              dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le (hseq_E k))⟩ -
            fieldOp (T.toPMap g) ⟨ψ.1,
              dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩ =
          fieldOp (T.toPMap g) ⟨δ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd δ.2⟩ := by
        rw [← LinearPMap.map_sub]; rfl
      rw [hdiff_eq]
      refine (norm_fieldOp_sq_le_dGamma T hT0 (T.toPMap g) hTg_bd δ).trans ?_
      have hδ1 : (δ : FockSpace ℌ) = (seq k).1 - ψ.1 := rfl
      have hδ2 : (dGamma T).toPMap δ = (seq k).2 - (dGamma T).toPMap ψ := by
        change (dGamma T).toPMap (⟨(seq k).1, hE_le (hseq_E k)⟩ - ψ) = _
        rw [LinearPMap.map_sub, ← hseq_val k]
      have hre_le : (⟪(δ : FockSpace ℌ), (dGamma T).toPMap δ⟫_ℂ).re ≤
          ‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (dGamma T).toPMap ψ‖ := by
        calc (⟪(δ : FockSpace ℌ), (dGamma T).toPMap δ⟫_ℂ).re
            ≤ ‖(δ : FockSpace ℌ)‖ * ‖(dGamma T).toPMap δ‖ :=
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ = ‖(seq k).1 - ψ.1‖ * ‖(seq k).2 - (dGamma T).toPMap ψ‖ := by rw [hδ1, hδ2]
      rw [hδ1] at hre_le ⊢
      gcongr
    have hnorm_sq_0 : Tendsto (fun k =>
        ‖fieldOp (T.toPMap g) ⟨(seq k).1,
            dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le (hseq_E k))⟩ -
          fieldOp (T.toPMap g) ⟨ψ.1,
            dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_le hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq_0.sqrt
  -- Pass the graph sequence `(W(g) (seq k).1, dΓ(T) (W(g) (seq k).1))` through closedness of `dΓ(T)`.
  let target : FockSpace ℌ :=
    weylOp (g : ℌ)
      ((dGamma T).toPMap ψ +
        fieldOp (T.toPMap g) ⟨ψ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩ +
        ⟪(g : ℌ), T.toPMap g⟫_ℂ • ψ.1)
  have ht_lhs : Tendsto (fun k => weylOp (g : ℌ) (seq k).1) atTop (𝓝 (weylOp (g : ℌ) ψ.1)) :=
    ((weylOp (g : ℌ)).continuous.tendsto ψ.1).comp ht1
  have ht_rhs : Tendsto (fun k =>
      (dGamma T).toPMap ⟨weylOp (g : ℌ) (seq k).1, (hspan (seq k).1 (hseq_E k)).1⟩)
      atTop (𝓝 target) := by
    have heq_k : ∀ k,
        (dGamma T).toPMap ⟨weylOp (g : ℌ) (seq k).1, (hspan (seq k).1 (hseq_E k)).1⟩ =
          weylOp (g : ℌ)
            ((seq k).2 +
              fieldOp (T.toPMap g) ⟨(seq k).1,
                dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (hE_le (hseq_E k))⟩ +
              ⟪(g : ℌ), T.toPMap g⟫_ℂ • (seq k).1) := fun k => by
      rw [(hspan (seq k).1 (hseq_E k)).2, hseq_val k]
    simp_rw [heq_k]
    exact ((weylOp (g : ℌ)).continuous.tendsto _).comp
      ((ht2.add ht_field).add (tendsto_const_nhds.smul ht1))
  have hmem_graph : (weylOp (g : ℌ) ψ.1, target) ∈ (dGamma T).toPMap.graph :=
    (dGamma T).isClosed.mem_of_tendsto (ht_lhs.prodMk_nhds ht_rhs)
      (Eventually.of_forall fun k =>
        (dGamma T).toPMap.mem_graph ⟨weylOp (g : ℌ) (seq k).1, (hspan (seq k).1 (hseq_E k)).1⟩)
  rw [LinearPMap.mem_graph_iff] at hmem_graph
  obtain ⟨w, hw1, hw2⟩ := hmem_graph
  have hw1' : w.1 = weylOp (g : ℌ) ψ.1 := hw1
  refine ⟨hw1' ▸ w.2, ?_⟩
  have hweq : (⟨weylOp (g : ℌ) ψ.1, hw1' ▸ w.2⟩ : (dGamma T).toPMap.domain) = w :=
    Subtype.ext hw1'.symm
  rw [hweq, hw2]

theorem weylOp_mem_dGamma_domain (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (g : T.toPMap.domain)
    {ψ : FockSpace ℌ} (hψ : ψ ∈ (dGamma T).toPMap.domain) :
    weylOp (g : ℌ) ψ ∈ (dGamma T).toPMap.domain :=
  (weylOp_mem_dGamma_domain_and_apply T hT0 g ⟨ψ, hψ⟩).1

theorem dGamma_weylOp (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (g : T.toPMap.domain)
    (ψ : (dGamma T).toPMap.domain) :
    let hTg_bd : ∀ x : T.toPMap.domain,
        ‖⟪T.toPMap g, (x : ℌ)⟫_ℂ‖ ^ 2 ≤
          (Real.sqrt (⟪(g : ℌ), T.toPMap g⟫_ℂ).re) ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re := fun x => by
      have hgg : 0 ≤ (⟪(g : ℌ), T.toPMap g⟫_ℂ).re := by
        have h := hT0.2 g; rwa [zero_mul] at h
      rw [Real.sq_sqrt hgg]
      exact inner_sq_le_of_isSemiboundedBelow_zero hT0 g x
    (dGamma T).toPMap ⟨weylOp (g : ℌ) ψ.1, weylOp_mem_dGamma_domain T hT0 g ψ.2⟩ =
      weylOp (g : ℌ)
        ((dGamma T).toPMap ψ +
          fieldOp (T.toPMap g) ⟨ψ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩ +
          ⟪(g : ℌ), T.toPMap g⟫_ℂ • ψ.1) :=
  (weylOp_mem_dGamma_domain_and_apply T hT0 g ψ).2

/-- Exact Weyl shift of the quadratic form of `dΓ(T)` on its full form domain `Q(dΓ(T))`:
`q_{dΓ(T)}[W(g) ψ] = q_{dΓ(T)}[ψ] + 2 Re ⟪ψ, a(T g) ψ⟫ + Re ⟪g, T g⟫ · ‖ψ‖²`. -/
theorem dGamma_form_weylOp (T : SelfAdjointOperator ℌ)
    (hT0 : T.toPMap.IsSemiboundedBelow 0) (g : T.toPMap.domain)
    (ψ : ((dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)).domain) :
    let q := (dGamma T).form (dGamma_bddBelow_of_nonneg T hT0)
    let hTg_bd : ∀ x : T.toPMap.domain,
        ‖⟪T.toPMap g, (x : ℌ)⟫_ℂ‖ ^ 2 ≤
          (Real.sqrt (⟪(g : ℌ), T.toPMap g⟫_ℂ).re) ^ 2 * (⟪(x : ℌ), T.toPMap x⟫_ℂ).re := fun x => by
      have hgg : 0 ≤ (⟪(g : ℌ), T.toPMap g⟫_ℂ).re := by
        have h := hT0.2 g; rwa [zero_mul] at h
      rw [Real.sq_sqrt hgg]
      exact inner_sq_le_of_isSemiboundedBelow_zero hT0 g x
    ∃ hmem : weylOp (g : ℌ) ψ.1 ∈ q.domain,
      q.eval ⟨weylOp (g : ℌ) ψ.1, hmem⟩ =
        q.eval ψ +
          2 * (⟪(ψ : FockSpace ℌ),
            annihilate (T.toPMap g)
              ⟨ψ.1, dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩⟫_ℂ).re +
          (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖(ψ : FockSpace ℌ)‖ ^ 2 := by
  intro q hTg_bd
  have hgg : 0 ≤ (⟪(g : ℌ), T.toPMap g⟫_ℂ).re := by
    have h := hT0.2 g; rwa [zero_mul] at h
  let C : ℝ := Real.sqrt (⟪(g : ℌ), T.toPMap g⟫_ℂ).re
  have hCsq : C ^ 2 = (⟪(g : ℌ), T.toPMap g⟫_ℂ).re := Real.sq_sqrt hgg
  have hcore := (dGamma T).form_hasFormCore_domain (dGamma_bddBelow_of_nonneg T hT0)
  -- First prove the identity on `φ ∈ D(dΓ(T))`.
  have hon_dom : ∀ φ : (dGamma T).toPMap.domain,
      q.eval ⟨weylOp (g : ℌ) φ.1, hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g φ.2)⟩ =
        q.eval ⟨φ.1, hcore.le_domain φ.2⟩ +
          2 * (⟪(φ : FockSpace ℌ),
            annihilate (T.toPMap g)
              ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩⟫_ℂ).re +
          (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖(φ : FockSpace ℌ)‖ ^ 2 := by
    intro φ
    rw [(dGamma T).form_eval_domain _ ⟨weylOp (g : ℌ) φ.1, weylOp_mem_dGamma_domain T hT0 g φ.2⟩,
      (dGamma T).form_eval_domain _ φ, dGamma_weylOp T hT0 g φ,
      (weylOp (g : ℌ)).inner_map_map, inner_add_right, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.add_re]
    have hfield_re : (⟪(φ : FockSpace ℌ),
        fieldOp (T.toPMap g)
          ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩⟫_ℂ).re =
        2 * (⟪(φ : FockSpace ℌ),
          annihilate (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩⟫_ℂ).re := by
      have hf_eq : fieldOp (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩ =
          create (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩ +
          annihilate (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩ :=
        fieldOp_apply (T.toPMap g)
          ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩
      refine (congrArg (fun v => (⟪(φ : FockSpace ℌ), v⟫_ℂ).re) hf_eq).trans ?_
      rw [inner_add_right, Complex.add_re]
      have hcr : (⟪(φ : FockSpace ℌ),
          create (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩⟫_ℂ).re =
          (⟪(φ : FockSpace ℌ),
            annihilate (T.toPMap g)
              ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
        exact congrArg Complex.re
          (inner_create_eq_inner_annihilate (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩)
      linarith
    have hgg_re : (⟪(g : ℌ), T.toPMap g⟫_ℂ * ⟪(φ : FockSpace ℌ), (φ : FockSpace ℌ)⟫_ℂ).re =
        (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖(φ : FockSpace ℌ)‖ ^ 2 := by
      simp [Complex.mul_re, sq]
    rw [hfield_re, hgg_re]
  -- For any `φ ∈ D(dΓ(T))`, `q[W(g) φ] ≤ 2 q[φ] + 2 Re ⟪g, T g⟫ ‖φ‖²`.
  have hbound_dom : ∀ φ : (dGamma T).toPMap.domain,
      q.eval ⟨weylOp (g : ℌ) φ.1, hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g φ.2)⟩ ≤
        2 * q.eval ⟨φ.1, hcore.le_domain φ.2⟩ +
          2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖(φ : FockSpace ℌ)‖ ^ 2 := by
    intro φ
    rw [hon_dom φ]
    have ha : ‖annihilate (T.toPMap g)
        ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖ ^ 2 ≤
        C ^ 2 * (⟪(φ : FockSpace ℌ), (dGamma T).toPMap φ⟫_ℂ).re :=
      norm_annihilate_sq_le_dGamma T hT0 (T.toPMap g) hTg_bd φ
    rw [(dGamma T).form_eval_domain _ φ]
    have hcs : (⟪(φ : FockSpace ℌ),
        annihilate (T.toPMap g)
          ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩⟫_ℂ).re ≤
        ‖(φ : FockSpace ℌ)‖ * ‖annihilate (T.toPMap g)
          ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2ab : 2 * (‖(φ : FockSpace ℌ)‖ * ‖annihilate (T.toPMap g)
          ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖) ≤
        C ^ 2 * ‖(φ : FockSpace ℌ)‖ ^ 2 +
          (⟪(φ : FockSpace ℌ), (dGamma T).toPMap φ⟫_ℂ).re := by
      by_cases hC0 : C = 0
      · have ha0 : ‖annihilate (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖ = 0 := by
          rw [hC0, zero_pow two_ne_zero, zero_mul] at ha
          nlinarith [norm_nonneg (annihilate (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩)]
        have hdG0 : 0 ≤ (⟪(φ : FockSpace ℌ), (dGamma T).toPMap φ⟫_ℂ).re := by
          have h := (dGamma_isSemiboundedBelow_zero T hT0).2 φ; rwa [zero_mul] at h
        rw [ha0, mul_zero, mul_zero, hC0, zero_pow two_ne_zero, zero_mul, zero_add]
        exact hdG0
      · have hCpos : 0 < C := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hC0)
        have hq_amgm : 0 ≤ (C * ‖(φ : FockSpace ℌ)‖ -
            C⁻¹ * ‖annihilate (T.toPMap g)
              ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖) ^ 2 :=
          sq_nonneg _
        have hinv : (C⁻¹) ^ 2 * ‖annihilate (T.toPMap g)
              ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖ ^ 2 ≤
            (⟪(φ : FockSpace ℌ), (dGamma T).toPMap φ⟫_ℂ).re := by
          have h := mul_le_mul_of_nonneg_left ha (sq_nonneg C⁻¹)
          have h1 : (C⁻¹) ^ 2 * C ^ 2 = 1 := by field_simp [hCpos.ne']
          rw [← mul_assoc, h1, one_mul] at h
          exact h
        have hcross : 2 * (C * ‖(φ : FockSpace ℌ)‖) *
            (C⁻¹ * ‖annihilate (T.toPMap g)
              ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖) =
            2 * (‖(φ : FockSpace ℌ)‖ * ‖annihilate (T.toPMap g)
              ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖) := by
          field_simp [hCpos.ne']
        nlinarith [mul_pow C ‖(φ : FockSpace ℌ)‖ 2,
          mul_pow C⁻¹ ‖annihilate (T.toPMap g)
            ⟨φ.1, dGamma_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd φ.2⟩‖ 2]
    nlinarith [hCsq]
  -- Approximate `ψ ∈ q.domain` in `FormSpace q γ` by `u_k ∈ D(dΓ(T))` and pass to the limit!
  obtain ⟨γ, hγ⟩ := q.exists_coerciveShift
  have hcl := hcore.2 γ hγ ⟨ψ⟩
  rw [mem_closure_iff_seq_limit] at hcl
  obtain ⟨u, hu_dom, hulim⟩ := hcl
  have hcomplete : CompleteSpace (SemiboundedForm.FormSpace q γ hγ) :=
    ((dGamma T).form_isClosed _).completeSpace hγ
  -- The sequence `v_k := W(g) (u_k)` is Cauchy in `FormSpace q γ hγ`!
  let v : ℕ → SemiboundedForm.FormSpace q γ hγ := fun k =>
    ⟨⟨weylOp (g : ℌ) (u k).val.1,
      hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g (hu_dom k))⟩⟩
  have hnorm_v_le : ∀ φ : (dGamma T).toPMap.domain,
      ‖(⟨⟨weylOp (g : ℌ) φ.1, hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g φ.2)⟩⟩ :
          SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 ≤
        (2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) *
          ‖(⟨⟨φ.1, hcore.le_domain φ.2⟩⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 := by
    intro φ
    rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
    change q.eval ⟨weylOp (g : ℌ) φ.1, hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g φ.2)⟩ +
        γ * ‖weylOp (g : ℌ) φ.1‖ ^ 2 ≤
      (2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) *
        (q.eval ⟨φ.1, hcore.le_domain φ.2⟩ + γ * ‖(φ : FockSpace ℌ)‖ ^ 2)
    rw [(weylOp (g : ℌ)).norm_map]
    have hb := hbound_dom φ
    have hγ_le : ‖(φ : FockSpace ℌ)‖ ^ 2 ≤
        q.eval ⟨φ.1, hcore.le_domain φ.2⟩ + γ * ‖(φ : FockSpace ℌ)‖ ^ 2 :=
      hγ ⟨φ.1, hcore.le_domain φ.2⟩
    have hneg_le : -γ ≤ |γ| := neg_le_abs γ
    have hcoef_nn : 0 ≤ 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ| := by linarith [hgg, abs_nonneg γ]
    have hdiff_nn : 0 ≤ q.eval ⟨φ.1, hcore.le_domain φ.2⟩ + γ * ‖(φ : FockSpace ℌ)‖ ^ 2 -
        ‖(φ : FockSpace ℌ)‖ ^ 2 := by linarith
    have hstep1 : 2 * q.eval ⟨φ.1, hcore.le_domain φ.2⟩ +
        (2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + γ) * ‖(φ : FockSpace ℌ)‖ ^ 2 ≤
        2 * (q.eval ⟨φ.1, hcore.le_domain φ.2⟩ + γ * ‖(φ : FockSpace ℌ)‖ ^ 2) +
          (2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) * ‖(φ : FockSpace ℌ)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(φ : FockSpace ℌ)‖]
    have hstep2 : (2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) * ‖(φ : FockSpace ℌ)‖ ^ 2 ≤
        (2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) *
          (q.eval ⟨φ.1, hcore.le_domain φ.2⟩ + γ * ‖(φ : FockSpace ℌ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hγ_le hcoef_nn
    linarith
  have hv_cauchy : CauchySeq v := by
    have hu_cauchy := hulim.cauchySeq
    let K : ℝ := Real.sqrt (2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) + 1
    have hKpos : 0 < K := by positivity
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy (ε / K) (div_pos hε hKpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hsub : v m - v n =
        ⟨⟨weylOp (g : ℌ) ((u m).val.1 - (u n).val.1),
          hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g
            (Submodule.sub_mem _ (hu_dom m) (hu_dom n)))⟩⟩ := by
      apply SemiboundedForm.FormSpace.ext; apply Subtype.ext; exact (map_sub _ _ _).symm
    have hsub_u : u m - u n =
        ⟨⟨(u m).val.1 - (u n).val.1,
          hcore.le_domain (Submodule.sub_mem _ (hu_dom m) (hu_dom n))⟩⟩ := rfl
    have hsq := hnorm_v_le (⟨(u m).val.1, hu_dom m⟩ - ⟨(u n).val.1, hu_dom n⟩)
    change ‖(⟨⟨weylOp (g : ℌ) ((u m).val.1 - (u n).val.1),
          hcore.le_domain (weylOp_mem_dGamma_domain T hT0 g
            (Submodule.sub_mem _ (hu_dom m) (hu_dom n)))⟩⟩ :
          SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 ≤
        (2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|) *
          ‖(⟨⟨(u m).val.1 - (u n).val.1,
            hcore.le_domain (Submodule.sub_mem _ (hu_dom m) (hu_dom n))⟩⟩ :
            SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 at hsq
    rw [← hsub, ← hsub_u] at hsq
    have hKsq : 2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ| ≤ K ^ 2 := by
      have hnn : 0 ≤ 2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ| := by positivity
      dsimp only [K]
      nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (2 + 2 * (⟪(g : ℌ), T.toPMap g⟫_ℂ).re + |γ|)]
    have hle : ‖v m - v n‖ ≤ K * ‖u m - u n‖ := by
      have h1 : ‖v m - v n‖ ^ 2 ≤ (K * ‖u m - u n‖) ^ 2 := by
        rw [mul_pow]
        exact hsq.trans (mul_le_mul_of_nonneg_right hKsq (sq_nonneg _))
      nlinarith [norm_nonneg (v m - v n), mul_nonneg hKpos.le (norm_nonneg (u m - u n))]
    calc ‖v m - v n‖ ≤ K * ‖u m - u n‖ := hle
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hd hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hH_u : Tendsto (fun k => ((u k).val : FockSpace ℌ)) atTop (𝓝 ψ.1) :=
    ((SemiboundedForm.FormSpace.toHilbert q γ hγ).continuous.tendsto ⟨ψ⟩).comp hulim
  have hH_v1 : Tendsto (fun k => ((v k).val : FockSpace ℌ)) atTop (𝓝 (w.val : FockSpace ℌ)) :=
    ((SemiboundedForm.FormSpace.toHilbert q γ hγ).continuous.tendsto w).comp hw
  have hH_v2 : Tendsto (fun k => ((v k).val : FockSpace ℌ)) atTop (𝓝 (weylOp (g : ℌ) ψ.1)) :=
    ((weylOp (g : ℌ)).continuous.tendsto ψ.1).comp hH_u
  have hweq : (w.val : FockSpace ℌ) = weylOp (g : ℌ) ψ.1 := tendsto_nhds_unique hH_v1 hH_v2
  refine ⟨hweq ▸ w.val.2, ?_⟩
  -- Pass `hon_dom (u k)` to the limit as `k → ∞`!
  have hqlim_v : Tendsto (fun k => q.eval (v k).val) atTop (𝓝 (q.eval w.val)) := by
    have h1 : Tendsto (fun k => ‖v k‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) := hw.norm.pow 2
    have h2 : Tendsto (fun k => ‖((v k).val : FockSpace ℌ)‖ ^ 2) atTop
        (𝓝 (‖(w.val : FockSpace ℌ)‖ ^ 2)) := hH_v1.norm.pow 2
    have heq1 : ∀ k, ‖v k‖ ^ 2 - γ * ‖((v k).val : FockSpace ℌ)‖ ^ 2 = q.eval (v k).val := fun k => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    have heq2 : ‖w‖ ^ 2 - γ * ‖(w.val : FockSpace ℌ)‖ ^ 2 = q.eval w.val := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    simpa only [heq1, heq2] using h1.sub (h2.const_mul γ)
  have hqlim_u : Tendsto (fun k => q.eval (u k).val) atTop (𝓝 (q.eval ψ)) := by
    have h1 : Tendsto (fun k => ‖u k‖ ^ 2) atTop
        (𝓝 (‖(⟨ψ⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2)) := hulim.norm.pow 2
    have h2 : Tendsto (fun k => ‖((u k).val : FockSpace ℌ)‖ ^ 2) atTop
        (𝓝 (‖(ψ : FockSpace ℌ)‖ ^ 2)) := hH_u.norm.pow 2
    have heq1 : ∀ k, ‖u k‖ ^ 2 - γ * ‖((u k).val : FockSpace ℌ)‖ ^ 2 = q.eval (u k).val := fun k => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    have heq2 : ‖(⟨ψ⟩ : SemiboundedForm.FormSpace q γ hγ)‖ ^ 2 - γ * ‖(ψ : FockSpace ℌ)‖ ^ 2 =
        q.eval ψ := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq]; ring
    simpa only [heq1, heq2] using h1.sub (h2.const_mul γ)
  have halim : Tendsto (fun k =>
      annihilate (T.toPMap g) ⟨(u k).val.1,
        dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (u k).val.2⟩)
      atTop (𝓝 (annihilate (T.toPMap g)
        ⟨ψ.1, dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_le : ∀ k,
        ‖annihilate (T.toPMap g) ⟨(u k).val.1,
            dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (u k).val.2⟩ -
          annihilate (T.toPMap g) ⟨ψ.1,
            dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩‖ ^ 2 ≤
        C ^ 2 * (‖u k - ⟨ψ⟩‖ ^ 2 + |γ| * ‖((u k).val : FockSpace ℌ) - ψ.1‖ ^ 2) := fun k => by
      let δf : SemiboundedForm.FormSpace q γ hγ := u k - ⟨ψ⟩
      have hdiff : annihilate (T.toPMap g) ⟨(u k).val.1,
              dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (u k).val.2⟩ -
            annihilate (T.toPMap g) ⟨ψ.1,
              dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩ =
          annihilate (T.toPMap g) ⟨δf.val.1,
            dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd δf.val.2⟩ := by
        rw [← LinearPMap.map_sub]; rfl
      rw [hdiff]
      have hbd := norm_annihilate_sq_le_dGamma_form T hT0 (T.toPMap g) hTg_bd δf.val
      have h1 : ‖δf‖ ^ 2 = q.eval δf.val + γ * ‖(δf.val : FockSpace ℌ)‖ ^ 2 :=
        SemiboundedForm.FormSpace.norm_sq_eq δf
      have hq_le : q.eval δf.val ≤ ‖δf‖ ^ 2 + |γ| * ‖(δf.val : FockSpace ℌ)‖ ^ 2 := by
        have hneg_le : -γ ≤ |γ| := neg_le_abs γ
        nlinarith [sq_nonneg ‖(δf.val : FockSpace ℌ)‖]
      exact hbd.trans (mul_le_mul_of_nonneg_left hq_le (sq_nonneg _))
    have h0 : Tendsto (fun k => C ^ 2 * (‖u k - ⟨ψ⟩‖ ^ 2 + |γ| * ‖((u k).val : FockSpace ℌ) - ψ.1‖ ^ 2))
        atTop (𝓝 0) := by
      have ha := (tendsto_iff_norm_sub_tendsto_zero.mp hulim).pow 2
      have hb := ((tendsto_iff_norm_sub_tendsto_zero.mp hH_u).pow 2).const_mul |γ|
      simpa using (ha.add hb).const_mul (C ^ 2)
    have hsq0 := squeeze_zero (fun _ => sq_nonneg _) hsq_le h0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  have hrhs_lim : Tendsto (fun k =>
      q.eval (u k).val +
        2 * (⟪((u k).val : FockSpace ℌ),
          annihilate (T.toPMap g) ⟨(u k).val.1,
            dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (u k).val.2⟩⟫_ℂ).re +
        (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖((u k).val : FockSpace ℌ)‖ ^ 2)
      atTop (𝓝 (q.eval ψ +
        2 * (⟪(ψ : FockSpace ℌ),
          annihilate (T.toPMap g)
            ⟨ψ.1, dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd ψ.2⟩⟫_ℂ).re +
        (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖(ψ : FockSpace ℌ)‖ ^ 2)) :=
    (hqlim_u.add (((Complex.continuous_re.tendsto _).comp (hH_u.inner halim)).const_mul 2)).add
      ((hH_u.norm.pow 2).const_mul (⟪(g : ℌ), T.toPMap g⟫_ℂ).re)
  have heq_k : ∀ k, q.eval (v k).val =
      q.eval (u k).val +
        2 * (⟪((u k).val : FockSpace ℌ),
          annihilate (T.toPMap g) ⟨(u k).val.1,
            dGamma_form_domain_le_createDomain T hT0 (T.toPMap g) hTg_bd (u k).val.2⟩⟫_ℂ).re +
        (⟪(g : ℌ), T.toPMap g⟫_ℂ).re * ‖((u k).val : FockSpace ℌ)‖ ^ 2 := fun k =>
    hon_dom ⟨(u k).val.1, hu_dom k⟩
  simp_rw [heq_k] at hqlim_v
  have hlim := tendsto_nhds_unique hqlim_v hrhs_lim
  have heval_w : q.eval ⟨weylOp (g : ℌ) ψ.1, hweq ▸ w.val.2⟩ = q.eval w.val := by
    congr 1; exact Subtype.ext hweq.symm
  rw [heval_w]
  exact hlim

end PullThroughAndWeylShift

/-! ### General Real-Valued Multiplication Operators on `L²` and Closed Subspaces -/

section MultiplicationOperators

open MeasureTheory

section GeneralMultOp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Maximal domain `{ f ∈ L²(μ; E) | k ↦ (m k : ℂ) • f k ∈ L²(μ; E) }` of a real multiplication
operator. -/
def multOpDomain (m : α → ℝ) : Submodule ℂ (Lp E 2 μ) where
  carrier := { f | MemLp (fun k => (m k : ℂ) • f k) 2 μ }
  zero_mem' := by
    change MemLp (fun k => (m k : ℂ) • (0 : Lp E 2 μ) k) 2 μ
    refine (MemLp.zero (p := 2) (μ := μ)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero E 2 μ] with k hk
    change (0 : E) = (m k : ℂ) • (0 : Lp E 2 μ) k
    rw [hk, Pi.zero_apply, smul_zero]
  add_mem' := by
    intro f g hf hg
    change MemLp (fun k => (m k : ℂ) • (f + g) k) 2 μ
    refine (hf.add hg).ae_eq ?_
    filter_upwards [Lp.coeFn_add f g] with k hk
    simp only [Pi.add_apply, hk, smul_add]
  smul_mem' := by
    intro c f hf
    change MemLp (fun k => (m k : ℂ) • (c • f) k) 2 μ
    refine (hf.const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c f] with k hk
    change c • ((m k : ℂ) • f k) = (m k : ℂ) • (c • f) k
    rw [hk, Pi.smul_apply, smul_comm]

/-- Multiplication operator `f ↦ (k ↦ (m k : ℂ) • f k)` as a `LinearPMap` on `Lp E 2 μ`. -/
def multOpPMap (m : α → ℝ) : Lp E 2 μ →ₗ.[ℂ] Lp E 2 μ where
  domain := multOpDomain μ E m
  toFun :=
    { toFun := fun f => f.2.toLp (fun k => (m k : ℂ) • f.1 k)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(f + g).2.coeFn_toLp, Lp.coeFn_add (f.2.toLp _) (g.2.toLp _),
          f.2.coeFn_toLp, g.2.coeFn_toLp, Lp.coeFn_add f.1 g.1] with k h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4]
        change (m k : ℂ) • (f.1 + g.1) k = _
        rw [h5, smul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(c • f).2.coeFn_toLp, Lp.coeFn_smul c (f.2.toLp _),
          f.2.coeFn_toLp, Lp.coeFn_smul c f.1] with k h1 h2 h3 h4
        simp only [Pi.smul_apply, RingHom.id_apply] at h2 h4 ⊢
        rw [h1, h2, h3]
        change (m k : ℂ) • (c • f.1) k = _
        rw [h4, smul_comm] }

omit [CompleteSpace E] in
lemma multOpPMap_coeFn_ae (m : α → ℝ) (f : (multOpPMap μ E m).domain) :
    ((multOpPMap μ E m f : Lp E 2 μ) : α → E) =ᵐ[μ] fun k => (m k : ℂ) • f.1 k :=
  f.2.coeFn_toLp

omit [CompleteSpace E] in
lemma multOpPMap_isSymmetric (m : α → ℝ) : (multOpPMap μ E m).IsSymmetric := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multOpPMap_coeFn_ae μ E m f, multOpPMap_coeFn_ae μ E m g] with k hf hg
  rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

lemma multOpPMap_isSelfAdjoint {m : α → ℝ} (hm : Measurable m) :
    IsSelfAdjoint (multOpPMap μ E m) := by
  have hrange : ∀ s : ℝ, s ≠ 0 →
      LinearMap.range ((multOpPMap μ E m).subScalar ((s : ℂ) * Complex.I)).toFun = ⊤ := by
    intro s hs
    have hsabs : 0 < |s| := abs_pos.mpr hs
    let z : ℂ := (s : ℂ) * Complex.I
    have hdenom_ge : ∀ k : α, |s| ≤ ‖(m k : ℂ) - z‖ := fun k => by
      have him : ((m k : ℂ) - z).im = -s := by simp [z]
      calc |s| = |-s| := (abs_neg s).symm
        _ = |((m k : ℂ) - z).im| := by rw [him]
        _ ≤ ‖(m k : ℂ) - z‖ := Complex.abs_im_le_norm _
    have hdenom_ge_m : ∀ k : α, |m k| ≤ ‖(m k : ℂ) - z‖ := fun k => by
      have hre : ((m k : ℂ) - z).re = m k := by simp [z]
      calc |m k| = |((m k : ℂ) - z).re| := by rw [hre]
        _ ≤ ‖(m k : ℂ) - z‖ := Complex.abs_re_le_norm _
    have hdenom_ne : ∀ k : α, (m k : ℂ) - z ≠ 0 := fun k h0 => by
      have := hdenom_ge k
      rw [h0, norm_zero] at this
      linarith
    rw [eq_top_iff]
    intro g _
    let ffun : α → E := fun k => (((m k : ℂ) - z)⁻¹) • g k
    have hinv_meas : Measurable (fun k : α => ((m k : ℂ) - z)⁻¹) :=
      ((Complex.continuous_ofReal.measurable.comp hm).sub measurable_const).inv
    have hffun_mem : MemLp ffun 2 μ := by
      have hmeas : AEStronglyMeasurable ffun μ :=
        hinv_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
      refine ((Lp.memLp g).const_smul ((|s|⁻¹ : ℝ) : ℂ)).mono hmeas ?_
      refine Eventually.of_forall fun k => ?_
      change ‖(((m k : ℂ) - z)⁻¹) • g k‖ ≤ ‖((|s|⁻¹ : ℝ) : ℂ) • g k‖
      rw [norm_smul, norm_inv, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsabs.le)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hsabs (hdenom_ge k)) (norm_nonneg _)
    let f : Lp E 2 μ := hffun_mem.toLp ffun
    have hf_dom : f ∈ multOpDomain μ E m := by
      change MemLp (fun k => (m k : ℂ) • f k) 2 μ
      have hmeas : AEStronglyMeasurable (fun k => (m k : ℂ) • f k) μ :=
        (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable f)
      refine (Lp.memLp g).mono hmeas ?_
      filter_upwards [hffun_mem.coeFn_toLp] with k hk
      rw [hk]
      change ‖(m k : ℂ) • ((((m k : ℂ) - z)⁻¹) • g k)‖ ≤ ‖g k‖
      rw [smul_smul, norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hrat : |m k| * ‖(m k : ℂ) - z‖⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (norm_pos_iff.mpr (hdenom_ne k)), one_mul]
        exact hdenom_ge_m k
      exact mul_le_of_le_one_left (norm_nonneg _) hrat
    refine ⟨⟨f, hf_dom⟩, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (multOpPMap μ E m ⟨f, hf_dom⟩) (z • f),
      multOpPMap_coeFn_ae μ E m ⟨f, hf_dom⟩, Lp.coeFn_smul z f,
      hffun_mem.coeFn_toLp] with k hsub hmul hsm hf_eq
    simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsm
    change ((multOpPMap μ E m ⟨f, hf_dom⟩) - z • f) k = g k
    rw [hsub, hmul, hsm, hf_eq]
    change (m k : ℂ) • (((m k : ℂ) - z)⁻¹ • g k) - z • (((m k : ℂ) - z)⁻¹ • g k) = g k
    rw [← sub_smul, smul_smul, mul_inv_cancel₀ (hdenom_ne k), one_smul]
  have hminus :
      LinearMap.range ((multOpPMap μ E m).subScalar (-(((1 : ℝ) : ℂ) * Complex.I))).toFun = ⊤ := by
    have h := hrange (-1) (by norm_num)
    rwa [Complex.ofReal_neg, neg_mul] at h
  exact isSelfAdjoint_of_range_subScalar_pm_I (multOpPMap_isSymmetric μ E m) (μ := 1) one_ne_zero
    (hrange 1 one_ne_zero) hminus

/-- Real-valued measurable multiplication operator on `Lp E 2 μ` as a `SelfAdjointOperator`. -/
def multOp {m : α → ℝ} (hm : Measurable m) : SelfAdjointOperator (Lp E 2 μ) where
  toPMap := multOpPMap μ E m
  isSelfAdjoint := multOpPMap_isSelfAdjoint μ E hm

lemma multOp_mem_domain_iff {m : α → ℝ} (hm : Measurable m) (f : Lp E 2 μ) :
    f ∈ (multOp μ E hm).toPMap.domain ↔ MemLp (fun k => (m k : ℂ) • f k) 2 μ :=
  Iff.rfl

lemma multOp_coeFn_ae {m : α → ℝ} (hm : Measurable m) (f : (multOp μ E hm).toPMap.domain) :
    (((multOp μ E hm).toPMap f : Lp E 2 μ) : α → E) =ᵐ[μ] fun k => (m k : ℂ) • f.1 k :=
  multOpPMap_coeFn_ae μ E m f

lemma multOp_isSemiboundedBelow {m : α → ℝ} (hm : Measurable m) {c : ℝ}
    (hc : ∀ᵐ k ∂μ, c ≤ m k) :
    (multOp μ E hm).toPMap.IsSemiboundedBelow c := by
  refine ⟨(multOp μ E hm).isSymmetric, fun f => ?_⟩
  have hnorm_sq : ‖(f : Lp E 2 μ)‖ ^ 2 = ∫ k, ‖f.1 k‖ ^ 2 ∂μ := by
    rw [← inner_self_re_eq_norm_sq, L2.inner_def, complex_integral_re (L2.integrable_inner f.1 f.1)]
    refine integral_congr_ae (Eventually.of_forall fun k => inner_self_re_eq_norm_sq (f.1 k))
  rw [hnorm_sq, L2.inner_def,
    complex_integral_re (L2.integrable_inner f.1 ((multOp μ E hm).toPMap f)), ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) f.1 f.1).re.const_mul c |>.congr
      (Eventually.of_forall fun k => by
        change c * (⟪f.1 k, f.1 k⟫_ℂ).re = c * ‖f.1 k‖ ^ 2
        rw [inner_self_re_eq_norm_sq (f.1 k)]))
    (L2.integrable_inner (𝕜 := ℂ) f.1 ((multOp μ E hm).toPMap f)).re ?_
  filter_upwards [hc, multOp_coeFn_ae μ E hm f] with k hck hfk
  rw [hfk, inner_smul_right, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq (f.1 k)]
  exact mul_le_mul_of_nonneg_right hck (sq_nonneg _)

/-- Concrete one-particle energy bound for multiplication operators:
if `m ≥ 0` a.e. and `‖f k‖ ≤ √(m k) · ‖g k‖` a.e., then `‖⟪f, x⟫‖² ≤ ‖g‖² Re ⟪x, M_m x⟫`
for every `x ∈ D(M_m)`. -/
theorem multOp_inner_sq_le {m : α → ℝ} (hm : Measurable m) (hm0 : ∀ᵐ k ∂μ, 0 ≤ m k)
    (f g : Lp E 2 μ) (hfg : ∀ᵐ k ∂μ, ‖f k‖ ≤ Real.sqrt (m k) * ‖g k‖)
    (x : (multOp μ E hm).toPMap.domain) :
    ‖⟪f, (x : Lp E 2 μ)⟫_ℂ‖ ^ 2 ≤
      ‖g‖ ^ 2 * (⟪(x : Lp E 2 μ), (multOp μ E hm).toPMap x⟫_ℂ).re := by
  have hint_g : Integrable (fun k => ‖g k‖ ^ 2) μ :=
    (L2.integrable_inner (𝕜 := ℂ) g g).re.congr
      (Eventually.of_forall fun k => inner_self_re_eq_norm_sq (g k))
  have hint_mx : Integrable (fun k => m k * ‖x.1 k‖ ^ 2) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) x.1 ((multOp μ E hm).toPMap x)).re.congr ?_
    filter_upwards [multOp_coeFn_ae μ E hm x] with k hxk
    rw [hxk, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
      inner_self_re_eq_norm_sq (x.1 k)]
  have hg_norm : ‖g‖ ^ 2 = ∫ k, ‖g k‖ ^ 2 ∂μ := by
    rw [← inner_self_re_eq_norm_sq, L2.inner_def,
      complex_integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
    exact integral_congr_ae (Eventually.of_forall fun k => inner_self_re_eq_norm_sq (g k))
  have hx_energy : (⟪(x : Lp E 2 μ), (multOp μ E hm).toPMap x⟫_ℂ).re =
      ∫ k, m k * ‖x.1 k‖ ^ 2 ∂μ := by
    rw [L2.inner_def,
      complex_integral_re (L2.integrable_inner (𝕜 := ℂ) x.1 ((multOp μ E hm).toPMap x))]
    refine integral_congr_ae ?_
    filter_upwards [multOp_coeFn_ae μ E hm x] with k hxk
    rw [hxk, inner_smul_right, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq (x.1 k)]
  -- Pointwise Cauchy-Schwarz: for all `t > 0`, `2 ‖⟪f k, x k⟫‖ ≤ t ‖g k‖² + t⁻¹ m k ‖x k‖²`.
  have hnorm_le : ‖⟪f, (x : Lp E 2 μ)⟫_ℂ‖ ≤ ∫ k, ‖⟪f k, x.1 k⟫_ℂ‖ ∂μ := by
    rw [L2.inner_def]
    exact norm_integral_le_integral_norm _
  have hquad : ∀ t : ℝ, 0 < t →
      2 * ‖⟪f, (x : Lp E 2 μ)⟫_ℂ‖ ≤
        t * ‖g‖ ^ 2 + t⁻¹ * (⟪(x : Lp E 2 μ), (multOp μ E hm).toPMap x⟫_ℂ).re := by
    intro t ht
    have hpt : ∀ᵐ k ∂μ, 2 * ‖⟪f k, x.1 k⟫_ℂ‖ ≤ t * ‖g k‖ ^ 2 + t⁻¹ * (m k * ‖x.1 k‖ ^ 2) := by
      filter_upwards [hm0, hfg] with k hmk hfgk
      have h1 : ‖⟪f k, x.1 k⟫_ℂ‖ ≤ (Real.sqrt (m k) * ‖g k‖) * ‖x.1 k‖ :=
        (norm_inner_le_norm (f k) (x.1 k)).trans (mul_le_mul_of_nonneg_right hfgk (norm_nonneg _))
      have hsq_m : (Real.sqrt (m k)) ^ 2 = m k := Real.sq_sqrt hmk
      have htsq : 0 ≤ (Real.sqrt t * ‖g k‖ - (Real.sqrt t)⁻¹ * (Real.sqrt (m k) * ‖x.1 k‖)) ^ 2 :=
        sq_nonneg _
      have hcross : 2 * (Real.sqrt t * ‖g k‖) * ((Real.sqrt t)⁻¹ * (Real.sqrt (m k) * ‖x.1 k‖)) =
          2 * ((Real.sqrt (m k) * ‖g k‖) * ‖x.1 k‖) := by
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        field_simp [hne]
      have ha : (Real.sqrt t * ‖g k‖) ^ 2 = t * ‖g k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht.le]
      have hb : ((Real.sqrt t)⁻¹ * (Real.sqrt (m k) * ‖x.1 k‖)) ^ 2 =
          t⁻¹ * (m k * ‖x.1 k‖ ^ 2) := by
        rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt ht.le, hsq_m]
      nlinarith
    have hint_rhs : Integrable (fun k => t * ‖g k‖ ^ 2 + t⁻¹ * (m k * ‖x.1 k‖ ^ 2)) μ :=
      (hint_g.const_mul t).add (hint_mx.const_mul t⁻¹)
    have hle_int := integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) f x.1).norm.const_mul 2) hint_rhs hpt
    rw [integral_const_mul, integral_add (hint_g.const_mul t) (hint_mx.const_mul t⁻¹),
      integral_const_mul, integral_const_mul, ← hg_norm, ← hx_energy] at hle_int
    linarith
  let A : ℝ := ‖g‖ ^ 2
  let B : ℝ := (⟪(x : Lp E 2 μ), (multOp μ E hm).toPMap x⟫_ℂ).re
  let C : ℝ := ‖⟪f, (x : Lp E 2 μ)⟫_ℂ‖
  have hA0 : 0 ≤ A := sq_nonneg _
  have hB0 : 0 ≤ B := by
    have h := (multOp_isSemiboundedBelow μ E hm hm0).2 x; rwa [zero_mul] at h
  change C ^ 2 ≤ A * B
  by_cases hA : A = 0
  · rw [hA, zero_mul]
    by_contra hgt
    push Not at hgt
    have hCpos : 0 < C := by nlinarith [norm_nonneg ⟪f, (x : Lp E 2 μ)⟫_ℂ]
    have h : 2 * C ≤ ((B + 1) / C) * A + ((B + 1) / C)⁻¹ * B :=
      hquad ((B + 1) / C) (div_pos (by linarith) hCpos)
    rw [hA, mul_zero, zero_add] at h
    have hcalc : ((B + 1) / C)⁻¹ * B = C * (B / (B + 1)) := by
      field_simp [hCpos.ne', (by linarith : B + 1 ≠ 0)]
    have hlt1 : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have : C * (B / (B + 1)) < C := by nlinarith
    linarith
  · by_cases hB : B = 0
    · rw [hB, mul_zero]
      by_contra hgt
      push Not at hgt
      have hCpos : 0 < C := by nlinarith [norm_nonneg ⟪f, (x : Lp E 2 μ)⟫_ℂ]
      have h : 2 * C ≤ (C / A) * A + (C / A)⁻¹ * B :=
        hquad (C / A) (div_pos hCpos (lt_of_le_of_ne hA0 (Ne.symm hA)))
      rw [hB, mul_zero, add_zero, div_mul_cancel₀ _ hA] at h
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      have h : 2 * C ≤ Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B :=
        hquad (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
      have h1 : Real.sqrt (B / A) * A = Real.sqrt (A * B) := by
        have hsq : (Real.sqrt (B / A) * A) ^ 2 = A * B := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hBpos.le hApos.le)]
          field_simp [hApos.ne']
        rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hApos.le), hsq]
      have h2 : (Real.sqrt (B / A))⁻¹ * B = Real.sqrt (A * B) := by
        have hsq : ((Real.sqrt (B / A))⁻¹ * B) ^ 2 = A * B := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hBpos.le hApos.le)]
          field_simp [hApos.ne', hBpos.ne']
        rw [← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hBpos.le), hsq]
      rw [h1, h2] at h
      have hC_le : C ≤ Real.sqrt (A * B) := by linarith
      calc C ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hC_le 2
        _ = A * B := Real.sq_sqrt (mul_nonneg hA0 hB0)

/-- Self-adjoint real multiplication operator on a closed multiplier-invariant subspace `V ≤ Lp E 2 μ`. -/
def multOpSubspace (V : Submodule ℂ (Lp E 2 μ)) (hV_closed : IsClosed (V : Set (Lp E 2 μ)))
    (hV_inv : ∀ (φ : α → ℂ), Measurable φ → (∃ C : ℝ, ∀ k, ‖φ k‖ ≤ C) →
      ∀ f : V, ∀ (hf : MemLp (fun k => φ k • f.1 k) 2 μ), hf.toLp _ ∈ V)
    (hV_mul : ∀ (m : α → ℝ) (f : V) (hf : MemLp (fun k => (m k : ℂ) • f.1 k) 2 μ),
      hf.toLp _ ∈ V)
    {m : α → ℝ} (hm : Measurable m) :
    letI : CompleteSpace V := hV_closed.completeSpace_coe
    SelfAdjointOperator V := by
  letI : CompleteSpace V := hV_closed.completeSpace_coe
  let domV : Submodule ℂ V :=
    { carrier := { f : V | MemLp (fun k => (m k : ℂ) • f.1 k) 2 μ }
      zero_mem' := (multOpDomain μ E m).zero_mem
      add_mem' := fun hf hg => (multOpDomain μ E m).add_mem hf hg
      smul_mem' := fun c _ hf => (multOpDomain μ E m).smul_mem c hf }
  let P : V →ₗ.[ℂ] V :=
    { domain := domV
      toFun :=
        { toFun := fun f => ⟨f.2.toLp (fun k => (m k : ℂ) • f.1.1 k), hV_mul m f.1 f.2⟩
          map_add' := fun f g => Subtype.ext <| by
            change (multOpPMap μ E m ⟨f.1.1 + g.1.1, (f + g).2⟩ : Lp E 2 μ) =
              multOpPMap μ E m ⟨f.1.1, f.2⟩ + multOpPMap μ E m ⟨g.1.1, g.2⟩
            exact (multOpPMap μ E m).map_add ⟨f.1.1, f.2⟩ ⟨g.1.1, g.2⟩
          map_smul' := fun c f => Subtype.ext <| by
            change (multOpPMap μ E m ⟨c • f.1.1, (c • f).2⟩ : Lp E 2 μ) =
              c • multOpPMap μ E m ⟨f.1.1, f.2⟩
            exact (multOpPMap μ E m).map_smul c ⟨f.1.1, f.2⟩ } }
  have hsym : P.IsSymmetric := fun f g =>
    multOpPMap_isSymmetric μ E m ⟨f.1.1, f.2⟩ ⟨g.1.1, g.2⟩
  have hrange : ∀ s : ℝ, s ≠ 0 →
      LinearMap.range (P.subScalar ((s : ℂ) * Complex.I)).toFun = ⊤ := by
    intro s hs
    have hsabs : 0 < |s| := abs_pos.mpr hs
    let z : ℂ := (s : ℂ) * Complex.I
    have hdenom_ge : ∀ k : α, |s| ≤ ‖(m k : ℂ) - z‖ := fun k => by
      have him : ((m k : ℂ) - z).im = -s := by simp [z]
      calc |s| = |-s| := (abs_neg s).symm
        _ = |((m k : ℂ) - z).im| := by rw [him]
        _ ≤ ‖(m k : ℂ) - z‖ := Complex.abs_im_le_norm _
    have hdenom_ge_m : ∀ k : α, |m k| ≤ ‖(m k : ℂ) - z‖ := fun k => by
      have hre : ((m k : ℂ) - z).re = m k := by simp [z]
      calc |m k| = |((m k : ℂ) - z).re| := by rw [hre]
        _ ≤ ‖(m k : ℂ) - z‖ := Complex.abs_re_le_norm _
    have hdenom_ne : ∀ k : α, (m k : ℂ) - z ≠ 0 := fun k h0 => by
      have := hdenom_ge k; rw [h0, norm_zero] at this; linarith
    rw [eq_top_iff]
    intro g _
    let φ : α → ℂ := fun k => ((m k : ℂ) - z)⁻¹
    have hφ_meas : Measurable φ :=
      ((Complex.continuous_ofReal.measurable.comp hm).sub measurable_const).inv
    have hφ_bd : ∀ k, ‖φ k‖ ≤ |s|⁻¹ := fun k => by
      rw [norm_inv]; exact inv_anti₀ hsabs (hdenom_ge k)
    have hffun_mem : MemLp (fun k => φ k • g.1 k) 2 μ := by
      refine ((Lp.memLp g.1).const_smul ((|s|⁻¹ : ℝ) : ℂ)).mono
        (hφ_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g.1))
        (Eventually.of_forall fun k => ?_)
      change ‖φ k • g.1 k‖ ≤ ‖((|s|⁻¹ : ℝ) : ℂ) • g.1 k‖
      rw [norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsabs.le)]
      exact mul_le_mul_of_nonneg_right (hφ_bd k) (norm_nonneg _)
    let f : V := ⟨hffun_mem.toLp _, hV_inv φ hφ_meas ⟨|s|⁻¹, hφ_bd⟩ g hffun_mem⟩
    have hf_dom : f ∈ domV := by
      change MemLp (fun k => (m k : ℂ) • f.1 k) 2 μ
      refine (Lp.memLp g.1).mono
        ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable f.1)) ?_
      filter_upwards [hffun_mem.coeFn_toLp] with k hk
      rw [hk, smul_smul, norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hrat : |m k| * ‖(m k : ℂ) - z‖⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (norm_pos_iff.mpr (hdenom_ne k)), one_mul]
        exact hdenom_ge_m k
      exact mul_le_of_le_one_left (norm_nonneg _) hrat
    refine ⟨⟨f, hf_dom⟩, Subtype.ext ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hf_dom.toLp (fun k => (m k : ℂ) • f.1 k)) (z • f.1),
      hf_dom.coeFn_toLp, Lp.coeFn_smul z f.1, hffun_mem.coeFn_toLp] with k hsub hmul hsm hf_eq
    simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsm
    change ((hf_dom.toLp (fun k => (m k : ℂ) • f.1 k)) - z • f.1) k = g.1 k
    rw [hsub, hmul, hsm, hf_eq, ← sub_smul, smul_smul, mul_inv_cancel₀ (hdenom_ne k), one_smul]
  have hminus :
      LinearMap.range (P.subScalar (-(((1 : ℝ) : ℂ) * Complex.I))).toFun = ⊤ := by
    have h := hrange (-1) (by norm_num)
    rwa [Complex.ofReal_neg, neg_mul] at h
  exact ⟨P, isSelfAdjoint_of_range_subScalar_pm_I hsym (μ := 1) one_ne_zero
    (hrange 1 one_ne_zero) hminus⟩

end GeneralMultOp

/-! ### Sum-of-Squares Closed Quadratic Forms and Unitary Covariance -/

section SumSqForms

/-- Closed nonnegative quadratic form `q(x) = ∑ μ : Fin d, ‖S μ x‖²` on `⨅ μ, (S μ).domain`
for any finite family of closed operators `S : Fin d → H →ₗ.[ℂ] H`. -/
def sumSqForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Fin d → H →ₗ.[ℂ] H) : SemiboundedForm H where
  domain := ⨅ μ : Fin d, (S μ).domain
  toSesq :=
    { toFun := fun x =>
        { toFun := fun y =>
            ∑ μ : Fin d, ⟪S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩,
              S μ ⟨y.1, (mem_iInf_submodule _ _).mp y.2 μ⟩⟫_ℂ
          map_add' := fun y₁ y₂ => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hadd : (⟨(y₁ + y₂).1, (mem_iInf_submodule _ _).mp (y₁ + y₂).2 μ⟩ : (S μ).domain) =
                ⟨y₁.1, (mem_iInf_submodule _ _).mp y₁.2 μ⟩ + ⟨y₂.1, (mem_iInf_submodule _ _).mp y₂.2 μ⟩ := rfl
            rw [hadd, LinearPMap.map_add, inner_add_right]
          map_smul' := fun c y => by
            rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            have hsm : (⟨(c • y).1, (mem_iInf_submodule _ _).mp (c • y).2 μ⟩ : (S μ).domain) =
                c • ⟨y.1, (mem_iInf_submodule _ _).mp y.2 μ⟩ := rfl
            rw [hsm, LinearPMap.map_smul, inner_smul_right] }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hadd : (⟨(x₁ + x₂).1, (mem_iInf_submodule _ _).mp (x₁ + x₂).2 μ⟩ : (S μ).domain) =
            ⟨x₁.1, (mem_iInf_submodule _ _).mp x₁.2 μ⟩ + ⟨x₂.1, (mem_iInf_submodule _ _).mp x₂.2 μ⟩ := rfl
        rw [hadd, LinearPMap.map_add, inner_add_left]
      map_smul' := fun c x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hsm : (⟨(c • x).1, (mem_iInf_submodule _ _).mp (c • x).2 μ⟩ : (S μ).domain) =
            c • ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩ := rfl
        rw [hsm, LinearPMap.map_smul, inner_smul_left] }
  isHermitian := fun x y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun μ _ => inner_conj_symm _ _
  bddBelow := ⟨0, fun x => by
    change 0 * ‖(x : H)‖ ^ 2 ≤ (∑ μ : Fin d, ⟪S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩,
      S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩⟫_ℂ).re
    rw [zero_mul, Complex.re_sum]
    exact Finset.sum_nonneg fun μ _ => by rw [inner_self_re_eq_norm_sq]; exact sq_nonneg _⟩

lemma sumSqForm_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Fin d → H →ₗ.[ℂ] H) :
    (sumSqForm S).domain = ⨅ μ : Fin d, (S μ).domain := rfl

lemma sumSqForm_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (S : Fin d → H →ₗ.[ℂ] H) (x : (sumSqForm S).domain) :
    (sumSqForm S).eval x = ∑ μ : Fin d, ‖S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩‖ ^ 2 := by
  change (∑ μ : Fin d, ⟪S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩,
    S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩⟫_ℂ).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun μ _ => inner_self_re_eq_norm_sq _

theorem sumSqForm_isClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {d : ℕ} {S : Fin d → H →ₗ.[ℂ] H} (hS : ∀ μ, (S μ).IsClosed) :
    (sumSqForm S).IsClosed := by
  let q := sumSqForm S
  have h1 : q.IsCoerciveShift 1 := fun x => by
    rw [one_mul, sumSqForm_eval]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun μ : Fin d => ‖S μ ⟨x.1, (mem_iInf_submodule _ _).mp x.2 μ⟩‖ ^ 2)
      (fun _ _ => sq_nonneg _)]
  refine ⟨1, h1, Metric.complete_of_cauchySeq_tendsto fun u hu => ?_⟩
  have hH : CauchySeq (fun k => ((u k).val : H)) :=
    (SemiboundedForm.FormSpace.toHilbert q 1 h1).uniformContinuous.comp_cauchySeq hu
  have hS_cauchy : ∀ μ : Fin d,
      CauchySeq (fun k => S μ ⟨(u k).val.1, (mem_iInf_submodule _ _).mp (u k).val.2 μ⟩) := by
    intro μ
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    have hdiff : S μ ⟨(u m).val.1, (mem_iInf_submodule _ _).mp (u m).val.2 μ⟩ -
        S μ ⟨(u n).val.1, (mem_iInf_submodule _ _).mp (u n).val.2 μ⟩ =
        S μ ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩ := by
      rw [← LinearPMap.map_sub]; rfl
    rw [hdiff]
    have hsq : ‖S μ ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩‖ ^ 2 ≤
        ‖u m - u n‖ ^ 2 := by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, sumSqForm_eval, one_mul]
      have hterm := Finset.single_le_sum
        (f := fun ν : Fin d => ‖S ν ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 ν⟩‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      linarith [sq_nonneg ‖((u m - u n).val : H)‖]
    have hle : ‖S μ ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩‖ ≤
        ‖u m - u n‖ := by
      nlinarith [norm_nonneg (S μ ⟨(u m - u n).val.1, (mem_iInf_submodule _ _).mp (u m - u n).val.2 μ⟩),
        norm_nonneg (u m - u n)]
    exact hle.trans_lt hd
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hH
  choose y₀ hy₀ using fun μ : Fin d => cauchySeq_tendsto_of_complete (hS_cauchy μ)
  have hmem : ∀ μ : Fin d, ∃ hx : x₀ ∈ (S μ).domain, S μ ⟨x₀, hx⟩ = y₀ μ := fun μ => by
    have hgr : (x₀, y₀ μ) ∈ (S μ).graph :=
      (hS μ).mem_of_tendsto (hx₀.prodMk_nhds (hy₀ μ))
        (Eventually.of_forall fun k => (S μ).mem_graph ⟨(u k).val.1, (mem_iInf_submodule _ _).mp (u k).val.2 μ⟩)
    rw [LinearPMap.mem_graph_iff] at hgr
    obtain ⟨w, hw1, hw2⟩ := hgr
    have hw1' : w.1 = x₀ := hw1
    refine ⟨hw1' ▸ w.2, ?_⟩
    have hweq : (⟨x₀, hw1' ▸ w.2⟩ : (S μ).domain) = w := Subtype.ext hw1'.symm
    rw [hweq, hw2]
  have hx₀_dom : x₀ ∈ q.domain := (mem_iInf_submodule _ _).mpr fun μ => (hmem μ).1
  refine ⟨⟨⟨x₀, hx₀_dom⟩⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun k => ‖u k - ⟨⟨x₀, hx₀_dom⟩⟩‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ k, ‖u k - ⟨⟨x₀, hx₀_dom⟩⟩‖ ^ 2 =
        (∑ μ : Fin d, ‖S μ ⟨(u k).val.1, (mem_iInf_submodule _ _).mp (u k).val.2 μ⟩ - y₀ μ‖ ^ 2) +
          ‖((u k).val : H) - x₀‖ ^ 2 := fun k => by
      rw [SemiboundedForm.FormSpace.norm_sq_eq, sumSqForm_eval, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← (hmem μ).2]
      have hsub : S μ ⟨(u k - ⟨⟨x₀, hx₀_dom⟩⟩).val.1, (mem_iInf_submodule _ _).mp (u k - ⟨⟨x₀, hx₀_dom⟩⟩).val.2 μ⟩ =
          S μ ⟨(u k).val.1, (mem_iInf_submodule _ _).mp (u k).val.2 μ⟩ - S μ ⟨x₀, (hmem μ).1⟩ := by
        rw [← LinearPMap.map_sub]; rfl
      rw [hsub]
    simp_rw [heq]
    have ht_sum : Tendsto (fun k => ∑ μ : Fin d,
        ‖S μ ⟨(u k).val.1, (mem_iInf_submodule _ _).mp (u k).val.2 μ⟩ - y₀ μ‖ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun μ _ =>
        (tendsto_iff_norm_sub_tendsto_zero.mp (hy₀ μ)).pow 2
    have ht_H : Tendsto (fun k => ‖((u k).val : H) - x₀‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx₀).pow 2
    simpa using ht_sum.add ht_H
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt

/-- Unitary + positive scaling covariance of `toSelfAdjointOperator`:
if `U : H₁ ≃ₗᵢ[ℂ] H₂`, `c > 0`, `q₁` and `q₂` are closed densely defined semibounded forms
with `U (q₁.domain) = q₂.domain` and `q₁[U⁻¹ y] = c · q₂[y]`, then
`U (q₁.toSelfAdjointOperator) U⁻¹ = c • q₂.toSelfAdjointOperator`. -/
theorem toSelfAdjointOperator_conjUnitary_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    {q₁ : SemiboundedForm H₁} (hq₁ : q₁.IsClosed) (hD₁ : Dense (q₁.domain : Set H₁))
    {q₂ : SemiboundedForm H₂} (hq₂ : q₂.IsClosed) (hD₂ : Dense (q₂.domain : Set H₂))
    (hdom : ∀ y : H₂, y ∈ q₂.domain ↔ U.symm y ∈ q₁.domain)
    (heval : ∀ y : q₂.domain, q₁.eval ⟨U.symm y.1, (hdom y.1).mp y.2⟩ = c * q₂.eval y) :
    SelfAdjointOperator.conjUnitary U (q₁.toSelfAdjointOperator hq₁ hD₁) =
      smulRealSelfAdjoint c hc (q₂.toSelfAdjointOperator hq₂ hD₂) := by
  let A₁ : SelfAdjointOperator H₁ := q₁.toSelfAdjointOperator hq₁ hD₁
  let A₂ : SelfAdjointOperator H₂ := q₂.toSelfAdjointOperator hq₂ hD₂
  let S : SelfAdjointOperator H₂ :=
    smulRealSelfAdjoint c⁻¹ (inv_pos.mpr hc) (SelfAdjointOperator.conjUnitary U A₁)
  -- Show `S = A₂` via `eq_toSelfAdjointOperator_of_hasFormCore`, then scale both sides by `c`.
  have hS_eq : S = A₂ := by
    have hS_dom_le : S.toPMap.domain ≤ q₂.domain := by
      intro y hy
      rw [hdom]
      rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
      have hxy' : U x = y := hxy
      have hsym : U.symm y = x := by rw [← hxy', LinearIsometryEquiv.symm_apply_apply]
      rw [hsym]
      exact q₁.associatedDomain_le hx
    have hS_eval : ∀ y : S.toPMap.domain,
        q₂.eval ⟨y.1, hS_dom_le y.2⟩ = (⟪(y : H₂), S.toPMap y⟫_ℂ).re := by
      intro y
      rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
      have hxy' : U x = y.1 := hxy
      have hsym : U.symm y.1 = x := by rw [← hxy', LinearIsometryEquiv.symm_apply_apply]
      have hy_conj : (SelfAdjointOperator.conjUnitary U A₁).toPMap ⟨y.1, y.2⟩ =
          U (A₁.toPMap ⟨x, hx⟩) := by
        let y' : (LinearPMap.conjUnitary U A₁.toPMap).domain := ⟨y.1, y.2⟩
        have hy'_eq : y' = ⟨U x, conjUnitary_mem U A₁.toPMap hx⟩ := Subtype.ext hxy'.symm
        exact (congrArg (LinearPMap.conjUnitary U A₁.toPMap) hy'_eq).trans
          (conjUnitary_apply U A₁.toPMap ⟨x, hx⟩)
      have hinner : (⟪(y : H₂), S.toPMap y⟫_ℂ).re = c⁻¹ * (⟪x, A₁.toPMap ⟨x, hx⟩⟫_ℂ).re := by
        change (⟪(y : H₂), ((c⁻¹ : ℝ) : ℂ) •
          (SelfAdjointOperator.conjUnitary U A₁).toPMap ⟨y.1, y.2⟩⟫_ℂ).re = _
        rw [hy_conj, inner_smul_right, Complex.re_ofReal_mul, ← hxy', U.inner_map_map]
      have hq1_x : (⟪x, A₁.toPMap ⟨x, hx⟩⟫_ℂ).re = q₁.eval ⟨x, q₁.associatedDomain_le hx⟩ := by
        have h := SemiboundedForm.associatedPMap_inner q₁ hD₁ ⟨x, hx⟩ ⟨x, q₁.associatedDomain_le hx⟩
        exact congrArg Complex.re h
      have hq1_y := heval ⟨y.1, hS_dom_le y.2⟩
      have hsub_x : (⟨U.symm y.1, (hdom y.1).mp (hS_dom_le y.2)⟩ : q₁.domain) =
          ⟨x, q₁.associatedDomain_le hx⟩ := Subtype.ext hsym
      rw [hsub_x] at hq1_y
      rw [hinner, hq1_x, hq1_y, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have hcore : q₂.HasFormCore S.toPMap.domain := by
      have hcore_all : ∀ (γ₂ : ℝ) (hγ₂ : q₂.IsCoerciveShift γ₂)
          (y : SemiboundedForm.FormSpace q₂ γ₂ hγ₂),
          y ∈ closure {z : SemiboundedForm.FormSpace q₂ γ₂ hγ₂ | (z.val : H₂) ∈ S.toPMap.domain} := by
        intro γ₂ hγ₂ y
        obtain ⟨m₁, hm₁⟩ := q₁.bddBelow
        let γ₁' : ℝ := max (1 - m₁) (c * γ₂)
        have hγ₁' : q₁.IsCoerciveShift γ₁' := fun x => by
          have hm : m₁ * ‖(x : H₁)‖ ^ 2 ≤ q₁.eval x := hm₁ x
          have hge : 1 - m₁ ≤ γ₁' := le_max_left _ _
          nlinarith [sq_nonneg ‖(x : H₁)‖]
        have hcore₁ := SemiboundedForm.hasFormCore_associatedDomain hq₁ hD₁
        let x₀ : SemiboundedForm.FormSpace q₁ γ₁' hγ₁' :=
          ⟨⟨U.symm y.val.1, (hdom y.val.1).mp y.val.2⟩⟩
        have hcl₁ := hcore₁.2 γ₁' hγ₁' x₀
        rw [Metric.mem_closure_iff] at hcl₁ ⊢
        intro ε hε
        let M : ℝ := Real.sqrt (c⁻¹) + 1
        have hMpos : 0 < M := by positivity
        obtain ⟨z₁, hz₁_dom, hz₁_dist⟩ := hcl₁ (ε / M) (div_pos hε hMpos)
        have hz₂_S : U z₁.val.1 ∈ S.toPMap.domain := conjUnitary_mem U A₁.toPMap hz₁_dom
        let z₂ : SemiboundedForm.FormSpace q₂ γ₂ hγ₂ := ⟨⟨U z₁.val.1, hS_dom_le hz₂_S⟩⟩
        refine ⟨z₂, hz₂_S, ?_⟩
        rw [dist_eq_norm] at hz₁_dist ⊢
        have hsq : ‖y - z₂‖ ^ 2 ≤ c⁻¹ * ‖x₀ - z₁‖ ^ 2 := by
          rw [SemiboundedForm.FormSpace.norm_sq_eq, SemiboundedForm.FormSpace.norm_sq_eq]
          have hdiff_eval := heval (y - z₂).val
          have hsub_eq : (⟨U.symm (y - z₂).val.1, (hdom (y - z₂).val.1).mp (y - z₂).val.2⟩ : q₁.domain) =
              (x₀ - z₁).val := by
            apply Subtype.ext
            change U.symm (y.val.1 - U z₁.val.1) = U.symm y.val.1 - z₁.val.1
            rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
          rw [hsub_eq] at hdiff_eval
          have hnorm_eq : ‖((y - z₂).val : H₂)‖ = ‖((x₀ - z₁).val : H₁)‖ := by
            rw [← U.symm.norm_map]; exact congrArg norm (congrArg Subtype.val hsub_eq)
          have hγ_le : c * γ₂ ≤ γ₁' := le_max_right _ _
          have hmul : c * (q₂.eval (y - z₂).val + γ₂ * ‖((y - z₂).val : H₂)‖ ^ 2) ≤
              q₁.eval (x₀ - z₁).val + γ₁' * ‖((x₀ - z₁).val : H₁)‖ ^ 2 := by
            rw [hdiff_eval, hnorm_eq]; nlinarith [sq_nonneg ‖((x₀ - z₁).val : H₁)‖]
          have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hinv
        have hle : ‖y - z₂‖ ≤ M * ‖x₀ - z₁‖ := by
          have hMsq : c⁻¹ ≤ M ^ 2 := by
            dsimp only [M]
            nlinarith [Real.sq_sqrt (inv_nonneg.mpr hc.le), Real.sqrt_nonneg c⁻¹]
          have h1 : ‖y - z₂‖ ^ 2 ≤ (M * ‖x₀ - z₁‖) ^ 2 := by
            rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right hMsq (sq_nonneg _))
          nlinarith [norm_nonneg (y - z₂), mul_nonneg hMpos.le (norm_nonneg (x₀ - z₁))]
        calc ‖y - z₂‖ ≤ M * ‖x₀ - z₁‖ := hle
          _ < M * (ε / M) := mul_lt_mul_of_pos_left hz₁_dist hMpos
          _ = ε := mul_div_cancel₀ ε hMpos.ne'
      exact ⟨hS_dom_le, hcore_all⟩
    exact SemiboundedForm.eq_toSelfAdjointOperator_of_hasFormCore hq₂ hD₂ hcore hS_eval
  have hback : SelfAdjointOperator.conjUnitary U A₁ = smulRealSelfAdjoint c hc S := by
    ext1
    refine LinearPMap.ext rfl fun y hy1 hy2 => ?_
    change (SelfAdjointOperator.conjUnitary U A₁).toPMap ⟨y, hy1⟩ =
      (c : ℂ) • ((c⁻¹ : ℝ) : ℂ) • (SelfAdjointOperator.conjUnitary U A₁).toPMap ⟨y, hy2⟩
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  rw [hback, hS_eq]

end SumSqForms

end MultiplicationOperators

/-! ### Concrete Photon Operators (`Hf`, `Pf`, `PfSq`), Polarization Equivalence, and Symmetries -/

section ConcretePhotonOperators

open MeasureTheory PauliFierzUV.Foundations.Analysis

/-- Real measurable multiplication operator on `TransversePhotonSpace d`. -/
def transverseMultOp (d : ℕ) {m : Vec d → ℝ} (hm : Measurable m) :
    SelfAdjointOperator (TransversePhotonSpace d) :=
  multOpSubspace (volume : Measure (Vec d)) (VecC d)
    (transverseSubmodule d) (isClosed_transverseSubmodule d)
    (fun φ _ _ f hf => by
      change ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * (hf.toLp _) k μ = 0
      filter_upwards [hf.coeFn_toLp, f.2] with k hk htr
      rw [hk]
      have hpull : ∑ μ : Fin d, (k μ : ℂ) * (φ k • f.1 k) μ =
          φ k * ∑ μ : Fin d, (k μ : ℂ) * f.1 k μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
      rw [hpull, htr, mul_zero])
    (fun m' f hf => by
      change ∀ᵐ k ∂(volume : Measure (Vec d)), ∑ μ : Fin d, (k μ : ℂ) * (hf.toLp _) k μ = 0
      filter_upwards [hf.coeFn_toLp, f.2] with k hk htr
      rw [hk]
      have hpull : ∑ μ : Fin d, (k μ : ℂ) * ((m' k : ℂ) • f.1 k) μ =
          (m' k : ℂ) * ∑ μ : Fin d, (k μ : ℂ) * f.1 k μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by simp [PiLp.smul_apply]; ring
      rw [hpull, htr, mul_zero])
    hm

lemma transverseMultOp_mem_domain_iff (d : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    (f : TransversePhotonSpace d) :
    f ∈ (transverseMultOp d hm).toPMap.domain ↔
      MemLp (fun k => (m k : ℂ) • f.toLp k) 2 (volume : Measure (Vec d)) :=
  Iff.rfl

lemma transverseMultOp_coeFn_ae (d : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    (f : (transverseMultOp d hm).toPMap.domain) :
    (((transverseMultOp d hm).toPMap f).toLp : Vec d → VecC d) =ᵐ[volume]
      fun k => (m k : ℂ) • f.1.toLp k :=
  f.2.coeFn_toLp

lemma transverseMultOp_isSemiboundedBelow (d : ℕ) {m : Vec d → ℝ} (hm : Measurable m)
    {c : ℝ} (hc : ∀ᵐ k ∂(volume : Measure (Vec d)), c ≤ m k) :
    (transverseMultOp d hm).toPMap.IsSemiboundedBelow c := by
  refine ⟨(transverseMultOp d hm).isSymmetric, fun f => ?_⟩
  have h := (multOp_isSemiboundedBelow (volume : Measure (Vec d)) (VecC d) hm hc).2
    ⟨f.1.toLp, f.2⟩
  exact h

/-- One-particle massless photon dispersion operator `(ω f)(k) = ‖k‖ f(k)` on
`TransversePhotonSpace d`. -/
def photonEnergyOp (d : ℕ) : SelfAdjointOperator (TransversePhotonSpace d) :=
  transverseMultOp d (m := fun k : Vec d => ‖k‖) continuous_norm.measurable

lemma photonEnergyOp_isSemiboundedBelow_zero (d : ℕ) :
    (photonEnergyOp d).toPMap.IsSemiboundedBelow 0 :=
  transverseMultOp_isSemiboundedBelow d continuous_norm.measurable
    (Eventually.of_forall fun k => norm_nonneg k)

/-- One-particle photon momentum operator `(k_μ f)(k) = k_μ f(k)` on `TransversePhotonSpace d`. -/
def photonMomentumOp (d : ℕ) (μ : Fin d) : SelfAdjointOperator (TransversePhotonSpace d) :=
  transverseMultOp d (m := fun k : Vec d => k μ) (PiLp.continuous_apply 2 _ μ).measurable

/-- Free massless bosonic field energy `H_f = dΓ(‖k‖)` on `FockSpace (TransversePhotonSpace d)`. -/
def Hf (d : ℕ) : SelfAdjointOperator (FockSpace (TransversePhotonSpace d)) :=
  dGamma (photonEnergyOp d)

lemma Hf_isSemiboundedBelow_zero (d : ℕ) : (Hf d).toPMap.IsSemiboundedBelow 0 :=
  dGamma_isSemiboundedBelow_zero (photonEnergyOp d) (photonEnergyOp_isSemiboundedBelow_zero d)

lemma Hf_bddBelow (d : ℕ) : (Hf d).toPMap.BddBelow :=
  ⟨0, Hf_isSemiboundedBelow_zero d⟩

/-- Concrete sharp `4` energy-relative field bound for `Hf d`:
if `f, g : TransversePhotonSpace d` satisfy `‖f(k)‖ ≤ √‖k‖ · ‖g(k)‖` a.e. (i.e., `g = f / √‖k‖`),
then for all `ψ ∈ D(H_f)`, `‖Φ(f) ψ‖² ≤ 4 ‖g‖² Re ⟪ψ, H_f ψ⟫ + 2 ‖f‖² ‖ψ‖²`. -/
theorem norm_fieldOp_sq_le_Hf (d : ℕ) (f g : TransversePhotonSpace d)
    (hfg : ∀ᵐ k ∂(volume : Measure (Vec d)), ‖f.toLp k‖ ≤ Real.sqrt ‖k‖ * ‖g.toLp k‖) :
    have hdom_bd : ∀ x : (photonEnergyOp d).toPMap.domain,
        ‖⟪f, (x : TransversePhotonSpace d)⟫_ℂ‖ ^ 2 ≤
          ‖g‖ ^ 2 * (⟪(x : TransversePhotonSpace d), (photonEnergyOp d).toPMap x⟫_ℂ).re := fun x =>
      multOp_inner_sq_le (volume : Measure (Vec d)) (VecC d) continuous_norm.measurable
        (Eventually.of_forall fun k => norm_nonneg k) f.toLp g.toLp hfg ⟨x.1.toLp, x.2⟩
    ∀ ψ : (Hf d).toPMap.domain,
      ‖fieldOp f ⟨ψ.1, dGamma_domain_le_createDomain (photonEnergyOp d)
          (photonEnergyOp_isSemiboundedBelow_zero d) f hdom_bd ψ.2⟩‖ ^ 2 ≤
        4 * ‖g‖ ^ 2 * (⟪(ψ : FockSpace (TransversePhotonSpace d)), (Hf d).toPMap ψ⟫_ℂ).re +
          2 * ‖f‖ ^ 2 * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 := fun ψ =>
  norm_fieldOp_sq_le_dGamma (photonEnergyOp d) (photonEnergyOp_isSemiboundedBelow_zero d) f
    (fun x => multOp_inner_sq_le (volume : Measure (Vec d)) (VecC d) continuous_norm.measurable
      (Eventually.of_forall fun k => norm_nonneg k) f.toLp g.toLp hfg ⟨x.1.toLp, x.2⟩) ψ

/-- Free bosonic field momentum component `P_{f,μ} = dΓ(k_μ)` on
`FockSpace (TransversePhotonSpace d)`. -/
def Pf (d : ℕ) (μ : Fin d) : SelfAdjointOperator (FockSpace (TransversePhotonSpace d)) :=
  dGamma (photonMomentumOp d μ)

/-- Closed nonnegative quadratic form `∑_μ ‖P_{f,μ} ψ‖²` of the squared field momentum `P_f²`. -/
def pfSqForm (d : ℕ) : SemiboundedForm (FockSpace (TransversePhotonSpace d)) :=
  sumSqForm (fun μ : Fin d => (Pf d μ).toPMap)

lemma pfSqForm_isClosed (d : ℕ) : (pfSqForm d).IsClosed :=
  sumSqForm_isClosed fun μ => (Pf d μ).isClosed

/-- Density of `⋂ μ, D(photonMomentumOp d μ)` in `TransversePhotonSpace d` via momentum cutoffs
`1_{‖k‖ ≤ R} f`. -/
lemma dense_iInf_photonMomentumOp_domain (d : ℕ) :
    Dense ((⨅ μ : Fin d, (photonMomentumOp d μ).toPMap.domain :
      Submodule ℂ (TransversePhotonSpace d)) : Set (TransversePhotonSpace d)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  -- Approximate `f` by `f_R(k) = 1_{‖k‖ ≤ R} f(k)` as `R → ∞`.
  let s : ℕ → Set (Vec d) := fun R => {k : Vec d | ‖k‖ ≤ (R : ℝ)}
  have hs_meas : ∀ R : ℕ, MeasurableSet (s R) := fun R =>
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hcut_mem : ∀ R : ℕ, MemLp (Set.indicator (s R) f.toLp) 2 (volume : Measure (Vec d)) := fun R =>
    (Lp.memLp f.toLp).indicator (hs_meas R).nullMeasurableSet
  have hcut_tr : ∀ R : ℕ, ∀ᵐ k ∂(volume : Measure (Vec d)),
      ∑ μ : Fin d, (k μ : ℂ) * ((hcut_mem R).toLp _) k μ = 0 := fun R => by
    filter_upwards [(hcut_mem R).coeFn_toLp, f.ae_transverse] with k hk htr
    rw [hk]
    by_cases hks : k ∈ s R
    · rw [Set.indicator_of_mem hks]; exact htr
    · rw [Set.indicator_of_notMem hks]; simp
  let fR : ℕ → TransversePhotonSpace d := fun R =>
    TransversePhotonSpace.mk ((hcut_mem R).toLp _) (hcut_tr R)
  have hfR_dom : ∀ R : ℕ, fR R ∈ ⨅ μ : Fin d, (photonMomentumOp d μ).toPMap.domain := fun R => by
    rw [mem_iInf_submodule]
    intro μ
    change MemLp (fun k => (k μ : ℂ) • ((hcut_mem R).toLp _) k) 2 (volume : Measure (Vec d))
    refine ((Lp.memLp f.toLp).const_smul ((R : ℝ) : ℂ)).mono
      ((Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 _ μ).measurable).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [(hcut_mem R).coeFn_toLp] with k hk
    rw [hk]
    change ‖(k μ : ℂ) • Set.indicator (s R) f.toLp k‖ ≤ ‖((R : ℝ) : ℂ) • f.toLp k‖
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Nat.cast_nonneg R)]
    by_cases hks : k ∈ s R
    · rw [Set.indicator_of_mem hks]
      have hμ : |k μ| ≤ (R : ℝ) := (PiLp.norm_apply_le k μ).trans hks
      exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    · rw [Set.indicator_of_notMem hks, norm_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg R) (norm_nonneg _)
  have htend : Tendsto fR atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun R : ℕ => ‖fR R - f‖ ^ 2) atTop (𝓝 0) := by
      have heq : ∀ R : ℕ, ‖fR R - f‖ ^ 2 =
          ∫ k, (s R)ᶜ.indicator (fun k => ‖f.toLp k‖ ^ 2) k ∂(volume : Measure (Vec d)) := fun R => by
        change ‖(fR R).toLp - f.toLp‖ ^ 2 = _
        rw [← inner_self_re_eq_norm_sq, L2.inner_def,
          complex_integral_re (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (fR R).toLp f.toLp, (hcut_mem R).coeFn_toLp] with k hsub hcut
        simp only [Pi.sub_apply] at hsub
        rw [inner_self_re_eq_norm_sq, hsub]
        change ‖((hcut_mem R).toLp _) k - f.toLp k‖ ^ 2 = _
        rw [hcut]
        by_cases hks : k ∈ s R
        · have hnot : k ∉ (s R)ᶜ := fun h => h hks
          rw [Set.indicator_of_mem hks, Set.indicator_of_notMem hnot, sub_self, norm_zero,
            zero_pow two_ne_zero]
        · have hmem : k ∈ (s R)ᶜ := hks
          rw [Set.indicator_of_notMem hks, Set.indicator_of_mem hmem, zero_sub, norm_neg]
      simp_rw [heq]
      have hdom_int : Integrable (fun k : Vec d => ‖f.toLp k‖ ^ 2) (volume : Measure (Vec d)) :=
        (L2.integrable_inner (𝕜 := ℂ) f.toLp f.toLp).re.congr
          (Eventually.of_forall fun k => inner_self_re_eq_norm_sq (f.toLp k))
      have ht := tendsto_integral_of_dominated_convergence
        (F := fun R k => (s R)ᶜ.indicator (fun k => ‖f.toLp k‖ ^ 2) k)
        (bound := fun k => ‖f.toLp k‖ ^ 2)
        (fun R => (((Lp.aestronglyMeasurable f.toLp).norm.pow 2).indicator (hs_meas R).compl).congr
          (Eventually.of_forall fun k => by by_cases h : k ∈ (s R)ᶜ <;> simp [h]))
        hdom_int
        (fun R => Eventually.of_forall fun k => by
          by_cases h : k ∈ (s R)ᶜ
          · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact sq_nonneg _)
        (Eventually.of_forall fun k => by
          obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖k‖
          exact tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR => by
            have hnot : k ∉ (s R)ᶜ := fun h => h (hR₀.trans (Nat.cast_le.mpr hR))
            exact Set.indicator_of_notMem hnot _)
      simpa using ht
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact mem_closure_of_tendsto htend (Eventually.of_forall hfR_dom)

lemma pfSqForm_dense_domain (d : ℕ) :
    Dense ((pfSqForm d).domain : Set (FockSpace (TransversePhotonSpace d))) := by
  let D : Submodule ℂ (TransversePhotonSpace d) :=
    ⨅ μ : Fin d, (photonMomentumOp d μ).toPMap.domain
  have hsub : finiteParticleCore D ≤ (pfSqForm d).domain := by
    change finiteParticleCore D ≤ (sumSqForm (fun μ : Fin d => (Pf d μ).toPMap)).domain
    rw [sumSqForm_domain, le_iInf_iff]
    intro μ
    exact (finiteParticleCore_mono (iInf_le _ μ)).trans (finiteParticleCore_le_dGamma_domain _)
  exact (dense_finiteParticleCore (dense_iInf_photonMomentumOp_domain d)).mono hsub

/-- Squared total field momentum operator `P_f² = ∑_μ P_{f,μ}²` on
`FockSpace (TransversePhotonSpace d)`, realized as the self-adjoint operator of the closed
nonnegative quadratic form `pfSqForm d`. -/
def PfSq (d : ℕ) : SelfAdjointOperator (FockSpace (TransversePhotonSpace d)) :=
  (pfSqForm d).toSelfAdjointOperator (pfSqForm_isClosed d) (pfSqForm_dense_domain d)

lemma PfSq_isSemiboundedBelow_zero (d : ℕ) : (PfSq d).toPMap.IsSemiboundedBelow 0 :=
  SemiboundedForm.associatedPMap_isSemiboundedBelow (pfSqForm_dense_domain d) fun ψ => by
    have hev := sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap) ⟨ψ.1, ψ.2⟩
    calc (0 : ℝ) * ‖(ψ : FockSpace (TransversePhotonSpace d))‖ ^ 2 = 0 := zero_mul _
      _ ≤ ∑ μ : Fin d, ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = (pfSqForm d).eval ψ := hev.symm

lemma PfSq_bddBelow (d : ℕ) : (PfSq d).toPMap.BddBelow :=
  ⟨0, PfSq_isSemiboundedBelow_zero d⟩

theorem PfSq_form_eq (d : ℕ) :
    (PfSq d).form (PfSq_bddBelow d) = pfSqForm d := by
  have hcl := pfSqForm_isClosed d
  have hD := pfSqForm_dense_domain d
  refine SemiboundedForm.eq_of_hasFormCore_eq ((PfSq d).form_isClosed _) hcl
    ((PfSq d).form_hasFormCore_domain _) (SemiboundedForm.hasFormCore_associatedDomain hcl hD)
    fun ψ => ?_
  rw [(PfSq d).form_eval_domain]
  exact congrArg Complex.re
    (SemiboundedForm.associatedPMap_inner (pfSqForm d) hD ψ ⟨ψ.1, (pfSqForm d).associatedDomain_le ψ.2⟩)

/-! #### Polarized photon operators on `PhotonSpace d` and `polEquiv` covariance -/

/-- Polarized one-photon dispersion operator `(ω f)(k, r) = ‖k‖ f(k, r)` on `PhotonSpace d`. -/
def photonEnergyOpPol (d : ℕ) : SelfAdjointOperator (PhotonSpace d) :=
  multOp ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) ℂ
    (m := fun p : Vec d × Fin (d - 1) => ‖p.1‖)
    (continuous_norm.measurable.comp measurable_fst)

/-- Polarized one-photon momentum operator `(k_μ f)(k, r) = k_μ f(k, r)` on `PhotonSpace d`. -/
def photonMomentumOpPol (d : ℕ) (μ : Fin d) : SelfAdjointOperator (PhotonSpace d) :=
  multOp ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) ℂ
    (m := fun p : Vec d × Fin (d - 1) => p.1 μ)
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable.comp measurable_fst)

/-- Polarized free field energy `H_f^{pol} = dΓ(ω)` on `FockSpace (PhotonSpace d)`. -/
def HfPol (d : ℕ) : SelfAdjointOperator (FockSpace (PhotonSpace d)) :=
  dGamma (photonEnergyOpPol d)

/-- Polarized field momentum component `P_{f,μ}^{pol} = dΓ(k_μ)` on `FockSpace (PhotonSpace d)`. -/
def PfPol (d : ℕ) (μ : Fin d) : SelfAdjointOperator (FockSpace (PhotonSpace d)) :=
  dGamma (photonMomentumOpPol d μ)

/-- Polarized squared field momentum form `∑_μ ‖P_{f,μ}^{pol} ψ‖²`. -/
def pfSqFormPol (d : ℕ) : SemiboundedForm (FockSpace (PhotonSpace d)) :=
  sumSqForm (fun μ : Fin d => (PfPol d μ).toPMap)

lemma pfSqFormPol_isClosed (d : ℕ) : (pfSqFormPol d).IsClosed :=
  sumSqForm_isClosed fun μ => (PfPol d μ).isClosed

/-- Product-measure a.e. lifting along `Prod.fst` for `volume.prod Measure.count`. -/
private lemma ae_prod_fst_count {d : ℕ} {P : Vec d → Prop}
    (h : ∀ᵐ k ∂(volume : Measure (Vec d)), P k) :
    ∀ᵐ p ∂((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))), P p.1 := by
  rw [ae_iff] at h ⊢
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null h
  refine measure_mono_null (t := s ×ˢ (Set.univ : Set (Fin (d - 1))))
    (fun p hp => ⟨hs_sub hp, trivial⟩) ?_
  rw [Measure.prod_prod, hs_zero, zero_mul]

/-- Exact unitary equivalence of scalar multiplication operators under `polEquiv pol`:
for EVERY measurable `m : Vec d → ℝ` and EVERY `pol : PolarizationFrame d`,
`polEquiv pol ∘ M_m^{pol} ∘ (polEquiv pol)⁻¹ = M_m^{⊥}`. -/
theorem transverseMultOp_polEquiv {d : ℕ} (pol : PolarizationFrame d)
    {m : Vec d → ℝ} (hm : Measurable m) :
    SelfAdjointOperator.conjUnitary (polEquiv pol)
        (multOp ((volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))) ℂ
          (m := fun p : Vec d × Fin (d - 1) => m p.1) (hm.comp measurable_fst)) =
      transverseMultOp d hm := by
  let μ := (volume : Measure (Vec d)).prod (Measure.count : Measure (Fin (d - 1)))
  let M_pol := multOp μ ℂ (m := fun p : Vec d × Fin (d - 1) => m p.1) (hm.comp measurable_fst)
  let M_tr := transverseMultOp d hm
  ext1
  symm
  refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le M_tr.isSelfAdjoint
    (SelfAdjointOperator.conjUnitary (polEquiv pol) M_pol).isSelfAdjoint ?_
  have hstep : ∀ f : M_tr.toPMap.domain,
      ∃ hg : (polEquiv pol).symm f.1 ∈ M_pol.toPMap.domain,
        M_pol.toPMap ⟨(polEquiv pol).symm f.1, hg⟩ = (polEquiv pol).symm (M_tr.toPMap f) := by
    intro f
    let h : TransversePhotonSpace d := M_tr.toPMap f
    let g : PhotonSpace d := (polEquiv pol).symm f.1
    let g' : PhotonSpace d := (polEquiv pol).symm h
    have hae_eq : (g' : Vec d × Fin (d - 1) → ℂ) =ᵐ[μ] fun p => (m p.1 : ℂ) • g p := by
      have hh := ae_prod_fst_count (d := d) (transverseMultOp_coeFn_ae d hm f)
      filter_upwards [polEquiv_symm_coeFn_ae pol f.1, polEquiv_symm_coeFn_ae pol h, hh]
        with p hgp hg'p hhp
      rw [hg'p, hgp, hhp, inner_smul_right, smul_eq_mul]
    have hg_dom : g ∈ M_pol.toPMap.domain := (Lp.memLp g').ae_eq hae_eq
    refine ⟨hg_dom, ?_⟩
    apply Lp.ext
    filter_upwards [multOp_coeFn_ae μ ℂ (hm.comp measurable_fst) ⟨g, hg_dom⟩, hae_eq] with p h1 h2
    exact h1.trans h2.symm
  refine ⟨fun f hf => ?_, fun f₁ f₂ h12 => ?_⟩
  · have ⟨hg, _⟩ := hstep ⟨f, hf⟩
    have h := conjUnitary_mem (polEquiv pol) M_pol.toPMap hg
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  · have ⟨hg, heq⟩ := hstep f₁
    let f₂' : (LinearPMap.conjUnitary (polEquiv pol) M_pol.toPMap).domain := ⟨f₂.1, f₂.2⟩
    have hf₂'_eq : f₂' =
        ⟨polEquiv pol ((polEquiv pol).symm f₁.1), conjUnitary_mem (polEquiv pol) M_pol.toPMap hg⟩ :=
      Subtype.ext (h12.symm.trans (LinearIsometryEquiv.apply_symm_apply _ _).symm)
    have hconj : LinearPMap.conjUnitary (polEquiv pol) M_pol.toPMap f₂' =
        polEquiv pol (M_pol.toPMap ⟨(polEquiv pol).symm f₁.1, hg⟩) :=
      (congrArg (LinearPMap.conjUnitary (polEquiv pol) M_pol.toPMap) hf₂'_eq).trans
        (conjUnitary_apply (polEquiv pol) M_pol.toPMap ⟨(polEquiv pol).symm f₁.1, hg⟩)
    change M_tr.toPMap f₁ = LinearPMap.conjUnitary (polEquiv pol) M_pol.toPMap f₂'
    rw [hconj, heq, LinearIsometryEquiv.apply_symm_apply]

theorem photonEnergyOp_polEquiv {d : ℕ} (pol : PolarizationFrame d) :
    SelfAdjointOperator.conjUnitary (polEquiv pol) (photonEnergyOpPol d) = photonEnergyOp d :=
  transverseMultOp_polEquiv pol continuous_norm.measurable

theorem photonMomentumOp_polEquiv {d : ℕ} (pol : PolarizationFrame d) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (polEquiv pol) (photonMomentumOpPol d μ) =
      photonMomentumOp d μ :=
  transverseMultOp_polEquiv pol (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable

theorem Hf_polEquiv {d : ℕ} (pol : PolarizationFrame d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol)) (HfPol d) = Hf d := by
  rw [HfPol, Hf, dGamma_conjUnitary, photonEnergyOp_polEquiv pol]

theorem Pf_polEquiv {d : ℕ} (pol : PolarizationFrame d) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol)) (PfPol d μ) = Pf d μ := by
  rw [PfPol, Pf, dGamma_conjUnitary, photonMomentumOp_polEquiv pol μ]

lemma pfSqFormPol_dense_domain {d : ℕ} (pol : PolarizationFrame d) :
    Dense ((pfSqFormPol d).domain : Set (FockSpace (PhotonSpace d))) := by
  let U := secondQuantUnitary (polEquiv pol)
  have hmem_iff : ∀ ψ : FockSpace (PhotonSpace d),
      ψ ∈ (pfSqFormPol d).domain ↔ U ψ ∈ (pfSqForm d).domain := by
    intro ψ
    change ψ ∈ ⨅ μ : Fin d, (PfPol d μ).toPMap.domain ↔
      U ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
    rw [mem_iInf_submodule, mem_iInf_submodule]
    refine forall_congr' fun μ => ?_
    have hdom_μ := congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) (Pf_polEquiv pol μ)
    rw [← hdom_μ]
    change ψ ∈ (PfPol d μ).toPMap.domain ↔
      U ψ ∈ (LinearPMap.conjUnitary U (PfPol d μ).toPMap).domain
    constructor
    · intro h; exact conjUnitary_mem U (PfPol d μ).toPMap h
    · intro h
      rcases Submodule.mem_map.mp h with ⟨φ, hφ, hφψ⟩
      have hEq : φ = ψ := U.injective hφψ
      rwa [← hEq]
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro ψ
  have h := pfSqForm_dense_domain d (U ψ)
  rw [mem_closure_iff_seq_limit] at h ⊢
  obtain ⟨u, hu, hlim⟩ := h
  refine ⟨fun k => U.symm (u k), fun k => ?_, ?_⟩
  · rw [SetLike.mem_coe, hmem_iff, U.apply_symm_apply]
    exact hu k
  · simpa only [Function.comp_def, U.symm_apply_apply] using
      (U.symm.continuous.tendsto (U ψ)).comp hlim

/-- Polarized squared field momentum operator `P_f^{2,pol}` on `FockSpace (PhotonSpace d)`. -/
def PfSqPol {d : ℕ} (pol : PolarizationFrame d) :
    SelfAdjointOperator (FockSpace (PhotonSpace d)) :=
  (pfSqFormPol d).toSelfAdjointOperator (pfSqFormPol_isClosed d) (pfSqFormPol_dense_domain pol)

private lemma linearPMap_eq_apply {H : Type*} [AddCommGroup H] [Module ℂ H]
    {A B : H →ₗ.[ℂ] H} (h : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-- Exact unitary equivalence `Γ(polEquiv pol) P_f^{2,pol} Γ(polEquiv pol)⁻¹ = P_f²`
(respecting the Hairy Ball theorem: proved directly via closed quadratic forms). -/
theorem PfSq_polEquiv {d : ℕ} (pol : PolarizationFrame d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (polEquiv pol)) (PfSqPol pol) = PfSq d := by
  let U := secondQuantUnitary (polEquiv pol)
  have hdom_pol : ∀ ψ : FockSpace (TransversePhotonSpace d),
      ψ ∈ (pfSqForm d).domain ↔ U.symm ψ ∈ (pfSqFormPol d).domain := by
    intro ψ
    change ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain ↔
      U.symm ψ ∈ ⨅ μ : Fin d, (PfPol d μ).toPMap.domain
    rw [mem_iInf_submodule, mem_iInf_submodule]
    refine forall_congr' fun μ => ?_
    have hdom_μ := congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain) (Pf_polEquiv pol μ)
    rw [← hdom_μ]
    change ψ ∈ (LinearPMap.conjUnitary U (PfPol d μ).toPMap).domain ↔
      U.symm ψ ∈ (PfPol d μ).toPMap.domain
    constructor
    · intro h
      rcases Submodule.mem_map.mp h with ⟨φ, hφ, hφψ⟩
      have hEq : U.symm ψ = φ := by rw [← hφψ]; exact U.symm_apply_apply φ
      rwa [hEq]
    · intro h
      have h' := conjUnitary_mem U (PfPol d μ).toPMap h
      rwa [U.apply_symm_apply] at h'
  have heval_pol : ∀ ψ : (pfSqForm d).domain,
      (pfSqFormPol d).eval ⟨U.symm ψ.1, (hdom_pol ψ.1).mp ψ.2⟩ = 1 * (pfSqForm d).eval ψ := by
    intro ψ
    rw [one_mul]
    have hl := sumSqForm_eval (fun μ : Fin d => (PfPol d μ).toPMap)
      ⟨U.symm ψ.1, (hdom_pol ψ.1).mp ψ.2⟩
    have hr := sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap) ⟨ψ.1, ψ.2⟩
    refine hl.trans (Eq.trans ?_ hr.symm)
    refine Finset.sum_congr rfl fun μ _ => ?_
    have heq : (Pf d μ).toPMap = LinearPMap.conjUnitary U (PfPol d μ).toPMap :=
      congrArg SelfAdjointOperator.toPMap (Pf_polEquiv pol μ).symm
    have hmem_c : ψ.1 ∈ (LinearPMap.conjUnitary U (PfPol d μ).toPMap).domain := by
      rw [← congrArg LinearPMap.domain heq]
      exact (mem_iInf_submodule _ _).mp ψ.2 μ
    have hmem_pol : U.symm ψ.1 ∈ (PfPol d μ).toPMap.domain := by
      rcases Submodule.mem_map.mp hmem_c with ⟨φ, hφ, hφψ⟩
      have hEq : U.symm ψ.1 = φ := by rw [← hφψ]; exact U.symm_apply_apply φ
      rwa [hEq]
    have hconj : (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩ =
        U ((PfPol d μ).toPMap ⟨U.symm ψ.1, hmem_pol⟩) := by
      have happly : (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩ =
          LinearPMap.conjUnitary U (PfPol d μ).toPMap ⟨ψ.1, hmem_c⟩ :=
        linearPMap_eq_apply heq ((mem_iInf_submodule _ _).mp ψ.2 μ) hmem_c
      have hsub : (⟨ψ.1, hmem_c⟩ : (LinearPMap.conjUnitary U (PfPol d μ).toPMap).domain) =
          ⟨U (U.symm ψ.1), conjUnitary_mem U (PfPol d μ).toPMap hmem_pol⟩ :=
        Subtype.ext (U.apply_symm_apply ψ.1).symm
      exact happly.trans ((congrArg (LinearPMap.conjUnitary U (PfPol d μ).toPMap) hsub).trans
        (conjUnitary_apply U (PfPol d μ).toPMap ⟨U.symm ψ.1, hmem_pol⟩))
    have hnorm : ‖(PfPol d μ).toPMap ⟨U.symm ψ.1, hmem_pol⟩‖ =
        ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩‖ := by
      rw [hconj, U.norm_map]
    exact congrArg (· ^ 2) hnorm
  have h1 := toSelfAdjointOperator_conjUnitary_smul U zero_lt_one
    (pfSqFormPol_isClosed d) (pfSqFormPol_dense_domain pol)
    (pfSqForm_isClosed d) (pfSqForm_dense_domain d) hdom_pol heval_pol
  refine h1.trans ?_
  ext1
  refine LinearPMap.ext rfl fun ψ h1 h2 => by
    change (1 : ℂ) • (PfSq d).toPMap ⟨ψ, h1⟩ = (PfSq d).toPMap ⟨ψ, h2⟩
    rw [one_smul]

/-! #### Orthogonal (`O(d)`) and Dilation Symmetry Covariance of `H_f`, `P_f`, `P_f²` -/

/-- Orthogonal invariance of `O(d)`-invariant multiplication operators on `TransversePhotonSpace d`. -/
theorem transverseMultOp_rotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    {m : Vec d → ℝ} (hm : Measurable m)
    (hm_inv : ∀ k : Vec d, m (orthVecEquiv R k) = m k) :
    SelfAdjointOperator.conjUnitary (rotUnitary R) (transverseMultOp d hm) =
      transverseMultOp d hm := by
  let M := transverseMultOp d hm
  ext1
  symm
  refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le M.isSelfAdjoint
    (SelfAdjointOperator.conjUnitary (rotUnitary R) M).isSelfAdjoint ?_
  have hstep : ∀ f : M.toPMap.domain,
      ∃ hg : (rotUnitary R).symm f.1 ∈ M.toPMap.domain,
        M.toPMap ⟨(rotUnitary R).symm f.1, hg⟩ = (rotUnitary R).symm (M.toPMap f) := by
    intro f
    let h := M.toPMap f
    let g := (rotUnitary R).symm f.1
    let g' := (rotUnitary R).symm h
    have hae : (g'.toLp : Vec d → VecC d) =ᵐ[volume] fun k => (m k : ℂ) • g.toLp k := by
      have hqmp := (orthVecEquiv R).measurePreserving.quasiMeasurePreserving
      have h1 := rotUnitary_coeFn_ae R⁻¹ f.1
      have h2 := rotUnitary_coeFn_ae R⁻¹ h
      have h3 := hqmp.ae_eq_comp (transverseMultOp_coeFn_ae d hm f)
      filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
      simp only [Function.comp_apply, inv_inv] at hk1 hk2 hk3
      change (rotUnitary R⁻¹ h).toLp k = _
      rw [hk2, hk3, map_smul, hm_inv k]
      change (m k : ℂ) • orthVecCEquiv R⁻¹ (f.1.toLp (orthVecEquiv R k)) =
        (m k : ℂ) • (rotUnitary R⁻¹ f.1).toLp k
      rw [hk1]
    have hg_dom : g ∈ M.toPMap.domain := (Lp.memLp g'.toLp).ae_eq hae
    refine ⟨hg_dom, TransversePhotonSpace.ext_ae ?_⟩
    filter_upwards [transverseMultOp_coeFn_ae d hm ⟨g, hg_dom⟩, hae] with k h1 h2
    exact h1.trans h2.symm
  refine ⟨fun f hf => ?_, fun f₁ f₂ h12 => ?_⟩
  · have ⟨hg, _⟩ := hstep ⟨f, hf⟩
    have h := conjUnitary_mem (rotUnitary R) M.toPMap hg
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  · have ⟨hg, heq⟩ := hstep f₁
    let f₂' : (LinearPMap.conjUnitary (rotUnitary R) M.toPMap).domain := ⟨f₂.1, f₂.2⟩
    have hf₂'_eq : f₂' =
        ⟨rotUnitary R ((rotUnitary R).symm f₁.1), conjUnitary_mem (rotUnitary R) M.toPMap hg⟩ :=
      Subtype.ext (h12.symm.trans (LinearIsometryEquiv.apply_symm_apply _ _).symm)
    have hconj : LinearPMap.conjUnitary (rotUnitary R) M.toPMap f₂' =
        rotUnitary R (M.toPMap ⟨(rotUnitary R).symm f₁.1, hg⟩) :=
      (congrArg (LinearPMap.conjUnitary (rotUnitary R) M.toPMap) hf₂'_eq).trans
        (conjUnitary_apply (rotUnitary R) M.toPMap ⟨(rotUnitary R).symm f₁.1, hg⟩)
    change M.toPMap f₁ = LinearPMap.conjUnitary (rotUnitary R) M.toPMap f₂'
    rw [hconj, heq, LinearIsometryEquiv.apply_symm_apply]

theorem photonEnergyOp_rotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    SelfAdjointOperator.conjUnitary (rotUnitary R) (photonEnergyOp d) = photonEnergyOp d :=
  transverseMultOp_rotUnitary R continuous_norm.measurable fun k => (orthVecEquiv R).norm_map k

/-- Exact `O(d)` rotation invariance of the free field energy `H_f`:
`Γ(U_R) H_f Γ(U_R)⁻¹ = H_f`. -/
theorem Hf_rotUnitary {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (rotUnitary R)) (Hf d) = Hf d := by
  rw [Hf, dGamma_conjUnitary, photonEnergyOp_rotUnitary R]

/-- Dilation scaling of 1-homogeneous multiplication operators on `TransversePhotonSpace d`:
if `m(a • k) = a * m k` for `a > 0`, then `D_a M_m D_a⁻¹ = a • M_m`. -/
theorem transverseMultOp_dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a)
    {m : Vec d → ℝ} (hm : Measurable m) (hm_hom : ∀ k : Vec d, m (a • k) = a * m k) :
    SelfAdjointOperator.conjUnitary (dilateUnitary ha) (transverseMultOp d hm) =
      smulRealSelfAdjoint a ha (transverseMultOp d hm) := by
  let M := transverseMultOp d hm
  ext1
  symm
  refine isSelfAdjoint_eq_of_isSelfAdjoint_of_le
    (smulRealSelfAdjoint a ha M).isSelfAdjoint
    (SelfAdjointOperator.conjUnitary (dilateUnitary ha) M).isSelfAdjoint ?_
  have hstep : ∀ f : M.toPMap.domain,
      ∃ hg : (dilateUnitary ha).symm f.1 ∈ M.toPMap.domain,
        M.toPMap ⟨(dilateUnitary ha).symm f.1, hg⟩ =
          (a : ℂ) • (dilateUnitary ha).symm (M.toPMap f) := by
    intro f
    let h := M.toPMap f
    let g := (dilateUnitary ha).symm f.1
    let g' := (a : ℂ) • (dilateUnitary ha).symm h
    have hae : (g'.toLp : Vec d → VecC d) =ᵐ[volume] fun k => (m k : ℂ) • g.toLp k := by
      have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) (inv_pos.mpr ha).ne'
      have h1 := dilateUnitary_coeFn_ae (inv_pos.mpr ha) f.1
      have h2 := dilateUnitary_coeFn_ae (inv_pos.mpr ha) h
      have h3 := hqmp.ae_eq_comp (transverseMultOp_coeFn_ae d hm f)
      have hsm := Lp.coeFn_smul (a : ℂ) ((dilateUnitary ha).symm h).toLp
      filter_upwards [h1, h2, h3, hsm] with k hk1 hk2 hk3 hksm
      simp only [Function.comp_apply, Pi.smul_apply] at hk3 hksm
      change ((a : ℂ) • ((dilateUnitary ha).symm h).toLp) k = (m k : ℂ) • g.toLp k
      rw [hksm]
      change (a : ℂ) • (dilateUnitary (inv_pos.mpr ha) h).toLp k =
        (m k : ℂ) • (dilateUnitary (inv_pos.mpr ha) f.1).toLp k
      rw [hk2, hk1, hk3]
      have hm_inv : a * m (a⁻¹ • k) = m k := by
        rw [← hm_hom (a⁻¹ • k), smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      calc (a : ℂ) * ((a⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (m (a⁻¹ • k) : ℂ)
          = ((a * m (a⁻¹ • k) : ℝ) : ℂ) * ((a⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
        _ = (m k : ℂ) * ((a⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by rw [hm_inv]
    have hg_dom : g ∈ M.toPMap.domain := (Lp.memLp g'.toLp).ae_eq hae
    refine ⟨hg_dom, TransversePhotonSpace.ext_ae ?_⟩
    filter_upwards [transverseMultOp_coeFn_ae d hm ⟨g, hg_dom⟩, hae] with k h1 h2
    exact h1.trans h2.symm
  refine ⟨fun f hf => ?_, fun f₁ f₂ h12 => ?_⟩
  · have ⟨hg, _⟩ := hstep ⟨f, hf⟩
    have h := conjUnitary_mem (dilateUnitary ha) M.toPMap hg
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  · let f₁' : M.toPMap.domain := ⟨f₁.1, f₁.2⟩
    have ⟨hg, heq⟩ := hstep f₁'
    let f₂' : (LinearPMap.conjUnitary (dilateUnitary ha) M.toPMap).domain := ⟨f₂.1, f₂.2⟩
    have hf₂'_eq : f₂' =
        ⟨dilateUnitary ha ((dilateUnitary ha).symm f₁'.1),
          conjUnitary_mem (dilateUnitary ha) M.toPMap hg⟩ :=
      Subtype.ext (h12.symm.trans (LinearIsometryEquiv.apply_symm_apply _ _).symm)
    have hconj : LinearPMap.conjUnitary (dilateUnitary ha) M.toPMap f₂' =
        dilateUnitary ha (M.toPMap ⟨(dilateUnitary ha).symm f₁'.1, hg⟩) :=
      (congrArg (LinearPMap.conjUnitary (dilateUnitary ha) M.toPMap) hf₂'_eq).trans
        (conjUnitary_apply (dilateUnitary ha) M.toPMap ⟨(dilateUnitary ha).symm f₁'.1, hg⟩)
    change (a : ℂ) • M.toPMap f₁' = LinearPMap.conjUnitary (dilateUnitary ha) M.toPMap f₂'
    rw [hconj, heq, map_smul, LinearIsometryEquiv.apply_symm_apply]

theorem photonEnergyOp_dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (dilateUnitary ha) (photonEnergyOp d) =
      smulRealSelfAdjoint a ha (photonEnergyOp d) :=
  transverseMultOp_dilateUnitary ha continuous_norm.measurable fun k => by
    rw [norm_smul, Real.norm_of_nonneg ha.le]

theorem photonMomentumOp_dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (dilateUnitary ha) (photonMomentumOp d μ) =
      smulRealSelfAdjoint a ha (photonMomentumOp d μ) :=
  transverseMultOp_dilateUnitary ha (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) μ).measurable fun k => by
    simp [PiLp.smul_apply]

/-- Exact momentum dilation scaling of `H_f`: `Γ(D_a) H_f Γ(D_a)⁻¹ = a • H_f`. -/
theorem Hf_dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (dilateUnitary ha)) (Hf d) =
      smulRealSelfAdjoint a ha (Hf d) := by
  rw [Hf, dGamma_conjUnitary, photonEnergyOp_dilateUnitary ha, dGamma_smulReal ha]

/-- Exact momentum dilation scaling of `P_{f,μ}`: `Γ(D_a) P_{f,μ} Γ(D_a)⁻¹ = a • P_{f,μ}`. -/
theorem Pf_dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) (μ : Fin d) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (dilateUnitary ha)) (Pf d μ) =
      smulRealSelfAdjoint a ha (Pf d μ) := by
  rw [Pf, dGamma_conjUnitary, photonMomentumOp_dilateUnitary ha μ, dGamma_smulReal ha]

/-- Exact momentum dilation scaling of `P_f²`: `Γ(D_a) P_f² Γ(D_a)⁻¹ = a² • P_f²`. -/
theorem PfSq_dilateUnitary {d : ℕ} {a : ℝ} (ha : 0 < a) :
    SelfAdjointOperator.conjUnitary (secondQuantUnitary (dilateUnitary (d := d) ha)) (PfSq d) =
      smulRealSelfAdjoint (a ^ 2) (sq_pos_of_pos ha) (PfSq d) := by
  let U := secondQuantUnitary (dilateUnitary (d := d) ha)
  have hdom_dil : ∀ ψ : FockSpace (TransversePhotonSpace d),
      ψ ∈ (pfSqForm d).domain ↔ U.symm ψ ∈ (pfSqForm d).domain := by
    intro ψ
    change ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain ↔
      U.symm ψ ∈ ⨅ μ : Fin d, (Pf d μ).toPMap.domain
    rw [mem_iInf_submodule, mem_iInf_submodule]
    refine forall_congr' fun μ => ?_
    have hdom_eq : (Pf d μ).toPMap.domain =
        (LinearPMap.conjUnitary U (Pf d μ).toPMap).domain := by
      have h := congrArg (fun S : SelfAdjointOperator _ => S.toPMap.domain)
        (Pf_dilateUnitary (d := d) ha μ)
      exact h.symm
    conv_lhs => rw [hdom_eq]
    constructor
    · intro h
      rcases Submodule.mem_map.mp h with ⟨φ, hφ, hφψ⟩
      have hEq : U.symm ψ = φ := by rw [← hφψ]; exact U.symm_apply_apply φ
      rwa [hEq]
    · intro h
      have h' := conjUnitary_mem U (Pf d μ).toPMap h
      rwa [U.apply_symm_apply] at h'
  have heval_dil : ∀ ψ : (pfSqForm d).domain,
      (pfSqForm d).eval ⟨U.symm ψ.1, (hdom_dil ψ.1).mp ψ.2⟩ = a ^ 2 * (pfSqForm d).eval ψ := by
    intro ψ
    have hl := sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap)
      ⟨U.symm ψ.1, (hdom_dil ψ.1).mp ψ.2⟩
    have hr := sumSqForm_eval (fun μ : Fin d => (Pf d μ).toPMap) ⟨ψ.1, ψ.2⟩
    refine hl.trans (Eq.trans ?_ (congrArg (a ^ 2 * ·) hr.symm))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have heq : LinearPMap.conjUnitary U (Pf d μ).toPMap =
        (smulRealSelfAdjoint a ha (Pf d μ)).toPMap :=
      congrArg SelfAdjointOperator.toPMap (Pf_dilateUnitary (d := d) ha μ)
    have hmem_c : ψ.1 ∈ (LinearPMap.conjUnitary U (Pf d μ).toPMap).domain := by
      rw [congrArg LinearPMap.domain heq]
      exact (mem_iInf_submodule _ _).mp ψ.2 μ
    have hmem_sym : U.symm ψ.1 ∈ (Pf d μ).toPMap.domain := by
      rcases Submodule.mem_map.mp hmem_c with ⟨φ, hφ, hφψ⟩
      have hEq : U.symm ψ.1 = φ := by rw [← hφψ]; exact U.symm_apply_apply φ
      rwa [hEq]
    have happly : LinearPMap.conjUnitary U (Pf d μ).toPMap ⟨ψ.1, hmem_c⟩ =
        (a : ℂ) • (Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩ :=
      linearPMap_eq_apply heq hmem_c ((mem_iInf_submodule _ _).mp ψ.2 μ)
    have hsub : (⟨ψ.1, hmem_c⟩ : (LinearPMap.conjUnitary U (Pf d μ).toPMap).domain) =
        ⟨U (U.symm ψ.1), conjUnitary_mem U (Pf d μ).toPMap hmem_sym⟩ :=
      Subtype.ext (U.apply_symm_apply ψ.1).symm
    have hU : LinearPMap.conjUnitary U (Pf d μ).toPMap ⟨ψ.1, hmem_c⟩ =
        U ((Pf d μ).toPMap ⟨U.symm ψ.1, hmem_sym⟩) :=
      (congrArg (LinearPMap.conjUnitary U (Pf d μ).toPMap) hsub).trans
        (conjUnitary_apply U (Pf d μ).toPMap ⟨U.symm ψ.1, hmem_sym⟩)
    rw [hU] at happly
    have hnorm : ‖(Pf d μ).toPMap ⟨U.symm ψ.1, hmem_sym⟩‖ =
        a * ‖(Pf d μ).toPMap ⟨ψ.1, (mem_iInf_submodule _ _).mp ψ.2 μ⟩‖ := by
      rw [← U.norm_map, happly, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [hnorm, mul_pow]
  exact toSelfAdjointOperator_conjUnitary_smul U (sq_pos_of_pos ha)
    (pfSqForm_isClosed d) (pfSqForm_dense_domain d)
    (pfSqForm_isClosed d) (pfSqForm_dense_domain d) hdom_dil heval_dil

end ConcretePhotonOperators

end PauliFierzUV.Foundations.Fock
