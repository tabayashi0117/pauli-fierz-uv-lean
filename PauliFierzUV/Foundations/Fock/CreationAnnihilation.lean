import Mathlib.LinearAlgebra.LinearPMap
import PauliFierzUV.Foundations.Fock.Basic

/-!
# Creation, Annihilation, Total Annihilation, and Field Operators on Bosonic Fock Space

This module constructs the bosonic creation and annihilation operators on `FockSpace ℌ`:

* Sector-level bounded operators `createSector n f : SymHilbert n ℌ →L[ℂ] SymHilbert (n + 1) ℌ`
  and `annihilateSector n f := ContinuousLinearMap.adjoint (createSector n f)`, together with the
  exact factorization `annihilateSector n f = √(n + 1) • (contractLeft f ∘ SymHilbert.splitHead n)`
  and the exact sector-level canonical commutation relations (CCR).
* The maximal creation/annihilation domain `createDomain f` (which is simultaneously the maximal
  domain of both `a(f)` and `a*(f)` by the sector CCR), containing `finiteParticle ℌ`, the
  number-form domain `numFormDomain ℌ = D(N^{1/2})`, and all exponential vectors `expVec g`.
* Unbounded operators (`LinearPMap`):
  - `create f` (`a*(f)`, `ℂ`-linear in `f`)
  - `annihilate f` (`a(f)`, `ℂ`-antilinear in `f`)
  - `totalAnnihilate` (`𝔟 : FockSpace ℌ →ₗ.[ℂ] HilbertTensor ℌ (FockSpace ℌ)` on `numFormDomain ℌ`)
  - `fieldOp f` (`Φ(f) = a*(f) + a(f)`, without `1/√2`)
  - `segalField f` (`φ(f) = (√2)⁻¹ • Φ(f)`)
  - `conjField f` (`B_f = a*(f) - a(f)`)
* CCR, `N^{1/2}`-bounds, sharp field-operator norm bounds (`‖Φ(f)ψ‖² ≤ 4‖a(f)ψ‖² + 2‖f‖²‖ψ‖²`),
  eigenvalue identity `a(f) Exp(g) = ⟪f, g⟫ Exp(g)`, `𝔟 Exp(g) = g ⊗̂ Exp(g)`, and unitary
  covariance `Γ(U) Φ(f) Γ(U)⁻¹ = Φ(U f)` including field reflection `Γ(-1) Φ(f) Γ(-1) = -Φ(f)`.
-/

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal TensorProduct
open Filter Topology UniformSpace PauliFierzUV.Foundations.Operators

universe u v

namespace PauliFierzUV.Foundations.Fock

/-! ### Polarization extensionality on `SymHilbert n ℌ` -/

section ExtSymPow

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

/-- Two continuous linear maps out of `SymHilbert n ℌ` agree if they agree on all symmetric powers
`SymHilbert.symPow n v`. -/
theorem ext_symPow {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : SymHilbert n ℌ →L[ℂ] E}
    (h : ∀ v : ℌ, f (SymHilbert.symPow n v) = g (SymHilbert.symPow n v)) : f = g := by
  refine SymHilbert.ext_symTprod fun x => ?_
  have hpol := polarization_symTprod x
  have hf := congrArg f hpol
  have hg := congrArg g hpol
  simp only [map_sum, map_smul] at hf hg
  have heq : (Nat.factorial n : ℂ) • f (SymHilbert.symTprod x) =
      (Nat.factorial n : ℂ) • g (SymHilbert.symTprod x) := by
    rw [← hf, ← hg]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h]
  have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact smul_right_injective E hne heq

/-- Two vectors in `SymHilbert n ℌ` are equal if they have equal inner products with all symmetric
powers `SymHilbert.symPow n v`. -/
theorem eq_of_inner_symPow_right {n : ℕ} {u w : SymHilbert n ℌ}
    (h : ∀ v : ℌ, ⟪u, SymHilbert.symPow n v⟫_ℂ = ⟪w, SymHilbert.symPow n v⟫_ℂ) : u = w := by
  have hclm : innerSL ℂ u = innerSL ℂ w := ext_symPow h
  have hdiff : ⟪u - w, u - w⟫_ℂ = 0 := by
    rw [inner_sub_left]
    have h1 := congrArg (fun k => k (u - w)) hclm
    simp only [innerSL_apply_apply] at h1
    rw [h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

end ExtSymPow

/-! ### Left contraction on `HilbertTensor ℌ E` -/

section ContractLeft

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Canonical unitary identification `HilbertTensor ℂ E ≃ₗᵢ[ℂ] E` sending `c ⊗̂ v ↦ c • v`. -/
def leftScalarEquiv (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    HilbertTensor ℂ E ≃ₗᵢ[ℂ] E := by
  let ePre : (ℂ ⊗[ℂ] E) →ₗᵢ[ℂ] E :=
    { toLinearMap := (TensorProduct.lid ℂ E).toLinearMap
      norm_map' := fun t => by
        change ‖TensorProduct.lid ℂ E t‖ = ‖t‖
        have hinner : ∀ a b : ℂ ⊗[ℂ] E,
            ⟪TensorProduct.lid ℂ E a, TensorProduct.lid ℂ E b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => by
          induction a using TensorProduct.inductionOn with
          | tmul c₁ v₁ =>
            induction b using TensorProduct.inductionOn with
            | tmul c₂ v₂ =>
              simp only [TensorProduct.lid_tmul, inner_smul_left, inner_smul_right,
                TensorProduct.inner_tmul, RCLike.inner_apply]
              ring
            | add b₁ b₂ h₁ h₂ =>
              rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
          | add a₁ a₂ h₁ h₂ =>
            rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
        have hsq : ‖TensorProduct.lid ℂ E t‖ ^ 2 = ‖t‖ ^ 2 := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner t t]
        nlinarith [norm_nonneg (TensorProduct.lid ℂ E t), norm_nonneg t] }
  refine LinearIsometryEquiv.ofSurjective (linearIsometryFromCompletion ePre) fun v => ?_
  refine ⟨tmulHilbert (1 : ℂ) v, ?_⟩
  change linearIsometryFromCompletion ePre ((1 ⊗ₜ[ℂ] v : ℂ ⊗[ℂ] E) : HilbertTensor ℂ E) = v
  rw [linearIsometryFromCompletion_coe]
  change (1 : ℂ) • v = v
  exact one_smul ℂ v

@[simp]
lemma leftScalarEquiv_tmulHilbert [CompleteSpace E] (c : ℂ) (v : E) :
    leftScalarEquiv E (tmulHilbert c v) = c • v := by
  change linearIsometryFromCompletion _ ((c ⊗ₜ[ℂ] v : ℂ ⊗[ℂ] E) : HilbertTensor ℂ E) = c • v
  rw [linearIsometryFromCompletion_coe]
  exact TensorProduct.lid_tmul v c

/-- Left contraction `g ⊗̂ v ↦ ⟪f, g⟫_ℂ • v` on `HilbertTensor ℌ E`. -/
def contractLeft [CompleteSpace E] (f : ℌ) : HilbertTensor ℌ E →L[ℂ] E :=
  (leftScalarEquiv E).toLinearIsometry.toContinuousLinearMap.comp
    (HilbertTensor.rTensor E (innerSL ℂ f))

@[simp]
lemma contractLeft_tmulHilbert [CompleteSpace E] (f g : ℌ) (v : E) :
    contractLeft f (tmulHilbert g v) = ⟪f, g⟫_ℂ • v := by
  simp [contractLeft]

lemma norm_contractLeft_le [CompleteSpace E] (f : ℌ) :
    ‖contractLeft (E := E) f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z => ?_
  change ‖leftScalarEquiv E (HilbertTensor.rTensor E (innerSL ℂ f) z)‖ ≤ ‖f‖ * ‖z‖
  rw [(leftScalarEquiv E).norm_map]
  calc ‖HilbertTensor.rTensor E (innerSL ℂ f) z‖
      ≤ ‖HilbertTensor.rTensor E (innerSL ℂ f)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖innerSL ℂ f‖ * ‖ContinuousLinearMap.id ℂ E‖) * ‖z‖ := by
        gcongr
        exact HilbertTensor.norm_mapCLM_le _ _
    _ ≤ (‖f‖ * 1) * ‖z‖ := by
        gcongr
        · exact (innerSL_apply_norm (𝕜 := ℂ) f).le
        · exact ContinuousLinearMap.norm_id_le
    _ = ‖f‖ * ‖z‖ := by ring

lemma contractLeft_add [CompleteSpace E] (f₁ f₂ : ℌ) :
    contractLeft (E := E) (f₁ + f₂) = contractLeft (E := E) f₁ + contractLeft (E := E) f₂ := by
  ext z
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (contractLeft (E := E) (f₁ + f₂)).continuous
      (contractLeft (E := E) f₁ + contractLeft (E := E) f₂).continuous
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g v =>
      change contractLeft (E := E) (f₁ + f₂) (tmulHilbert g v) =
        contractLeft (E := E) f₁ (tmulHilbert g v) + contractLeft (E := E) f₂ (tmulHilbert g v)
      simp [inner_add_left, add_smul]
    | add a b ha hb =>
      change contractLeft (E := E) (f₁ + f₂) ((a + b : ℌ ⊗[ℂ] E) : HilbertTensor ℌ E) =
        (contractLeft (E := E) f₁ + contractLeft (E := E) f₂)
          ((a + b : ℌ ⊗[ℂ] E) : HilbertTensor ℌ E)
      rw [Completion.coe_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb

lemma contractLeft_smul [CompleteSpace E] (c : ℂ) (f : ℌ) :
    contractLeft (E := E) (c • f) = (starRingEnd ℂ c) • contractLeft (E := E) f := by
  ext z
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (contractLeft (E := E) (c • f)).continuous
      ((starRingEnd ℂ c) • contractLeft (E := E) f).continuous
  | ih w =>
    induction w using TensorProduct.inductionOn with
    | tmul g v =>
      change contractLeft (E := E) (c • f) (tmulHilbert g v) =
        (starRingEnd ℂ c) • contractLeft (E := E) f (tmulHilbert g v)
      simp [inner_smul_left, smul_smul]
    | add a b ha hb =>
      change contractLeft (E := E) (c • f) ((a + b : ℌ ⊗[ℂ] E) : HilbertTensor ℌ E) =
        ((starRingEnd ℂ c) • contractLeft (E := E) f)
          ((a + b : ℌ ⊗[ℂ] E) : HilbertTensor ℌ E)
      rw [Completion.coe_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb

end ContractLeft

/-! ### Sector creation and annihilation operators -/

section SectorOps

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable {ℌ₁ : Type u} {ℌ₂ : Type v}
variable [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
variable [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]

/-- Sector creation operator `a*_n(f) : SymHilbert n ℌ →L[ℂ] SymHilbert (n + 1) ℌ`,
given by `a*_n(f) ψ = √(n + 1) • P_sym (f ⊗ ψ)`. -/
def createSector (n : ℕ) (f : ℌ) : SymHilbert n ℌ →L[ℂ] SymHilbert (n + 1) ℌ :=
  (Real.sqrt (n + 1 : ℝ) : ℂ) •
    ((SymHilbert.ofTensor (n + 1)).comp
      ((TensorPowerHilbert.insertLeft n f).comp (SymHilbert.toTensor n).toContinuousLinearMap))

lemma createSector_symTprod (n : ℕ) (f : ℌ) (x : Fin n → ℌ) :
    createSector n f (SymHilbert.symTprod x) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.symTprod (Fin.cons f x) := by
  change (Real.sqrt (n + 1 : ℝ) : ℂ) •
      SymHilbert.ofTensor (n + 1)
        (TensorPowerHilbert.insertLeft n f (symProj n ℌ (TensorPowerHilbert.tprodH x))) = _
  congr 1
  rw [symProj_apply, map_smul, map_sum, map_smul, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      SymHilbert.ofTensor (n + 1)
        (TensorPowerHilbert.insertLeft n f
          (permUnitary n ℌ σ (TensorPowerHilbert.tprodH x))) =
      SymHilbert.symTprod (Fin.cons f x) := fun σ => by
    rw [permUnitary_tprodH, TensorPowerHilbert.insertLeft_tprodH]
    change SymHilbert.symTprod (Fin.cons f (x ∘ σ.symm)) = SymHilbert.symTprod (Fin.cons f x)
    have hcomp : Fin.cons f (x ∘ σ.symm) = (Fin.cons f x) ∘ extendPerm σ.symm := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hcomp]
    exact SymHilbert.symTprod_perm (extendPerm σ.symm) (Fin.cons f x)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

@[simp]
lemma createSector_symPow (n : ℕ) (f : ℌ) :
    createSector n f (SymHilbert.symPow n f) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.symPow (n + 1) f := by
  rw [← SymHilbert.symTprod_const n f, createSector_symTprod, ← SymHilbert.symTprod_const (n + 1) f]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

lemma createSector_add (n : ℕ) (f₁ f₂ : ℌ) :
    createSector n (f₁ + f₂) = createSector n f₁ + createSector n f₂ := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [add_apply, createSector_symTprod]
  rw [← smul_add]
  congr 1
  change SymHilbert.ofTensor (n + 1)
      (TensorPowerHilbert.ofPre (n + 1) (TensorPowerPre.tprod (Fin.cons (f₁ + f₂) x))) =
    SymHilbert.ofTensor (n + 1)
      (TensorPowerHilbert.ofPre (n + 1) (TensorPowerPre.tprod (Fin.cons f₁ x))) +
    SymHilbert.ofTensor (n + 1)
      (TensorPowerHilbert.ofPre (n + 1) (TensorPowerPre.tprod (Fin.cons f₂ x)))
  rw [← map_add, ← map_add]
  congr 2
  let y : Fin (n + 1) → ℌ := Fin.cons f₁ x
  have h1 : Fin.cons (f₁ + f₂) x = Function.update y 0 (f₁ + f₂) := by
    funext i; cases i using Fin.cases <;> simp [y]
  have h2 : Fin.cons f₁ x = Function.update y 0 f₁ := by
    funext i; cases i using Fin.cases <;> simp [y]
  have h3 : Fin.cons f₂ x = Function.update y 0 f₂ := by
    funext i; cases i using Fin.cases <;> simp [y]
  rw [h1, MultilinearMap.map_update_add, ← h2, ← h3]

lemma createSector_smul (n : ℕ) (c : ℂ) (f : ℌ) :
    createSector n (c • f) = c • createSector n f := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [smul_apply, createSector_symTprod]
  rw [smul_comm]
  congr 1
  change SymHilbert.ofTensor (n + 1)
      (TensorPowerHilbert.ofPre (n + 1) (TensorPowerPre.tprod (Fin.cons (c • f) x))) =
    c • SymHilbert.ofTensor (n + 1)
      (TensorPowerHilbert.ofPre (n + 1) (TensorPowerPre.tprod (Fin.cons f x)))
  rw [← map_smul, ← map_smul]
  congr 2
  let y : Fin (n + 1) → ℌ := Fin.cons f x
  have h1 : Fin.cons (c • f) x = Function.update y 0 (c • f) := by
    funext i; cases i using Fin.cases <;> simp [y]
  have h2 : Fin.cons f x = Function.update y 0 f := by
    funext i; cases i using Fin.cases <;> simp [y]
  rw [h1, MultilinearMap.map_update_smul, ← h2]

theorem norm_createSector_le (n : ℕ) (f : ℌ) :
    ‖createSector n f‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  change ‖(Real.sqrt (n + 1 : ℝ) : ℂ) •
    SymHilbert.ofTensor (n + 1) (TensorPowerHilbert.insertLeft n f (SymHilbert.toTensor n ψ))‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : ‖SymHilbert.ofTensor (n + 1)
      (TensorPowerHilbert.insertLeft n f (SymHilbert.toTensor n ψ))‖ ≤
      ‖TensorPowerHilbert.insertLeft n f (SymHilbert.toTensor n ψ)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (SymHilbert.norm_ofTensor_le (n + 1)))
  rw [TensorPowerHilbert.norm_insertLeft_apply, (SymHilbert.toTensor n).norm_map] at h1
  calc Real.sqrt (n + 1 : ℝ) * ‖SymHilbert.ofTensor (n + 1)
          (TensorPowerHilbert.insertLeft n f (SymHilbert.toTensor n ψ))‖
      ≤ Real.sqrt (n + 1 : ℝ) * (‖f‖ * ‖ψ‖) := by gcongr
    _ = (Real.sqrt (n + 1 : ℝ) * ‖f‖) * ‖ψ‖ := by ring

/-- Sector annihilation operator `a_n(f) = (a*_n(f))† : SymHilbert (n + 1) ℌ →L[ℂ] SymHilbert n ℌ`. -/
def annihilateSector (n : ℕ) (f : ℌ) : SymHilbert (n + 1) ℌ →L[ℂ] SymHilbert n ℌ :=
  ContinuousLinearMap.adjoint (createSector n f)

@[simp]
lemma annihilateSector_adjoint (n : ℕ) (f : ℌ) :
    ContinuousLinearMap.adjoint (annihilateSector n f) = createSector n f :=
  ContinuousLinearMap.adjoint_adjoint (createSector n f)

lemma inner_createSector_left (n : ℕ) (f : ℌ) (u : SymHilbert n ℌ) (v : SymHilbert (n + 1) ℌ) :
    ⟪createSector n f u, v⟫_ℂ = ⟪u, annihilateSector n f v⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (createSector n f) u v).symm

lemma inner_createSector_right (n : ℕ) (f : ℌ) (v : SymHilbert (n + 1) ℌ) (u : SymHilbert n ℌ) :
    ⟪v, createSector n f u⟫_ℂ = ⟪annihilateSector n f v, u⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_left (createSector n f) u v).symm

lemma norm_annihilateSector_le (n : ℕ) (f : ℌ) :
    ‖annihilateSector n f‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ := by
  rw [annihilateSector, LinearIsometryEquiv.norm_map]
  exact norm_createSector_le n f

lemma annihilateSector_add (n : ℕ) (f₁ f₂ : ℌ) :
    annihilateSector n (f₁ + f₂) = annihilateSector n f₁ + annihilateSector n f₂ := by
  simp [annihilateSector, createSector_add, map_add]

lemma annihilateSector_smul (n : ℕ) (c : ℂ) (f : ℌ) :
    annihilateSector n (c • f) = (starRingEnd ℂ c) • annihilateSector n f := by
  simp [annihilateSector, createSector_smul, map_smulₛₗ]

@[simp]
lemma annihilateSector_symPow (n : ℕ) (f g : ℌ) :
    annihilateSector n f (SymHilbert.symPow (n + 1) g) =
      ((Real.sqrt (n + 1 : ℝ) : ℂ) * ⟪f, g⟫_ℂ) • SymHilbert.symPow n g := by
  refine eq_of_inner_symPow_right fun h => ?_
  have hcr : createSector n f (SymHilbert.symPow n h) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.symTprod (Fin.cons f (fun _ : Fin n => h)) := by
    rw [← SymHilbert.symTprod_const n h, createSector_symTprod]
  rw [← inner_createSector_right, hcr, inner_smul_right, SymHilbert.symTprod,
    SymHilbert.inner_ofTensor_right, SymHilbert.toTensor_symPow,
    TensorPowerHilbert.inner_tprodH, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [inner_smul_left, SymHilbert.inner_symPow, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- Exact factorization of sector annihilation through head-splitting:
`a_n(f) = √(n + 1) • (contractLeft f ∘ SymHilbert.splitHead n)`. -/
theorem annihilateSector_eq_contractLeft_splitHead (n : ℕ) (f : ℌ) :
    annihilateSector n f =
      (Real.sqrt (n + 1 : ℝ) : ℂ) •
        (contractLeft f).comp (SymHilbert.splitHead n ℌ).toContinuousLinearMap := by
  refine ext_symPow fun g => ?_
  simp only [annihilateSector_symPow, smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, SymHilbert.splitHead_symPow,
    contractLeft_tmulHilbert, smul_smul]

/-! #### Exact sector-level canonical commutation relations (CCR) -/

private lemma card_perm_fix_zero (n : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0).card = Nat.factorial n := by
  rw [show Nat.factorial n = Fintype.card (Equiv.Perm (Fin n)) by
    rw [Fintype.card_perm, Fintype.card_fin]]
  symm
  refine Finset.card_bij (fun τ _ => extendPerm τ) ?_ ?_ ?_
  · intro τ _
    simp [extendPerm]
  · intro τ₁ _ τ₂ _ heq
    apply Equiv.ext
    intro j
    have h := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ j.succ) heq
    simpa [extendPerm] using h
  · intro σ hσ
    have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
    have h0' : σ.symm 0 = 0 := by
      apply σ.injective
      rw [Equiv.apply_symm_apply, h0]
    let toF : Fin n → Fin n := fun j =>
      (σ j.succ).pred (fun h => Fin.succ_ne_zero j (σ.injective (h.trans h0.symm)))
    let invF : Fin n → Fin n := fun j =>
      (σ.symm j.succ).pred (fun h => Fin.succ_ne_zero j (σ.symm.injective (h.trans h0'.symm)))
    let τ : Equiv.Perm (Fin n) :=
      { toFun := toF
        invFun := invF
        left_inv := fun j => by
          dsimp [toF, invF]
          apply Fin.succ_injective
          rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
        right_inv := fun j => by
          dsimp [toF, invF]
          apply Fin.succ_injective
          rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    apply Equiv.ext
    intro i
    cases i using Fin.cases with
    | zero => simp [extendPerm, h0]
    | succ j =>
      dsimp [extendPerm, τ, toF]
      exact Fin.succ_pred _ _

private lemma card_perm_not_fix_zero (m : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) => σ 0 ≠ 0).card =
      (m + 1) * Nat.factorial (m + 1) := by
  have htot :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) => σ 0 = 0).card +
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) => σ 0 ≠ 0).card =
      (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext σ
    simp [em]
  rw [card_perm_fix_zero (m + 1), Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    show (m + 2).factorial = (m + 2) * (m + 1).factorial from Nat.factorial_succ (m + 1)] at htot
  have h1 : (m + 2) * Nat.factorial (m + 1) =
      Nat.factorial (m + 1) + (m + 1) * Nat.factorial (m + 1) := by ring
  rw [h1] at htot
  exact Nat.add_left_cancel htot

/-- Exact inner product of two created symmetric-power states on sector `0`. -/
theorem inner_createSector_symPow_zero (f g h k : ℌ) :
    ⟪createSector 0 f (SymHilbert.symPow 0 h), createSector 0 g (SymHilbert.symPow 0 k)⟫_ℂ =
      ⟪f, g⟫_ℂ := by
  rw [← SymHilbert.symTprod_const 0 h, ← SymHilbert.symTprod_const 0 k,
    createSector_symTprod, createSector_symTprod, inner_smul_left, inner_smul_right,
    SymHilbert.inner_symTprod]
  simp

/-- Exact inner product of two created symmetric-power states on sector `m + 1`. -/
theorem inner_createSector_symPow_succ (m : ℕ) (f g h k : ℌ) :
    ⟪createSector (m + 1) f (SymHilbert.symPow (m + 1) h),
      createSector (m + 1) g (SymHilbert.symPow (m + 1) k)⟫_ℂ =
      ⟪f, g⟫_ℂ * ⟪h, k⟫_ℂ ^ (m + 1) +
        ((m + 1 : ℕ) : ℂ) * ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ * ⟪h, k⟫_ℂ ^ m := by
  rw [← SymHilbert.symTprod_const (m + 1) h, ← SymHilbert.symTprod_const (m + 1) k,
    createSector_symTprod, createSector_symTprod, inner_smul_left, inner_smul_right,
    SymHilbert.inner_symTprod]
  have hsqrt : (starRingEnd ℂ) (Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℂ) *
      (Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℂ) = ((m + 2 : ℕ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_cast
  let x : Fin (m + 2) → ℌ := Fin.cons f (fun _ : Fin (m + 1) => h)
  let y : Fin (m + 2) → ℌ := Fin.cons g (fun _ : Fin (m + 1) => k)
  have hsum : ∑ σ : Equiv.Perm (Fin (m + 2)), ∏ i : Fin (m + 2), ⟪x i, y (σ i)⟫_ℂ =
      (Nat.factorial (m + 1) : ℂ) * (⟪f, g⟫_ℂ * ⟪h, k⟫_ℂ ^ (m + 1)) +
        (((m + 1) * Nat.factorial (m + 1) : ℕ) : ℂ) *
          (⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ * ⟪h, k⟫_ℂ ^ m) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin (m + 2)) => σ 0 = 0)]
    congr 1
    · have hfix : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ 0 = 0),
          ∏ i : Fin (m + 2), ⟪x i, y (σ i)⟫_ℂ = ⟪f, g⟫_ℂ * ⟪h, k⟫_ℂ ^ (m + 1) := by
        intro σ hσ
        have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
        rw [Fin.prod_univ_succ]
        have hx0 : x 0 = f := rfl
        have hy0 : y (σ 0) = g := by rw [h0]; rfl
        rw [hx0, hy0]
        congr 1
        have hsucc : ∀ j : Fin (m + 1), ⟪x j.succ, y (σ j.succ)⟫_ℂ = ⟪h, k⟫_ℂ := fun j => by
          have hne : σ j.succ ≠ 0 := fun h' => Fin.succ_ne_zero j (σ.injective (h'.trans h0.symm))
          obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hne
          rw [← hr]
          rfl
        simp_rw [hsucc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hfix, Finset.sum_const, card_perm_fix_zero (m + 1),
        ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
    · have hnot : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ 0 ≠ 0),
          ∏ i : Fin (m + 2), ⟪x i, y (σ i)⟫_ℂ = ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ * ⟪h, k⟫_ℂ ^ m := by
        intro σ hσ
        have h0 : σ 0 ≠ 0 := (Finset.mem_filter.mp hσ).2
        rw [Fin.prod_univ_succ]
        obtain ⟨r₀, hr₀⟩ := Fin.exists_succ_eq_of_ne_zero h0
        have hx0 : x 0 = f := rfl
        have hy0 : y (σ 0) = k := by rw [← hr₀]; rfl
        rw [hx0, hy0]
        have hsym0 : σ.symm 0 ≠ 0 := fun h' =>
          h0 (by simpa [h'] using Equiv.apply_symm_apply σ 0)
        obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq_of_ne_zero hsym0
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) => ⟪x j.succ, y (σ j.succ)⟫_ℂ)
          (Finset.mem_univ j₀)]
        have hj0_eq : ⟪x j₀.succ, y (σ j₀.succ)⟫_ℂ = ⟪h, g⟫_ℂ := by
          have hσj0 : σ j₀.succ = 0 := by rw [hj₀, Equiv.apply_symm_apply]
          rw [hσj0]
          rfl
        have hother : ∀ j ∈ Finset.univ.erase j₀, ⟪x j.succ, y (σ j.succ)⟫_ℂ = ⟪h, k⟫_ℂ := by
          intro j hj
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hne : σ j.succ ≠ 0 := by
            intro h'
            have h1 : j.succ = σ.symm 0 := by rw [← h', Equiv.symm_apply_apply]
            exact hjne (Fin.succ_injective _ (h1.trans hj₀.symm))
          obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hne
          rw [← hr]
          rfl
        rw [hj0_eq, Finset.prod_congr rfl hother, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        simp only [Nat.add_sub_cancel]
        ring
      rw [Finset.sum_congr rfl hnot, Finset.sum_const, card_perm_not_fix_zero m,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
  change (starRingEnd ℂ) (Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℂ) *
      ((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℂ) *
        (((Nat.factorial (m + 2) : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin (m + 2)),
          ∏ i : Fin (m + 2), ⟪x i, y (σ i)⟫_ℂ)) = _
  rw [← mul_assoc, hsqrt, hsum, Nat.factorial_succ]
  have hm2 : ((m : ℂ) + 1 + 1) ≠ 0 := by norm_cast
  have hm1f : (Nat.factorial (m + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hm2, hm1f]
  ring

/-- Sector CCR on the vacuum sector `n = 0`: `a_0(f) a*_0(g) = ⟪f, g⟫_ℂ • id`. -/
theorem sector_ccr_zero (f g : ℌ) :
    (annihilateSector 0 f).comp (createSector 0 g) =
      ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ (SymHilbert 0 ℌ) := by
  refine ext_symPow fun k => ?_
  refine eq_of_inner_symPow_right fun h => ?_
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_right, SymHilbert.inner_symPow, pow_zero, mul_one]
  rw [← inner_createSector_left]
  exact inner_createSector_symPow_zero f g h k

/-- Sector CCR on sector `n = m + 1`: `a_{m+1}(f) a*_{m+1}(g) - a*_m(g) a_m(f) = ⟪f, g⟫_ℂ • id`. -/
theorem sector_ccr_succ (m : ℕ) (f g : ℌ) :
    (annihilateSector (m + 1) f).comp (createSector (m + 1) g) -
        (createSector m g).comp (annihilateSector m f) =
      ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ (SymHilbert (m + 1) ℌ) := by
  refine ext_symPow fun k => ?_
  refine eq_of_inner_symPow_right fun h => ?_
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, inner_smul_right, SymHilbert.inner_symPow]
  rw [← inner_createSector_left, inner_createSector_symPow_succ,
    inner_createSector_right, annihilateSector_symPow, annihilateSector_symPow,
    inner_smul_left, inner_smul_right, SymHilbert.inner_symPow]
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hsq : ((Real.sqrt (m + 1 : ℝ) : ℂ) * (Real.sqrt (m + 1 : ℝ) : ℂ)) = ((m + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_cast
  calc ⟪f, g⟫_ℂ * ⟪h, k⟫_ℂ ^ (m + 1) + ((m + 1 : ℕ) : ℂ) * ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ * ⟪h, k⟫_ℂ ^ m -
        ((Real.sqrt (m + 1 : ℝ) : ℂ) * ⟪h, g⟫_ℂ * ((Real.sqrt (m + 1 : ℝ) : ℂ) * ⟪f, k⟫_ℂ *
          ⟪h, k⟫_ℂ ^ m))
      = ⟪f, g⟫_ℂ * ⟪h, k⟫_ℂ ^ (m + 1) + ((m + 1 : ℕ) : ℂ) * ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ * ⟪h, k⟫_ℂ ^ m -
          ((Real.sqrt (m + 1 : ℝ) : ℂ) * (Real.sqrt (m + 1 : ℝ) : ℂ)) * ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ *
            ⟪h, k⟫_ℂ ^ m := by ring
    _ = ⟪f, g⟫_ℂ * ⟪h, k⟫_ℂ ^ (m + 1) := by rw [hsq]; ring

/-- Exact norm-squared identity on sector `0`: `‖a*_0(f) u‖² = ‖f‖² ‖u‖²`. -/
theorem norm_createSector_zero_sq (f : ℌ) (u : SymHilbert 0 ℌ) :
    ‖createSector 0 f u‖ ^ 2 = ‖f‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_createSector_left]
  have h := congrArg (fun T => T u) (sector_ccr_zero f f)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  change (((‖f‖ : ℂ) ^ 2) * ((‖u‖ : ℂ) ^ 2)).re = ‖f‖ ^ 2 * ‖u‖ ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact norm-squared identity on sector `m + 1`:
`‖a*_{m+1}(f) u‖² = ‖a_m(f) u‖² + ‖f‖² ‖u‖²`. -/
theorem norm_createSector_succ_sq (m : ℕ) (f : ℌ) (u : SymHilbert (m + 1) ℌ) :
    ‖createSector (m + 1) f u‖ ^ 2 = ‖annihilateSector m f u‖ ^ 2 + ‖f‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_createSector_left]
  have h := congrArg (fun T => T u) (sector_ccr_succ m f f)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] at h
  have hEq : annihilateSector (m + 1) f (createSector (m + 1) f u) =
      createSector m f (annihilateSector m f u) + ⟪f, f⟫_ℂ • u := eq_add_of_sub_eq' h
  rw [hEq, inner_add_right, inner_smul_right, inner_createSector_right, map_add,
    ← norm_sq_eq_re_inner (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  congr 1
  change (((‖f‖ : ℂ) ^ 2) * ((‖u‖ : ℂ) ^ 2)).re = ‖f‖ ^ 2 * ‖u‖ ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Unitary covariance of `createSector` and `annihilateSector`. -/
lemma createSector_comp_mapUnitary (n : ℕ) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    (SymHilbert.mapUnitary (n + 1) U).toLinearIsometry.toContinuousLinearMap.comp
      (createSector n f) =
    (createSector n (U f)).comp
      (SymHilbert.mapUnitary n U).toLinearIsometry.toContinuousLinearMap := by
  refine SymHilbert.ext_symTprod fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, createSector_symTprod, map_smul]
  change (Real.sqrt (n + 1 : ℝ) : ℂ) •
      SymHilbert.map (n + 1) U.toLinearIsometry.toContinuousLinearMap
        (SymHilbert.symTprod (Fin.cons f x)) =
    createSector n (U f)
      (SymHilbert.map n U.toLinearIsometry.toContinuousLinearMap (SymHilbert.symTprod x))
  rw [SymHilbert.map_symTprod, SymHilbert.map_symTprod, createSector_symTprod]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

lemma annihilateSector_comp_mapUnitary (n : ℕ) (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) :
    (SymHilbert.mapUnitary n U).toLinearIsometry.toContinuousLinearMap.comp
      (annihilateSector n f) =
    (annihilateSector n (U f)).comp
      (SymHilbert.mapUnitary (n + 1) U).toLinearIsometry.toContinuousLinearMap := by
  refine ext_symPow fun g => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, annihilateSector_symPow, map_smul,
    SymHilbert.mapUnitary_symPow, LinearIsometryEquiv.inner_map_map]

end SectorOps

/-! ### Decomposition `HilbertTensor ℌ (FockSpace ℌ) ≃ₗᵢ lp (fun n => HilbertTensor ℌ (SymHilbert n ℌ)) 2` -/

section HilbertTensorFock

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]

private def sectorTensorIncl (n : ℕ) :
    HilbertTensor ℌ (SymHilbert n ℌ) →ₗᵢ[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
  HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ)) (sectorIncl n)

private lemma orthogonalFamily_sectorTensorIncl :
    OrthogonalFamily ℂ (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ))
      (sectorTensorIncl (ℌ := ℌ)) := by
  intro n m hnm u v
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_inner.comp ((sectorTensorIncl n).continuous.prodMk continuous_const))
      continuous_const
  | ih a =>
    induction a using TensorProduct.inductionOn with
    | tmul f x =>
      induction v using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (continuous_inner.comp (continuous_const.prodMk (sectorTensorIncl m).continuous))
          continuous_const
      | ih b =>
        induction b using TensorProduct.inductionOn with
        | tmul g y =>
          change ⟪sectorTensorIncl n (tmulHilbert f x), sectorTensorIncl m (tmulHilbert g y)⟫_ℂ = 0
          simp only [sectorTensorIncl, HilbertTensor.mapIsometry_tmulHilbert,
            LinearIsometry.id_apply, inner_tmulHilbert, inner_sectorIncl_left,
            sectorIncl_apply_ne hnm, inner_zero_right, mul_zero]
        | add b₁ b₂ h₁ h₂ =>
          rw [Completion.coe_add, map_add, inner_add_right, h₁, h₂, add_zero]
    | add a₁ a₂ h₁ h₂ =>
      rw [Completion.coe_add, map_add, inner_add_left, h₁, h₂, add_zero]

private lemma isHilbertSum_sectorTensorIncl :
    IsHilbertSum ℂ (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ))
      (sectorTensorIncl (ℌ := ℌ)) := by
  refine IsHilbertSum.mk (orthogonalFamily_sectorTensorIncl (ℌ := ℌ)) ?_
  let S : Submodule ℂ (HilbertTensor ℌ (FockSpace ℌ)) :=
    (⨆ n : ℕ, LinearMap.range (sectorTensorIncl (ℌ := ℌ) n).toLinearMap).topologicalClosure
  have hmem : ∀ z : HilbertTensor ℌ (FockSpace ℌ), z ∈ S := fun z => by
    induction z using Completion.induction_on with
    | hp => exact Submodule.isClosed_topologicalClosure _
    | ih w =>
      induction w using TensorProduct.inductionOn with
      | tmul f ψ =>
        let Lf : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
          (Completion.toComplL (S := ℂ)).comp (TensorProduct.mkL ℂ ℌ (FockSpace ℌ) f)
        have hsum : HasSum (fun n : ℕ => Lf (sectorIncl n (ψ n))) (Lf ψ) :=
          (hasSum_sectorIncl ψ).map Lf.toLinearMap Lf.continuous
        change Lf ψ ∈ closure
          (↑(⨆ n : ℕ, LinearMap.range (sectorTensorIncl (ℌ := ℌ) n).toLinearMap) : Set _)
        refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s => ?_)
        refine Submodule.sum_mem _ fun n _ => ?_
        refine Submodule.mem_iSup_of_mem n ⟨tmulHilbert f (ψ n), ?_⟩
        change sectorTensorIncl n (tmulHilbert f (ψ n)) = tmulHilbert f (sectorIncl n (ψ n))
        simp [sectorTensorIncl]
      | add a b ha hb =>
        change ((a + b : ℌ ⊗[ℂ] FockSpace ℌ) : HilbertTensor ℌ (FockSpace ℌ)) ∈ S
        rw [Completion.coe_add]
        exact S.add_mem ha hb
  intro z _
  exact hmem z

/-- Canonical unitary identification of `HilbertTensor ℌ (FockSpace ℌ)` with the `ℓ²` direct sum
`lp (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ)) 2`. -/
def hilbertTensorFockEquiv (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    HilbertTensor ℌ (FockSpace ℌ) ≃ₗᵢ[ℂ] lp (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ)) 2 :=
  (isHilbertSum_sectorTensorIncl (ℌ := ℌ)).linearIsometryEquiv

lemma hilbertTensorFockEquiv_symm_single (n : ℕ) (u : HilbertTensor ℌ (SymHilbert n ℌ)) :
    (hilbertTensorFockEquiv ℌ).symm
      (lp.single (E := fun k : ℕ => HilbertTensor ℌ (SymHilbert k ℌ)) 2 n u) =
      HilbertTensor.mapIsometry (LinearIsometry.id (R := ℂ) (E := ℌ)) (sectorIncl n) u :=
  (orthogonalFamily_sectorTensorIncl (ℌ := ℌ)).linearIsometry_apply_single u

@[simp]
lemma hilbertTensorFockEquiv_tmulHilbert (f : ℌ) (ψ : FockSpace ℌ) (n : ℕ) :
    hilbertTensorFockEquiv ℌ (tmulHilbert f ψ) n = tmulHilbert f (ψ n) := by
  have hmem : Memℓp (fun k : ℕ => tmulHilbert f (ψ k)) 2 := by
    refine memℓp_gen ?_
    have hψ : Summable fun k : ℕ => ‖ψ k‖ ^ 2 := by
      simpa using (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine (hψ.mul_left (‖f‖ ^ 2)).congr fun k => ?_
    have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [hr, Real.rpow_two, norm_tmulHilbert, mul_pow]
  let w : lp (fun k : ℕ => HilbertTensor ℌ (SymHilbert k ℌ)) 2 :=
    ⟨fun k => tmulHilbert f (ψ k), hmem⟩
  have hsymm : (hilbertTensorFockEquiv ℌ).symm w = tmulHilbert f ψ := by
    rw [hilbertTensorFockEquiv, IsHilbertSum.linearIsometryEquiv_symm_apply]
    let Lf : FockSpace ℌ →L[ℂ] HilbertTensor ℌ (FockSpace ℌ) :=
      (Completion.toComplL (S := ℂ)).comp (TensorProduct.mkL ℂ ℌ (FockSpace ℌ) f)
    have hsum : HasSum (fun k : ℕ => sectorTensorIncl k (w k)) (Lf ψ) := by
      have h := (hasSum_sectorIncl ψ).map Lf.toLinearMap Lf.continuous
      refine h.congr_fun fun k => ?_
      change sectorTensorIncl k (tmulHilbert f (ψ k)) = tmulHilbert f (sectorIncl k (ψ k))
      simp [sectorTensorIncl]
    exact hsum.tsum_eq
  have hfwd : hilbertTensorFockEquiv ℌ (tmulHilbert f ψ) = w := by
    rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun v => v n) hfwd

lemma contractLeft_hilbertTensorFockEquiv_symm (f : ℌ)
    (w : lp (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ)) 2) (n : ℕ) :
    contractLeft f ((hilbertTensorFockEquiv ℌ).symm w) n = contractLeft f (w n) := by
  have hsum : HasSum (fun k : ℕ => sectorTensorIncl k (w k)) ((hilbertTensorFockEquiv ℌ).symm w) :=
    (orthogonalFamily_sectorTensorIncl (ℌ := ℌ)).hasSum_linearIsometry w
  let T : HilbertTensor ℌ (FockSpace ℌ) →L[ℂ] SymHilbert n ℌ :=
    (sectorProj n).comp (contractLeft f)
  have hT : HasSum (fun k : ℕ => T (sectorTensorIncl k (w k)))
      (T ((hilbertTensorFockEquiv ℌ).symm w)) :=
    hsum.map T.toLinearMap T.continuous
  have hterm_eq : ∀ z : HilbertTensor ℌ (SymHilbert n ℌ),
      T (sectorTensorIncl n z) = contractLeft f z := fun z => by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (T.comp (sectorTensorIncl n).toContinuousLinearMap).continuous
        (contractLeft f).continuous
    | ih a =>
      induction a using TensorProduct.inductionOn with
      | tmul g u =>
        change (contractLeft f (sectorTensorIncl n (tmulHilbert g u))) n =
          contractLeft f (tmulHilbert g u)
        simp [sectorTensorIncl, lp.coeFn_smul]
      | add a₁ a₂ h₁ h₂ =>
        rw [Completion.coe_add, map_add, map_add, map_add, h₁, h₂]
  have hterm_ne : ∀ (k : ℕ) (_ : k ≠ n) (z : HilbertTensor ℌ (SymHilbert k ℌ)),
      T (sectorTensorIncl k z) = 0 := fun k hkn z => by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (T.comp (sectorTensorIncl k).toContinuousLinearMap).continuous
        continuous_const
    | ih a =>
      induction a using TensorProduct.inductionOn with
      | tmul g u =>
        change (contractLeft f (sectorTensorIncl k (tmulHilbert g u))) n = 0
        simp [sectorTensorIncl, lp.coeFn_smul, sectorIncl_apply_ne (Ne.symm hkn)]
      | add a₁ a₂ h₁ h₂ =>
        rw [Completion.coe_add, map_add, map_add, h₁, h₂, add_zero]
  have hsingle : HasSum (fun k : ℕ => T (sectorTensorIncl k (w k))) (contractLeft f (w n)) := by
    convert hasSum_ite_eq n (contractLeft f (w n)) using 1
    funext k
    by_cases hkn : k = n
    · subst hkn
      simp [hterm_eq (w k)]
    · simp [hkn, hterm_ne k hkn (w k)]
  exact hT.unique hsingle

end HilbertTensorFock

/-! ### Domains `numFormDomain` (`D(N^{1/2})`) and maximal domain `createDomain f` -/

section UnboundedOps

variable {ℌ : Type u} [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ]
variable {ℌ₁ : Type u} {ℌ₂ : Type v}
variable [NormedAddCommGroup ℌ₁] [InnerProductSpace ℂ ℌ₁]
variable [NormedAddCommGroup ℌ₂] [InnerProductSpace ℂ ℌ₂]

/-- The number-operator form domain `D(N^{1/2}) = { ψ | ∑' n, n ‖ψ n‖² < ∞ }`. -/
def numFormDomain (ℌ : Type u) [NormedAddCommGroup ℌ] [InnerProductSpace ℂ ℌ] :
    Submodule ℂ (FockSpace ℌ) where
  carrier := {ψ | Summable fun n : ℕ => (n : ℝ) * ‖ψ n‖ ^ 2}
  zero_mem' := by simp [summable_zero]
  add_mem' {ψ φ} hψ hφ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((hψ.add hφ).mul_left 2)
    have htr : ‖(ψ + φ) n‖ ^ 2 ≤ 2 * (‖ψ n‖ ^ 2 + ‖φ n‖ ^ 2) := by
      have h1 : ‖(ψ + φ) n‖ ≤ ‖ψ n‖ + ‖φ n‖ := by
        rw [lp.coeFn_add, Pi.add_apply]; exact norm_add_le _ _
      nlinarith [norm_nonneg ((ψ + φ) n), norm_nonneg (ψ n), norm_nonneg (φ n),
        sq_nonneg (‖ψ n‖ - ‖φ n‖)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) * ‖(ψ + φ) n‖ ^ 2
        ≤ (n : ℝ) * (2 * (‖ψ n‖ ^ 2 + ‖φ n‖ ^ 2)) := mul_le_mul_of_nonneg_left htr hn
      _ = 2 * ((n : ℝ) * ‖ψ n‖ ^ 2 + (n : ℝ) * ‖φ n‖ ^ 2) := by ring
  smul_mem' c {ψ} hψ := by
    refine (hψ.mul_left (‖c‖ ^ 2)).congr fun n => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]
    ring

lemma mem_numFormDomain_iff {ψ : FockSpace ℌ} :
    ψ ∈ numFormDomain ℌ ↔ Summable fun n : ℕ => (n : ℝ) * ‖ψ n‖ ^ 2 :=
  Iff.rfl

lemma finiteParticle_le_numFormDomain : finiteParticle ℌ ≤ numFormDomain ℌ := by
  intro ψ hψ
  rw [mem_numFormDomain_iff]
  obtain ⟨N, hN⟩ := mem_finiteParticle_iff_exists_bound.mp hψ
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [hN n hn, norm_zero, zero_pow two_ne_zero, mul_zero]

lemma expVec_mem_numFormDomain (g : ℌ) : expVec g ∈ numFormDomain ℌ := by
  rw [mem_numFormDomain_iff]
  have hsum : Summable fun n : ℕ => (‖g‖ ^ 2) ^ n / (Nat.factorial n : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖g‖ ^ 2)).summable
  rw [← summable_nat_add_iff 1]
  refine (hsum.mul_left (‖g‖ ^ 2)).congr fun n => ?_
  rw [expVec_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), SymHilbert.norm_symPow, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Nat.factorial_succ]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : (‖g‖ ^ (n + 1)) ^ 2 = ‖g‖ ^ 2 * (‖g‖ ^ 2) ^ n := by
    rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, pow_succ']
  rw [hpow, Nat.cast_mul, mul_inv]
  field_simp [hne]

lemma dense_numFormDomain : Dense (numFormDomain ℌ : Set (FockSpace ℌ)) :=
  (dense_finiteParticle ℌ).mono finiteParticle_le_numFormDomain

/-- Maximal sector-wise domain of `a(f)` and `a*(f)`:
`createDomain f = { ψ ∈ FockSpace ℌ | (a_n(f) ψ_{n+1})_n ∈ ℓ² }`. -/
def createDomain (f : ℌ) : Submodule ℂ (FockSpace ℌ) where
  carrier := {ψ | Memℓp (fun n : ℕ => annihilateSector n f (ψ (n + 1))) 2}
  zero_mem' := by
    change Memℓp (fun n : ℕ => annihilateSector n f (0 : SymHilbert (n + 1) ℌ)) 2
    simp only [map_zero]
    exact (0 : FockSpace ℌ).2
  add_mem' {ψ φ} hψ hφ := by
    change Memℓp (fun n : ℕ => annihilateSector n f ((ψ + φ) (n + 1))) 2
    have hEq : (fun n : ℕ => annihilateSector n f ((ψ + φ) (n + 1))) =
        (fun n : ℕ => annihilateSector n f (ψ (n + 1))) +
        (fun n : ℕ => annihilateSector n f (φ (n + 1))) := by
      funext n; simp [map_add]
    rw [hEq]
    exact hψ.add hφ
  smul_mem' c {ψ} hψ := by
    change Memℓp (fun n : ℕ => annihilateSector n f ((c • ψ) (n + 1))) 2
    have hEq : (fun n : ℕ => annihilateSector n f ((c • ψ) (n + 1))) =
        c • (fun n : ℕ => annihilateSector n f (ψ (n + 1))) := by
      funext n; simp [lp.coeFn_smul, map_smul]
    rw [hEq]
    exact hψ.const_smul c

lemma mem_createDomain_iff {f : ℌ} {ψ : FockSpace ℌ} :
    ψ ∈ createDomain f ↔ Memℓp (fun n : ℕ => annihilateSector n f (ψ (n + 1))) 2 :=
  Iff.rfl

lemma mem_createDomain_iff_summable {f : ℌ} {ψ : FockSpace ℌ} :
    ψ ∈ createDomain f ↔ Summable fun n : ℕ => ‖annihilateSector n f (ψ (n + 1))‖ ^ 2 := by
  rw [mem_createDomain_iff, memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp only [hr, Real.rpow_two]

/-- Raw sector-wise creation sequence `(0, a*_0(f) ψ_0, a*_1(f) ψ_1, ...)`. -/
def createSeq (f : ℌ) (ψ : FockSpace ℌ) : (n : ℕ) → SymHilbert n ℌ
  | 0 => 0
  | n + 1 => createSector n f (ψ n)

lemma mem_createDomain_iff_createSeq {f : ℌ} {ψ : FockSpace ℌ} :
    ψ ∈ createDomain f ↔ Memℓp (createSeq f ψ) 2 := by
  rw [mem_createDomain_iff_summable, memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp only [hr, Real.rpow_two]
  rw [show (Summable fun n : ℕ => ‖createSeq f ψ n‖ ^ 2) ↔
      Summable fun m : ℕ => ‖createSeq f ψ (m + 1 + 1)‖ ^ 2 by
    rw [← summable_nat_add_iff 1, ← summable_nat_add_iff 1]]
  have hψ : Summable fun m : ℕ => ‖f‖ ^ 2 * ‖ψ (m + 1)‖ ^ 2 := by
    have h0 := (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h1 : Summable fun k : ℕ => ‖ψ k‖ ^ 2 := h0.congr fun k => by rw [hr, Real.rpow_two]
    exact ((summable_nat_add_iff 1).mpr h1).mul_left (‖f‖ ^ 2)
  have hEq : ∀ m : ℕ, ‖createSeq f ψ (m + 1 + 1)‖ ^ 2 =
      ‖annihilateSector m f (ψ (m + 1))‖ ^ 2 + ‖f‖ ^ 2 * ‖ψ (m + 1)‖ ^ 2 := fun m =>
    norm_createSector_succ_sq m f (ψ (m + 1))
  simp_rw [hEq]
  constructor
  · intro ha
    exact ha.add hψ
  · intro hc
    exact (hc.sub hψ).congr fun m => by ring

lemma numFormDomain_le_createDomain (f : ℌ) : numFormDomain ℌ ≤ createDomain f := by
  intro ψ hψ
  rw [mem_createDomain_iff_summable]
  have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖ψ (n + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hψ
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hshift.mul_left (‖f‖ ^ 2))
  have hb : ‖annihilateSector n f (ψ (n + 1))‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ * ‖ψ (n + 1)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_annihilateSector_le n f) (norm_nonneg _))
  have hsq : ‖annihilateSector n f (ψ (n + 1))‖ ^ 2 ≤
      (Real.sqrt (n + 1 : ℝ) * ‖f‖ * ‖ψ (n + 1)‖) ^ 2 := by
    nlinarith [norm_nonneg (annihilateSector n f (ψ (n + 1))), Real.sqrt_nonneg (n + 1 : ℝ),
      norm_nonneg f, norm_nonneg (ψ (n + 1))]
  calc ‖annihilateSector n f (ψ (n + 1))‖ ^ 2
      ≤ (Real.sqrt (n + 1 : ℝ) * ‖f‖ * ‖ψ (n + 1)‖) ^ 2 := hsq
    _ = Real.sqrt (n + 1 : ℝ) ^ 2 * ‖f‖ ^ 2 * ‖ψ (n + 1)‖ ^ 2 := by ring
    _ = ((n + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 * ‖ψ (n + 1)‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    _ = ‖f‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * ‖ψ (n + 1)‖ ^ 2) := by ring

lemma finiteParticle_le_createDomain (f : ℌ) : finiteParticle ℌ ≤ createDomain f :=
  finiteParticle_le_numFormDomain.trans (numFormDomain_le_createDomain f)

lemma expVec_mem_createDomain (f g : ℌ) : expVec g ∈ createDomain f :=
  numFormDomain_le_createDomain f (expVec_mem_numFormDomain g)

lemma vacuum_mem_createDomain (f : ℌ) : vacuum ℌ ∈ createDomain f :=
  finiteParticle_le_createDomain f vacuum_mem_finiteParticle

lemma dense_createDomain (f : ℌ) : Dense (createDomain f : Set (FockSpace ℌ)) :=
  (dense_finiteParticle ℌ).mono (finiteParticle_le_createDomain f)

private def createFun (f : ℌ) : createDomain f →ₗ[ℂ] FockSpace ℌ where
  toFun ψ := ⟨createSeq f ψ.1, (mem_createDomain_iff_createSeq).mp ψ.2⟩
  map_add' ψ φ := by
    ext n
    cases n with
    | zero => exact (add_zero (0 : SymHilbert 0 ℌ)).symm
    | succ k => exact map_add (createSector k f) (ψ.1 k) (φ.1 k)
  map_smul' c ψ := by
    ext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ k => exact map_smul (createSector k f) c (ψ.1 k)

private def annihilateFun (f : ℌ) : createDomain f →ₗ[ℂ] FockSpace ℌ where
  toFun ψ := ⟨fun n => annihilateSector n f (ψ.1 (n + 1)), ψ.2⟩
  map_add' ψ φ := by
    ext n
    exact map_add (annihilateSector n f) (ψ.1 (n + 1)) (φ.1 (n + 1))
  map_smul' c ψ := by
    ext n
    exact map_smul (annihilateSector n f) c (ψ.1 (n + 1))

/-- Bosonic creation operator `a*(f) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ` (`ℂ`-linear in `f`)
on its exact maximal domain `createDomain f`. -/
def create (f : ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
  ⟨createDomain f, createFun f⟩

@[simp]
lemma create_domain (f : ℌ) : (create f).domain = createDomain f := rfl

@[simp]
lemma create_apply_zero (f : ℌ) (ψ : (create f).domain) :
    create f ψ 0 = 0 := rfl

@[simp]
lemma create_apply_succ (f : ℌ) (ψ : (create f).domain) (n : ℕ) :
    create f ψ (n + 1) = createSector n f (ψ.1 n) := rfl

/-- Bosonic annihilation operator `a(f) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ` (`ℂ`-antilinear in `f`)
on its exact maximal domain `createDomain f`. -/
def annihilate (f : ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
  ⟨createDomain f, annihilateFun f⟩

@[simp]
lemma annihilate_domain (f : ℌ) : (annihilate f).domain = createDomain f := rfl

@[simp]
lemma annihilate_apply (f : ℌ) (ψ : (annihilate f).domain) (n : ℕ) :
    annihilate f ψ n = annihilateSector n f (ψ.1 (n + 1)) := rfl

/-- Bosonic field operator `Φ(f) = a*(f) + a(f)` (without `1/√2`) on `createDomain f`. -/
def fieldOp (f : ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
  ⟨createDomain f, createFun f + annihilateFun f⟩

@[simp]
lemma fieldOp_domain (f : ℌ) : (fieldOp f).domain = createDomain f := rfl

lemma fieldOp_apply (f : ℌ) (ψ : createDomain f) :
    fieldOp f ψ = create f ψ + annihilate f ψ := rfl

lemma fieldOp_eq_add (f : ℌ) : fieldOp f = create f + annihilate f := by
  refine LinearPMap.ext (by simp [LinearPMap.add_domain]) ?_
  intro x hx hy
  rfl

/-- Segal field operator `φ(f) = (√2)⁻¹ • Φ(f) = (a*(f) + a(f)) / √2`. -/
def segalField (f : ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • fieldOp f

@[simp]
lemma segalField_domain (f : ℌ) : (segalField f).domain = createDomain f := rfl

lemma segalField_apply (f : ℌ) (ψ : createDomain f) :
    segalField f ψ = ((Real.sqrt 2 : ℂ)⁻¹) • fieldOp f ψ := rfl

/-- Conjugate field generator `B_f = a*(f) - a(f)` (so `B_{i f} = i Φ(f)`). -/
def conjField (f : ℌ) : FockSpace ℌ →ₗ.[ℂ] FockSpace ℌ :=
  ⟨createDomain f, createFun f - annihilateFun f⟩

@[simp]
lemma conjField_domain (f : ℌ) : (conjField f).domain = createDomain f := rfl

lemma conjField_apply (f : ℌ) (ψ : createDomain f) :
    conjField f ψ = create f ψ - annihilate f ψ := rfl

/-- Total annihilation operator `𝔟 : FockSpace ℌ →ₗ.[ℂ] HilbertTensor ℌ (FockSpace ℌ)`
on `numFormDomain ℌ = D(N^{1/2})`, given sector-wise by
`(𝔟 ψ)_n = √(n + 1) • SymHilbert.splitHead n ℌ (ψ (n + 1))`. -/
def totalAnnihilate : FockSpace ℌ →ₗ.[ℂ] HilbertTensor ℌ (FockSpace ℌ) where
  domain := numFormDomain ℌ
  toFun :=
    { toFun := fun ψ =>
        (hilbertTensorFockEquiv ℌ).symm
          ⟨fun n => (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)), by
            refine memℓp_gen ?_
            have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖ψ.1 (n + 1)‖ ^ 2 :=
              (summable_nat_add_iff 1).mpr ψ.2
            refine hshift.congr fun n => ?_
            have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
            rw [hr, Real.rpow_two, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), (SymHilbert.splitHead n ℌ).norm_map,
              mul_pow, Real.sq_sqrt (by positivity)]
            push_cast; ring⟩
      map_add' := fun ψ φ => by
        rw [← map_add]
        congr 1
        ext n
        change (Real.sqrt (n + 1 : ℝ) : ℂ) •
            SymHilbert.splitHead n ℌ ((ψ.1 + φ.1) (n + 1)) =
          (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)) +
          (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (φ.1 (n + 1))
        rw [lp.coeFn_add, Pi.add_apply, map_add, smul_add]
      map_smul' := fun c ψ => by
        rw [← map_smul]
        congr 1
        ext n
        change (Real.sqrt (n + 1 : ℝ) : ℂ) •
            SymHilbert.splitHead n ℌ ((c • ψ.1) (n + 1)) =
          c • ((Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)))
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_comm] }

@[simp]
lemma totalAnnihilate_domain : (totalAnnihilate (ℌ := ℌ)).domain = numFormDomain ℌ := rfl

lemma hilbertTensorFockEquiv_totalAnnihilate (ψ : (totalAnnihilate (ℌ := ℌ)).domain) (n : ℕ) :
    hilbertTensorFockEquiv ℌ (totalAnnihilate ψ) n =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)) := by
  change (hilbertTensorFockEquiv ℌ ((hilbertTensorFockEquiv ℌ).symm _)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-! ### Key identities: formal adjointness, norm bounds, CCR, coherent eigenvalues, covariance -/

/-- Formal adjointness `⟪a*(f) φ, ψ⟫ = ⟪φ, a(f) ψ⟫` on `createDomain f`. -/
theorem inner_create_eq_inner_annihilate (f : ℌ) (φ ψ : createDomain f) :
    ⟪create f φ, ψ.1⟫_ℂ = ⟪φ.1, annihilate f ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs : Summable fun n : ℕ => ⟪create f φ n, ψ.1 n⟫_ℂ := lp.summable_inner _ _
  rw [← Summable.sum_add_tsum_nat_add 1 hs, Finset.sum_range_one]
  have h0 : ⟪create f φ 0, ψ.1 0⟫_ℂ = 0 := by
    change ⟪(0 : SymHilbert 0 ℌ), ψ.1 0⟫_ℂ = 0
    exact inner_zero_left _
  rw [h0, zero_add]
  refine tsum_congr fun n => ?_
  exact inner_createSector_left n f (φ.1 n) (ψ.1 (n + 1))

/-- Symmetry of the field operator `Φ(f)` on `createDomain f`:
`⟪Φ(f) φ, ψ⟫ = ⟪φ, Φ(f) ψ⟫`. -/
theorem fieldOp_isFormalAdjoint (f : ℌ) (φ ψ : createDomain f) :
    ⟪fieldOp f φ, ψ.1⟫_ℂ = ⟪φ.1, fieldOp f ψ⟫_ℂ := by
  change ⟪create f φ + annihilate f φ, ψ.1⟫_ℂ = ⟪φ.1, create f ψ + annihilate f ψ⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_create_eq_inner_annihilate f φ ψ]
  have h2 : ⟪annihilate f φ, ψ.1⟫_ℂ = ⟪φ.1, create f ψ⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_create_eq_inner_annihilate f ψ φ, inner_conj_symm]
  rw [h2, add_comm]

/-- Skew-symmetry of `B_f = a*(f) - a(f)` on `createDomain f`. -/
theorem inner_conjField_eq_neg (f : ℌ) (φ ψ : createDomain f) :
    ⟪conjField f φ, ψ.1⟫_ℂ = -⟪φ.1, conjField f ψ⟫_ℂ := by
  change ⟪create f φ - annihilate f φ, ψ.1⟫_ℂ = -⟪φ.1, create f ψ - annihilate f ψ⟫_ℂ
  rw [inner_sub_left, inner_sub_right, inner_create_eq_inner_annihilate f φ ψ]
  have h2 : ⟪annihilate f φ, ψ.1⟫_ℂ = ⟪φ.1, create f ψ⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_create_eq_inner_annihilate f ψ φ, inner_conj_symm]
  rw [h2]
  ring

/-- Exact norm-squared identity on the full maximal domain `createDomain f`:
`‖a*(f) ψ‖² = ‖a(f) ψ‖² + ‖f‖² ‖ψ‖²`. -/
theorem norm_create_sq_eq (f : ℌ) (ψ : createDomain f) :
    ‖create f ψ‖ ^ 2 = ‖annihilate f ψ‖ ^ 2 + ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, norm_sq_eq_tsum]
  have hr : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hcs : Summable fun n : ℕ => ‖create f ψ n‖ ^ 2 :=
    ((lp.memℓp (create f ψ)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
      fun n => by rw [hr, Real.rpow_two]
  have has : Summable fun n : ℕ => ‖annihilate f ψ n‖ ^ 2 :=
    ((lp.memℓp (annihilate f ψ)).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
      fun n => by rw [hr, Real.rpow_two]
  have hψs : Summable fun n : ℕ => ‖ψ.1 n‖ ^ 2 :=
    ((lp.memℓp ψ.1).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
      fun n => by rw [hr, Real.rpow_two]
  rw [← Summable.sum_add_tsum_nat_add 1 hcs, Finset.sum_range_one]
  have h00 : ‖create f ψ 0‖ ^ 2 = 0 := by
    change ‖(0 : SymHilbert 0 ℌ)‖ ^ 2 = 0
    simp
  rw [h00, zero_add]
  rw [← Summable.sum_add_tsum_nat_add 1 ((summable_nat_add_iff 1).mpr hcs), Finset.sum_range_one]
  rw [← Summable.sum_add_tsum_nat_add 1 hψs, Finset.sum_range_one]
  have h0 : ‖create f ψ (0 + 1)‖ ^ 2 = ‖f‖ ^ 2 * ‖ψ.1 0‖ ^ 2 :=
    norm_createSector_zero_sq f (ψ.1 0)
  have hsucc : ∑' m : ℕ, ‖create f ψ (m + 1 + 1)‖ ^ 2 =
      (∑' m : ℕ, ‖annihilate f ψ m‖ ^ 2) + ‖f‖ ^ 2 * ∑' m : ℕ, ‖ψ.1 (m + 1)‖ ^ 2 := by
    rw [← tsum_mul_left,
      ← Summable.tsum_add has (((summable_nat_add_iff 1).mpr hψs).mul_left (‖f‖ ^ 2))]
    refine tsum_congr fun m => norm_createSector_succ_sq m f (ψ.1 (m + 1))
  rw [h0, hsucc]
  ring

/-- Sharp field-operator norm-squared bound on `createDomain f`:
`‖Φ(f) ψ‖² ≤ 4 ‖a(f) ψ‖² + 2 ‖f‖² ‖ψ‖²`. -/
theorem norm_fieldOp_sq_le_annihilate (f : ℌ) (ψ : createDomain f) :
    ‖fieldOp f ψ‖ ^ 2 ≤ 4 * ‖annihilate f ψ‖ ^ 2 + 2 * ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 := by
  have htr : ‖fieldOp f ψ‖ ≤ ‖create f ψ‖ + ‖annihilate f ψ‖ := by
    change ‖create f ψ + annihilate f ψ‖ ≤ _
    exact norm_add_le _ _
  have h2 : ‖fieldOp f ψ‖ ^ 2 ≤ 2 * ‖create f ψ‖ ^ 2 + 2 * ‖annihilate f ψ‖ ^ 2 := by
    nlinarith [norm_nonneg (fieldOp f ψ), norm_nonneg (create f ψ), norm_nonneg (annihilate f ψ),
      sq_nonneg (‖create f ψ‖ - ‖annihilate f ψ‖)]
  rw [norm_create_sq_eq] at h2
  linarith

/-- Linear field-operator bound on `createDomain f`:
`‖Φ(f) ψ‖ ≤ 2 ‖a(f) ψ‖ + ‖f‖ ‖ψ‖`. -/
theorem norm_fieldOp_le_annihilate (f : ℌ) (ψ : createDomain f) :
    ‖fieldOp f ψ‖ ≤ 2 * ‖annihilate f ψ‖ + ‖f‖ * ‖ψ.1‖ := by
  have h1 : ‖create f ψ‖ ≤ ‖annihilate f ψ‖ + ‖f‖ * ‖ψ.1‖ := by
    have hsq := norm_create_sq_eq f ψ
    have hprod : 0 ≤ ‖annihilate f ψ‖ * (‖f‖ * ‖ψ.1‖) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [norm_nonneg (create f ψ), norm_nonneg (annihilate f ψ),
      mul_nonneg (norm_nonneg f) (norm_nonneg ψ.1)]
  have htr : ‖fieldOp f ψ‖ ≤ ‖create f ψ‖ + ‖annihilate f ψ‖ := by
    change ‖create f ψ + annihilate f ψ‖ ≤ _
    exact norm_add_le _ _
  linarith

/-- Exact norm-squared formula for the total annihilation operator:
`‖𝔟 ψ‖² = ∑' n, n ‖ψ n‖²`. -/
theorem norm_totalAnnihilate_sq (ψ : numFormDomain ℌ) :
    ‖totalAnnihilate ψ‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖ψ.1 n‖ ^ 2 := by
  let w : lp (fun n : ℕ => HilbertTensor ℌ (SymHilbert n ℌ)) 2 :=
    hilbertTensorFockEquiv ℌ (totalAnnihilate ψ)
  have hnorm : ‖totalAnnihilate ψ‖ = ‖w‖ := ((hilbertTensorFockEquiv ℌ).norm_map _).symm
  rw [hnorm]
  have htsum : ‖w‖ ^ 2 = ∑' n : ℕ, ‖w n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    simpa using h
  rw [htsum, ← Summable.sum_add_tsum_nat_add 1 ψ.2, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  have hwn : w n = (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (ψ.1 (n + 1)) :=
    hilbertTensorFockEquiv_totalAnnihilate ψ n
  rw [hwn, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    (SymHilbert.splitHead n ℌ).norm_map, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast; ring

/-- Exact factorization `contractLeft f (𝔟 ψ) = a(f) ψ` on `numFormDomain ℌ`. -/
theorem contractLeft_totalAnnihilate (f : ℌ) (ψ : numFormDomain ℌ) :
    contractLeft f (totalAnnihilate ψ) =
      annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  have h1 := contractLeft_hilbertTensorFockEquiv_symm f
    (hilbertTensorFockEquiv ℌ (totalAnnihilate ψ)) n
  rw [LinearIsometryEquiv.symm_apply_apply] at h1
  have h2 := hilbertTensorFockEquiv_totalAnnihilate ψ n
  rw [h2] at h1
  change (contractLeft f (totalAnnihilate ψ)) n = annihilateSector n f (ψ.1 (n + 1))
  rw [h1, annihilateSector_eq_contractLeft_splitHead]
  simp

/-- `N^{1/2}`-relative bound for `a(f)`: `‖a(f) ψ‖ ≤ ‖f‖ ‖𝔟 ψ‖`. -/
theorem norm_annihilate_le_totalAnnihilate (f : ℌ) (ψ : numFormDomain ℌ) :
    ‖annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ≤ ‖f‖ * ‖totalAnnihilate ψ‖ := by
  rw [← contractLeft_totalAnnihilate f ψ]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_contractLeft_le f) (norm_nonneg _))

/-- `N^{1/2}`-relative bound for `a*(f)`: `‖a*(f) ψ‖ ≤ ‖f‖ ‖𝔟 ψ‖ + ‖f‖ ‖ψ‖`. -/
theorem norm_create_le_totalAnnihilate (f : ℌ) (ψ : numFormDomain ℌ) :
    ‖create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ≤
      ‖f‖ * ‖totalAnnihilate ψ‖ + ‖f‖ * ‖ψ.1‖ := by
  have hsq : ‖create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ^ 2 =
      ‖annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ^ 2 + ‖f‖ ^ 2 * ‖ψ.1‖ ^ 2 :=
    norm_create_sq_eq f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩
  have ha := norm_annihilate_le_totalAnnihilate f ψ
  have hprod : 0 ≤ (‖f‖ * ‖totalAnnihilate ψ‖) * (‖f‖ * ‖ψ.1‖) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ha_sq : ‖annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩‖ ^ 2 ≤
      (‖f‖ * ‖totalAnnihilate ψ‖) ^ 2 := by
    nlinarith [norm_nonneg (annihilate f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩),
      mul_nonneg (norm_nonneg f) (norm_nonneg (totalAnnihilate ψ))]
  nlinarith [norm_nonneg (create f ⟨ψ.1, numFormDomain_le_createDomain f ψ.2⟩),
    mul_nonneg (norm_nonneg f) (norm_nonneg (totalAnnihilate ψ)),
    mul_nonneg (norm_nonneg f) (norm_nonneg ψ.1)]

/-- Vacuum annihilation `a(f) Ω = 0`. -/
@[simp]
theorem annihilate_vacuum (f : ℌ) :
    annihilate f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ = 0 := by
  refine lp.ext (funext fun n => ?_)
  change annihilateSector n f (vacuum ℌ (n + 1)) = 0
  rw [vacuum_apply_succ, map_zero]

/-- Vacuum creation `a*(f) Ω` has only a 1-particle component `symPow 1 f`. -/
theorem create_vacuum_apply (f : ℌ) (n : ℕ) :
    create f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ n =
      match n with
      | 0 => 0
      | 1 => SymHilbert.symPow 1 f
      | _ + 2 => 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change createSector 0 f (vacuum ℌ 0) = SymHilbert.symPow 1 f
      rw [vacuum_apply_zero, ← SymHilbert.symPow_zero_eq_vacuumZero f, createSector_symPow]
      simp
    | succ m =>
      change createSector (m + 1) f (vacuum ℌ (m + 1)) = 0
      rw [vacuum_apply_succ, map_zero]

/-- Vacuum expectation value `⟪Φ(f) Ω, Φ(g) Ω⟫ = ⟪f, g⟫`. -/
theorem inner_fieldOp_vacuum (f g : ℌ) :
    ⟪fieldOp f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩,
      fieldOp g ⟨vacuum ℌ, vacuum_mem_createDomain g⟩⟫_ℂ = ⟪f, g⟫_ℂ := by
  change ⟪create f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ +
      annihilate f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩,
    create g ⟨vacuum ℌ, vacuum_mem_createDomain g⟩ +
      annihilate g ⟨vacuum ℌ, vacuum_mem_createDomain g⟩⟫_ℂ = ⟪f, g⟫_ℂ
  rw [annihilate_vacuum, annihilate_vacuum, add_zero, add_zero, lp.inner_eq_tsum]
  rw [tsum_eq_single 1]
  · rw [create_vacuum_apply, create_vacuum_apply, SymHilbert.inner_symPow, pow_one]
  · intro n hn
    cases n with
    | zero =>
      change ⟪(0 : SymHilbert 0 ℌ), (0 : SymHilbert 0 ℌ)⟫_ℂ = 0
      exact inner_zero_left _
    | succ k =>
      cases k with
      | zero => exact absurd rfl hn
      | succ m =>
        have h1 : create f ⟨vacuum ℌ, vacuum_mem_createDomain f⟩ (m + 2) = 0 :=
          create_vacuum_apply f (m + 2)
        rw [h1, inner_zero_left]

/-- Eigenvalue equation of `a(f)` on exponential vectors: `a(f) Exp(g) = ⟪f, g⟫_ℂ • Exp(g)`. -/
@[simp]
theorem annihilate_expVec (f g : ℌ) :
    annihilate f ⟨expVec g, expVec_mem_createDomain f g⟩ = ⟪f, g⟫_ℂ • expVec g := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  change annihilateSector n f (expVec g (n + 1)) = ⟪f, g⟫_ℂ • expVec g n
  rw [expVec_apply, map_smul, annihilateSector_symPow, expVec_apply, smul_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
    mul_inv]
  have hne : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne'
  have hcast : (Real.sqrt (n + 1 : ℝ) : ℂ) = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  field_simp [hne]

/-- Eigenvalue equation of total annihilation on exponential vectors: `𝔟 Exp(g) = g ⊗̂ Exp(g)`. -/
@[simp]
theorem totalAnnihilate_expVec (g : ℌ) :
    totalAnnihilate ⟨expVec g, expVec_mem_numFormDomain g⟩ = tmulHilbert g (expVec g) := by
  apply (hilbertTensorFockEquiv ℌ).injective
  refine lp.ext (funext fun n => ?_)
  have hL : (hilbertTensorFockEquiv ℌ (totalAnnihilate ⟨expVec g, expVec_mem_numFormDomain g⟩)) n =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • SymHilbert.splitHead n ℌ (expVec g (n + 1)) :=
    hilbertTensorFockEquiv_totalAnnihilate ⟨expVec g, expVec_mem_numFormDomain g⟩ n
  have hR : (hilbertTensorFockEquiv ℌ (tmulHilbert g (expVec g))) n = tmulHilbert g (expVec g n) :=
    hilbertTensorFockEquiv_tmulHilbert g (expVec g) n
  rw [hL, hR, expVec_apply, expVec_apply, map_smul, SymHilbert.splitHead_symPow, smul_smul]
  have htmul : tmulHilbert g (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n g) =
      ((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • tmulHilbert g (SymHilbert.symPow n g) := by
    change ((g ⊗ₜ[ℂ] (((Real.sqrt (Nat.factorial n) : ℂ)⁻¹) • SymHilbert.symPow n g) :
        ℌ ⊗[ℂ] SymHilbert n ℌ) : HilbertTensor ℌ (SymHilbert n ℌ)) = _
    rw [TensorProduct.tmul_smul, Completion.coe_smul]
    rfl
  rw [htmul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
    mul_inv]
  have hne : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne'
  have hcast : (Real.sqrt (n + 1 : ℝ) : ℂ) = (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  field_simp [hne]

/-- `a*(f)` and `a(f)` preserve `finiteParticle ℌ`. -/
lemma create_mem_finiteParticle (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    create f ⟨ψ, finiteParticle_le_createDomain f hψ⟩ ∈ finiteParticle ℌ := by
  rw [mem_finiteParticle_iff_exists_bound] at hψ ⊢
  obtain ⟨N, hN⟩ := hψ
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k =>
    change createSector k f (ψ k) = 0
    rw [hN k (by omega), map_zero]

lemma annihilate_mem_finiteParticle (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩ ∈ finiteParticle ℌ := by
  rw [mem_finiteParticle_iff_exists_bound] at hψ ⊢
  obtain ⟨N, hN⟩ := hψ
  refine ⟨N, fun n hn => ?_⟩
  change annihilateSector n f (ψ (n + 1)) = 0
  rw [hN (n + 1) (by omega), map_zero]

/-- Canonical commutation relation `[a(f), a*(g)] = ⟪f, g⟫_ℂ • 1` on `finiteParticle ℌ`. -/
theorem ccr_finiteParticle (f g : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ finiteParticle ℌ) :
    annihilate f ⟨create g ⟨ψ, finiteParticle_le_createDomain g hψ⟩,
        finiteParticle_le_createDomain f (create_mem_finiteParticle g hψ)⟩ -
      create g ⟨annihilate f ⟨ψ, finiteParticle_le_createDomain f hψ⟩,
        finiteParticle_le_createDomain g (annihilate_mem_finiteParticle f hψ)⟩ =
      ⟪f, g⟫_ℂ • ψ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
  cases n with
  | zero =>
    change annihilateSector 0 f (createSector 0 g (ψ 0)) - 0 = ⟪f, g⟫_ℂ • ψ 0
    rw [sub_zero]
    exact congrArg (fun T => T (ψ 0)) (sector_ccr_zero f g)
  | succ m =>
    change annihilateSector (m + 1) f (createSector (m + 1) g (ψ (m + 1))) -
        createSector m g (annihilateSector m f (ψ (m + 1))) = ⟪f, g⟫_ℂ • ψ (m + 1)
    exact congrArg (fun T => T (ψ (m + 1))) (sector_ccr_succ m f g)

/-- Unitary covariance of `createDomain`, `create`, `annihilate`, and `fieldOp` under `Γ(U)`. -/
lemma secondQuantUnitary_mem_createDomain (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) {ψ : FockSpace ℌ₁}
    (hψ : ψ ∈ createDomain f) :
    secondQuantUnitary U ψ ∈ createDomain (U f) := by
  rw [mem_createDomain_iff_summable] at hψ ⊢
  refine hψ.congr fun n => ?_
  rw [secondQuantUnitary_apply]
  have h := congrArg (fun T => T (ψ (n + 1))) (annihilateSector_comp_mapUnitary n U f)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at h
  rw [← h, LinearIsometryEquiv.norm_map]

theorem secondQuantUnitary_create (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (ψ : createDomain f) :
    secondQuantUnitary U (create f ψ) =
      create (U f) ⟨secondQuantUnitary U ψ.1, secondQuantUnitary_mem_createDomain U f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [secondQuantUnitary_apply]
  cases n with
  | zero =>
    change SymHilbert.mapUnitary 0 U 0 = 0
    exact map_zero _
  | succ k =>
    change SymHilbert.mapUnitary (k + 1) U (createSector k f (ψ.1 k)) =
      createSector k (U f) ((secondQuantUnitary U ψ.1) k)
    rw [secondQuantUnitary_apply]
    exact congrArg (fun T => T (ψ.1 k)) (createSector_comp_mapUnitary k U f)

theorem secondQuantUnitary_annihilate (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (ψ : createDomain f) :
    secondQuantUnitary U (annihilate f ψ) =
      annihilate (U f) ⟨secondQuantUnitary U ψ.1, secondQuantUnitary_mem_createDomain U f ψ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  rw [secondQuantUnitary_apply]
  change SymHilbert.mapUnitary n U (annihilateSector n f (ψ.1 (n + 1))) =
    annihilateSector n (U f) ((secondQuantUnitary U ψ.1) (n + 1))
  rw [secondQuantUnitary_apply]
  exact congrArg (fun T => T (ψ.1 (n + 1))) (annihilateSector_comp_mapUnitary n U f)

theorem secondQuantUnitary_fieldOp (U : ℌ₁ ≃ₗᵢ[ℂ] ℌ₂) (f : ℌ₁) (ψ : createDomain f) :
    secondQuantUnitary U (fieldOp f ψ) =
      fieldOp (U f) ⟨secondQuantUnitary U ψ.1, secondQuantUnitary_mem_createDomain U f ψ.2⟩ := by
  change secondQuantUnitary U (create f ψ + annihilate f ψ) =
    create (U f) ⟨secondQuantUnitary U ψ.1, secondQuantUnitary_mem_createDomain U f ψ.2⟩ +
    annihilate (U f) ⟨secondQuantUnitary U ψ.1, secondQuantUnitary_mem_createDomain U f ψ.2⟩
  rw [map_add, secondQuantUnitary_create, secondQuantUnitary_annihilate]

/-- Negation covariance of `createDomain`, `create`, `annihilate`, and `fieldOp`. -/
lemma createDomain_neg (f : ℌ) : createDomain (-f) = createDomain f := by
  ext ψ
  rw [mem_createDomain_iff_summable, mem_createDomain_iff_summable]
  refine summable_congr fun n => ?_
  have h : annihilateSector n (-f) = -annihilateSector n f := by
    rw [← neg_one_smul ℂ f, annihilateSector_smul]
    simp
  rw [h, neg_apply, norm_neg]

lemma neg_mem_createDomain (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ createDomain f) :
    ψ ∈ createDomain (-f) := by
  rwa [createDomain_neg]

lemma create_neg (f : ℌ) (ψ : createDomain f) :
    create (-f) ⟨ψ.1, neg_mem_createDomain f ψ.2⟩ = -create f ψ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_neg, Pi.neg_apply]
  cases n with
  | zero =>
    change (0 : SymHilbert 0 ℌ) = -(0 : SymHilbert 0 ℌ)
    exact neg_zero.symm
  | succ k =>
    change createSector k (-f) (ψ.1 k) = -(createSector k f (ψ.1 k))
    rw [← neg_one_smul ℂ f, createSector_smul]
    simp

lemma annihilate_neg (f : ℌ) (ψ : createDomain f) :
    annihilate (-f) ⟨ψ.1, neg_mem_createDomain f ψ.2⟩ = -annihilate f ψ := by
  refine lp.ext (funext fun n => ?_)
  rw [lp.coeFn_neg, Pi.neg_apply]
  change annihilateSector n (-f) (ψ.1 (n + 1)) = -(annihilateSector n f (ψ.1 (n + 1)))
  rw [← neg_one_smul ℂ f, annihilateSector_smul]
  simp

lemma fieldOp_neg (f : ℌ) (ψ : createDomain f) :
    fieldOp (-f) ⟨ψ.1, neg_mem_createDomain f ψ.2⟩ = -fieldOp f ψ := by
  change create (-f) ⟨ψ.1, neg_mem_createDomain f ψ.2⟩ +
      annihilate (-f) ⟨ψ.1, neg_mem_createDomain f ψ.2⟩ =
    -(create f ψ + annihilate f ψ)
  rw [create_neg, annihilate_neg, neg_add]

lemma fieldReflection_mem_createDomain (f : ℌ) {ψ : FockSpace ℌ} (hψ : ψ ∈ createDomain f) :
    fieldReflection ℌ ψ ∈ createDomain f := by
  have h := secondQuantUnitary_mem_createDomain (phaseUnitary ℌ (-1) (by simp)) f hψ
  have hf : phaseUnitary ℌ (-1) (by simp) f = -f := by simp
  rw [hf, createDomain_neg] at h
  exact h

/-- Field reflection `Γ(-1)` negates the field operator: `Γ(-1) Φ(f) ψ = -Φ(f) (Γ(-1) ψ)`. -/
theorem fieldReflection_fieldOp (f : ℌ) (ψ : createDomain f) :
    fieldReflection ℌ (fieldOp f ψ) =
      -fieldOp f ⟨fieldReflection ℌ ψ.1, fieldReflection_mem_createDomain f ψ.2⟩ := by
  have h := secondQuantUnitary_fieldOp (phaseUnitary ℌ (-1) (by simp)) f ψ
  have hf : phaseUnitary ℌ (-1) (by simp) f = -f := by simp
  have hdom : fieldReflection ℌ ψ.1 ∈ createDomain f := fieldReflection_mem_createDomain f ψ.2
  have hstep : ∀ (g : ℌ) (hg : g = -f) (φ : FockSpace ℌ) (h1 : φ ∈ createDomain g)
      (h2 : φ ∈ createDomain f),
      fieldOp g ⟨φ, h1⟩ = -fieldOp f ⟨φ, h2⟩ := by
    rintro g rfl φ h1 h2
    exact fieldOp_neg f ⟨φ, h2⟩
  exact h.trans (hstep _ hf _ _ hdom)

end UnboundedOps

end PauliFierzUV.Foundations.Fock
